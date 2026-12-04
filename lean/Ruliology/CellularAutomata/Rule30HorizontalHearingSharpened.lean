module

public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySix
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySeven
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp
public import Ruliology.CellularAutomata.Rule30HorizontalDiversityBounds
public import Ruliology.CellularAutomata.Rule30TerminalHearing
public import Ruliology.CellularAutomata.Rule30PhaseCensus

/-!
# Six- and Seven-Cell Eastern Channel Bounds (`153/128`, `19/16`, `13/11`), `7/58` Pair Density, and Positive Entropy

Extends the five-cell `39/32 = 1.21875` bound of `Rule30HorizontalDiversity` and the seven-cell
`L = 8` bound `24 * (63/53)^n` (`63/53 ≈ 1.18868`, `PairDensity 1 8 → Problem1`) of
`Rule30SevenCellChannel` (`#523`), checked by the kernel on eastern masked-OR channel transducers:
six cells at `L = 10` (`Rule30Certificates.HorizontalDiversitySix`), seven cells at `L = 8`
(`Rule30Certificates.HorizontalDiversitySeven`, 2,554 states), and seven cells at `L = 11`
(`Rule30Certificates.HorizontalDiversitySevenSharp`, 2,714 states). These give growth bases
`153/128 = 1.1953125`, `19/16 = 1.1875`, and `13/11 ≈ 1.181818` (compared with `63/53 ≈ 1.18868`
in `Rule30SevenCellChannel`):

* `six_cell_channel_bound` and `six_cell_horizontal_cap`: `HorizontalCap 11 153 128` (`1.1953125`).
* `seven_cell_channel_bound` and `seven_cell_horizontal_cap`: `HorizontalCap 9 19 16` (`1.1875`,
  at `K = 7, L = 8`).
* `seven_cell_sharp_channel_bound` and `seven_cell_sharp_horizontal_cap`:
  `HorizontalCap 10 13 11` (`13/11 ≈ 1.181818` at `K = 7, L = 11`).
* `problem1_of_seven_cell_growth` / `problem1_of_seven_cell_sharp_growth` and their sampled forms:
  super-`19/16` and super-`13/11` horizontal word growth imply `Rule30Prize.Problem1`.
* `one_in_eight`, `fifteen_in_oneHundredTwentyOne`, `five_in_fortyOne`, `four_in_thirtyThree`,
  and `seven_in_fiftyEight`: lowers the sufficient terminal-census pair density for `Problem1`
  from `1/8 = 0.125` (`Rule30SevenCellChannel`, `#523`) through `15/121 ≈ 0.12397`,
  `5/41 ≈ 0.12195`, and `4/33 ≈ 0.12121` to `7/58 ≈ 0.12069`.
* `one_in_eight_every_length` and `seven_in_fiftyEight_every_length` (via `Rule30PhaseCensus`):
  under `PairDensity 1 8` (resp. `PairDensity 7 58`), every eventual cover `words` of length-`k`
  center temporal words satisfies `(4 * 11 ^ 8) ^ k ≤ words.length ^ 8 * (13 ^ 8) ^ k` (resp.
  `(4 ^ 7 * 11 ^ 58) ^ k ≤ words.length ^ 58 * (13 ^ 58) ^ k`), giving positive topological
  entropy at every word length `k` (`13 ^ 8 < 4 * 11 ^ 8` and `13 ^ 58 < 4 ^ 7 * 11 ^ 58`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30HorizontalHearingSharpened

open Ruliology.CellularAutomata
open Rule30Jen Rule30Realization
open Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversity
open Rule30HorizontalDiversity Rule30TerminalCensus Rule30TerminalHearing

/-- Six-cell conditional masked-OR channel bound (`six_cell_channel_bound`).
For every prescribed center word `c`, all genuine Rule 30 histories realizing `c` on column `0`
realize `col 0 || col 1` within `HorizontalDiversitySix.words c 0`, whose cardinality satisfies
`|words c 0| * 128^|c| ≤ 11 * 153^|c|`. -/
theorem six_cell_channel_bound (c : List Bool) :
    (Rule30Certificates.HorizontalDiversitySix.words c 0).length * 128^c.length ≤ 11 * 153^c.length ∧
      ∀ (x : Int → Bool) (t : Nat), segment (fun k => evol x k 0) t c.length = c →
        segment (fun k => evol x k 0 || evol x k 1) t c.length ∈
          Rule30Certificates.HorizontalDiversitySix.words c 0 := by
  refine ⟨Rule30Certificates.HorizontalDiversitySix.masked_word_count c, ?_⟩
  intro x t hc
  simpa only [hc] using Rule30Certificates.HorizontalDiversitySix.observations_mem x t c.length

/-- Six-cell horizontal diversity bound (`six_cell_count`).
Any eventual period `P > 0` of the singleton center from age `T` caps the width-`w` horizontal
word count on sites `0, -1, ..., -w` by `T + P * floor(11 * (153/128)^w)`. -/
theorem six_cell_count {T P : Nat} (hp : 0 < P)
    (per : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0) (w : Nat) :
    H w ≤ T + P * (11 * 153^w / 128^w) := by
  apply horizontal_count_of_channel
    (fun c => Rule30Certificates.HorizontalDiversitySix.words c 0)
    (budget := fun n => 11 * 153^n / 128^n)
    _ Rule30Certificates.HorizontalDiversitySix.observations_mem hp per w
  intro c
  exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 128))).mpr
    (Rule30Certificates.HorizontalDiversitySix.masked_word_count c)

/-- Uniform `HorizontalCap 11 153 128` certificate (`six_cell_horizontal_cap`). -/
theorem six_cell_horizontal_cap : HorizontalCap 11 153 128 :=
  fun hp per w => six_cell_count hp per w

/-- Problem 1 from super-`153/128` horizontal word growth (`problem1_of_six_cell_growth`). -/
theorem problem1_of_six_cell_growth
    (growth : ∀ A : Nat, ∃ w, A * 153^w < H w * 128^w) : Rule30Prize.Problem1 := by
  rintro ⟨T, P, hp, per⟩
  obtain ⟨w, large⟩ := growth (T + 11 * P)
  have bound : H w * 128^w ≤ (T + 11 * P) * 153^w := by
    calc
      _ ≤ (T + P * (11 * 153^w / 128^w)) * 128^w := Nat.mul_le_mul_right _ (six_cell_count hp per w)
      _ = T * 128^w + P * ((11 * 153^w / 128^w) * 128^w) := by rw [Nat.add_mul, Nat.mul_assoc]
      _ ≤ T * 153^w + P * (11 * 153^w) := Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 128 ≤ 153) w))
        (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
      _ = _ := by rw [Nat.add_mul]; ac_rfl
  omega

/-- Sampled age-list form of the six-cell growth criterion (`problem1_of_six_cell_samples`). -/
theorem problem1_of_six_cell_samples
    (samples : ∀ A : Nat, ∃ (w : Nat) (ages : List Nat), (ages.map (row w)).Nodup ∧
      A * 153^w < ages.length * 128^w) : Rule30Prize.Problem1 :=
  problem1_of_six_cell_growth ((growth_iff_samples 153 128).mpr samples)

/-- Monotonicity of `PairDensity` (`pairDensity_mono`).
Whenever `a₁ / b₁ ≤ a₂ / b₂` (`a₁ * b₂ ≤ a₂ * b₁` with `0 < b₂`), `PairDensity a₂ b₂`
implies `PairDensity a₁ b₁`. -/
theorem pairDensity_mono {a₁ b₁ a₂ b₂ : Nat} (hb₂ : 0 < b₂) (hle : a₁ * b₂ ≤ a₂ * b₁)
    (h : PairDensity a₂ b₂) : PairDensity a₁ b₁ := by
  intro L
  obtain ⟨s, hs, N, hN, c, hm⟩ := h L
  refine ⟨s, hs, N, hN, c, ?_⟩
  have h1 : (a₁ * b₂) * (s * N) ≤ (a₂ * b₁) * (s * N) := Nat.mul_le_mul_right (s * N) hle
  have h2 : b₁ * (a₂ * (s * N)) ≤ b₁ * (b₂ * pairSum c.pairs s) := Nat.mul_le_mul_left b₁ hm
  have h3 : b₂ * (a₁ * (s * N)) ≤ b₂ * (b₁ * pairSum c.pairs s) := calc
    b₂ * (a₁ * (s * N)) = (a₁ * b₂) * (s * N) := by ac_rfl
    _ ≤ (a₂ * b₁) * (s * N) := h1
    _ = b₁ * (a₂ * (s * N)) := by ac_rfl
    _ ≤ b₁ * (b₂ * pairSum c.pairs s) := h2
    _ = b₂ * (b₁ * pairSum c.pairs s) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left h3 hb₂

/-- Two pairs per fifteen positions suffice (`two_in_fifteen`, density `2/15 ≈ 0.13333`). -/
theorem two_in_fifteen (h : PairDensity 2 15) : Rule30Prize.Problem1 :=
  problem1_of_hearing_and_pairs (K := 11) (p := 153) (q := 128) (by decide) (by decide)
    six_cell_horizontal_cap (by decide) h

/-- Five pairs per thirty-eight positions suffice (`five_in_thirtyEight`, density `5/38 ≈ 0.13158`). -/
theorem five_in_thirtyEight (h : PairDensity 5 38) : Rule30Prize.Problem1 :=
  problem1_of_hearing_and_pairs (K := 11) (p := 153) (q := 128) (by decide) (by decide)
    six_cell_horizontal_cap (by decide) h

/-- Three pairs per twenty-three positions suffice (`three_in_twentyThree`, density `3/23 ≈ 0.13043`). -/
theorem three_in_twentyThree (h : PairDensity 3 23) : Rule30Prize.Problem1 :=
  problem1_of_hearing_and_pairs (K := 11) (p := 153) (q := 128) (by decide) (by decide)
    six_cell_horizontal_cap (by decide) h

/-- Four pairs per thirty-one positions suffice (`four_in_thirtyOne`, density `4/31 ≈ 0.12903`). -/
theorem four_in_thirtyOne (h : PairDensity 4 31) : Rule30Prize.Problem1 :=
  problem1_of_hearing_and_pairs (K := 11) (p := 153) (q := 128) (by decide) (by decide)
    six_cell_horizontal_cap (by decide) h

/-- Thirteen pairs per one hundred one positions suffice (`thirteen_in_oneHundredOne`, density `13/101 ≈ 0.12871`). -/
theorem thirteen_in_oneHundredOne (h : PairDensity 13 101) : Rule30Prize.Problem1 :=
  problem1_of_hearing_and_pairs (K := 11) (p := 153) (q := 128) (by decide) (by decide)
    six_cell_horizontal_cap (by decide) h

/-- Seven-cell conditional masked-OR channel bound (`seven_cell_channel_bound`).
For every prescribed center word `c`, all genuine Rule 30 histories realizing `c` on column `0`
realize `col 0 || col 1` within `HorizontalDiversitySeven.words c 0`, whose cardinality satisfies
`|words c 0| * 16^|c| ≤ 9 * 19^|c|`. -/
theorem seven_cell_channel_bound (c : List Bool) :
    (Rule30Certificates.HorizontalDiversitySeven.words c 0).length * 16^c.length ≤ 9 * 19^c.length ∧
      ∀ (x : Int → Bool) (t : Nat), segment (fun k => evol x k 0) t c.length = c →
        segment (fun k => evol x k 0 || evol x k 1) t c.length ∈
          Rule30Certificates.HorizontalDiversitySeven.words c 0 := by
  refine ⟨Rule30Certificates.HorizontalDiversitySeven.masked_word_count c, ?_⟩
  intro x t hc
  simpa only [hc] using Rule30Certificates.HorizontalDiversitySeven.observations_mem x t c.length

/-- Seven-cell horizontal diversity bound (`seven_cell_count`).
Any eventual period `P > 0` of the singleton center from age `T` caps the width-`w` horizontal
word count on sites `0, -1, ..., -w` by `T + P * floor(9 * (19/16)^w)`. -/
theorem seven_cell_count {T P : Nat} (hp : 0 < P)
    (per : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0) (w : Nat) :
    H w ≤ T + P * (9 * 19^w / 16^w) := by
  apply horizontal_count_of_channel
    (fun c => Rule30Certificates.HorizontalDiversitySeven.words c 0)
    (budget := fun n => 9 * 19^n / 16^n)
    _ Rule30Certificates.HorizontalDiversitySeven.observations_mem hp per w
  intro c
  exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 16))).mpr
    (Rule30Certificates.HorizontalDiversitySeven.masked_word_count c)

/-- Uniform `HorizontalCap 9 19 16` certificate (`seven_cell_horizontal_cap`). -/
theorem seven_cell_horizontal_cap : HorizontalCap 9 19 16 :=
  fun hp per w => seven_cell_count hp per w

/-- Problem 1 from super-`19/16` horizontal word growth (`problem1_of_seven_cell_growth`). -/
theorem problem1_of_seven_cell_growth
    (growth : ∀ A : Nat, ∃ w, A * 19^w < H w * 16^w) : Rule30Prize.Problem1 := by
  rintro ⟨T, P, hp, per⟩
  obtain ⟨w, large⟩ := growth (T + 9 * P)
  have bound : H w * 16^w ≤ (T + 9 * P) * 19^w := by
    calc
      _ ≤ (T + P * (9 * 19^w / 16^w)) * 16^w := Nat.mul_le_mul_right _ (seven_cell_count hp per w)
      _ = T * 16^w + P * ((9 * 19^w / 16^w) * 16^w) := by rw [Nat.add_mul, Nat.mul_assoc]
      _ ≤ T * 19^w + P * (9 * 19^w) := Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 16 ≤ 19) w))
        (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
      _ = _ := by rw [Nat.add_mul]; ac_rfl
  omega

/-- Sampled age-list form of the seven-cell growth criterion (`problem1_of_seven_cell_samples`). -/
theorem problem1_of_seven_cell_samples
    (samples : ∀ A : Nat, ∃ (w : Nat) (ages : List Nat), (ages.map (row w)).Nodup ∧
      A * 19^w < ages.length * 16^w) : Rule30Prize.Problem1 :=
  problem1_of_seven_cell_growth ((growth_iff_samples 19 16).mpr samples)

/-- One pair per eight positions suffices (`one_in_eight`, density `1/8 = 0.125`).
Crosses the `4^(1/8)` eastern hearing threshold since `19^8 = 16,983,563,041 < 17,179,869,184 = 4 * 16^8`. -/
theorem one_in_eight (h : PairDensity 1 8) : Rule30Prize.Problem1 :=
  problem1_of_hearing_and_pairs (K := 9) (p := 19) (q := 16) (by decide) (by decide)
    seven_cell_horizontal_cap (by decide) h

/-- Fifteen pairs per one hundred twenty-one positions suffice (`fifteen_in_oneHundredTwentyOne`,
density `15/121 ≈ 0.12397`). -/
theorem fifteen_in_oneHundredTwentyOne (h : PairDensity 15 121) : Rule30Prize.Problem1 :=
  problem1_of_hearing_and_pairs (K := 9) (p := 19) (q := 16) (by decide) (by decide)
    seven_cell_horizontal_cap (by decide) h

/-- Seven-cell `L = 11` conditional masked-OR channel bound (`seven_cell_sharp_channel_bound`).
For every prescribed center word `c`, all genuine Rule 30 histories realizing `c` on column `0`
realize `col 0 || col 1` within `HorizontalDiversitySevenSharp.words c 0`, whose cardinality
satisfies `|words c 0| * 11^|c| ≤ 10 * 13^|c|`. -/
theorem seven_cell_sharp_channel_bound (c : List Bool) :
    (Rule30Certificates.HorizontalDiversitySevenSharp.words c 0).length * 11^c.length ≤ 10 * 13^c.length ∧
      ∀ (x : Int → Bool) (t : Nat), segment (fun k => evol x k 0) t c.length = c →
        segment (fun k => evol x k 0 || evol x k 1) t c.length ∈
          Rule30Certificates.HorizontalDiversitySevenSharp.words c 0 := by
  refine ⟨Rule30Certificates.HorizontalDiversitySevenSharp.masked_word_count c, ?_⟩
  intro x t hc
  simpa only [hc] using Rule30Certificates.HorizontalDiversitySevenSharp.observations_mem x t c.length

/-- Seven-cell `L = 11` horizontal diversity bound (`seven_cell_sharp_count`).
Any eventual period `P > 0` of the singleton center from age `T` caps the width-`w` horizontal
word count on sites `0, -1, ..., -w` by `T + P * floor(10 * (13/11)^w)`. -/
theorem seven_cell_sharp_count {T P : Nat} (hp : 0 < P)
    (per : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0) (w : Nat) :
    H w ≤ T + P * (10 * 13^w / 11^w) := by
  apply horizontal_count_of_channel
    (fun c => Rule30Certificates.HorizontalDiversitySevenSharp.words c 0)
    (budget := fun n => 10 * 13^n / 11^n)
    _ Rule30Certificates.HorizontalDiversitySevenSharp.observations_mem hp per w
  intro c
  exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 11))).mpr
    (Rule30Certificates.HorizontalDiversitySevenSharp.masked_word_count c)

/-- Uniform `HorizontalCap 10 13 11` certificate (`seven_cell_sharp_horizontal_cap`). -/
theorem seven_cell_sharp_horizontal_cap : HorizontalCap 10 13 11 :=
  fun hp per w => seven_cell_sharp_count hp per w

/-- Problem 1 from super-`13/11` horizontal word growth (`problem1_of_seven_cell_sharp_growth`). -/
theorem problem1_of_seven_cell_sharp_growth
    (growth : ∀ A : Nat, ∃ w, A * 13^w < H w * 11^w) : Rule30Prize.Problem1 := by
  rintro ⟨T, P, hp, per⟩
  obtain ⟨w, large⟩ := growth (T + 10 * P)
  have bound : H w * 11^w ≤ (T + 10 * P) * 13^w := by
    calc
      _ ≤ (T + P * (10 * 13^w / 11^w)) * 11^w := Nat.mul_le_mul_right _ (seven_cell_sharp_count hp per w)
      _ = T * 11^w + P * ((10 * 13^w / 11^w) * 11^w) := by rw [Nat.add_mul, Nat.mul_assoc]
      _ ≤ T * 13^w + P * (10 * 13^w) := Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 11 ≤ 13) w))
        (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
      _ = _ := by rw [Nat.add_mul]; ac_rfl
  omega

/-- Sampled age-list form of the seven-cell `L = 11` growth criterion (`problem1_of_seven_cell_sharp_samples`). -/
theorem problem1_of_seven_cell_sharp_samples
    (samples : ∀ A : Nat, ∃ (w : Nat) (ages : List Nat), (ages.map (row w)).Nodup ∧
      A * 13^w < ages.length * 11^w) : Rule30Prize.Problem1 :=
  problem1_of_seven_cell_sharp_growth ((growth_iff_samples 13 11).mpr samples)

/-- Five pairs per forty-one positions suffice (`five_in_fortyOne`, density `5/41 ≈ 0.12195`).
Follows from `HorizontalCap 10 13 11` since `13^41 < 4^5 * 11^41`. -/
theorem five_in_fortyOne (h : PairDensity 5 41) : Rule30Prize.Problem1 :=
  problem1_of_hearing_and_pairs (K := 10) (p := 13) (q := 11) (by decide) (by decide)
    seven_cell_sharp_horizontal_cap (by decide) h

/-- Four pairs per thirty-three positions suffice (`four_in_thirtyThree`, density `4/33 ≈ 0.12121`).
Follows from `HorizontalCap 10 13 11` since `13^33 < 4^4 * 11^33`. -/
theorem four_in_thirtyThree (h : PairDensity 4 33) : Rule30Prize.Problem1 :=
  problem1_of_hearing_and_pairs (K := 10) (p := 13) (q := 11) (by decide) (by decide)
    seven_cell_sharp_horizontal_cap (by decide) h

/-- Seven pairs per fifty-eight positions suffice (`seven_in_fiftyEight`, density `7/58 ≈ 0.12069`).
Follows from `HorizontalCap 10 13 11` since `13^58 < 4^7 * 11^58`. -/
theorem seven_in_fiftyEight (h : PairDensity 7 58) : Rule30Prize.Problem1 :=
  problem1_of_hearing_and_pairs (K := 10) (p := 13) (q := 11) (by decide) (by decide)
    seven_cell_sharp_horizontal_cap (by decide) h

/-- Implication chain of pair-density hypotheses (`pairDensity_sharpened_chain`).
`PairDensity 1 7 → PairDensity 2 15 → PairDensity 5 38 → PairDensity 3 23 → PairDensity 4 31 → PairDensity 13 101 → PairDensity 1 8 → PairDensity 15 121 → PairDensity 5 41 → PairDensity 4 33 → PairDensity 7 58`. -/
theorem pairDensity_sharpened_chain :
    (PairDensity 1 7 → PairDensity 2 15) ∧
    (PairDensity 2 15 → PairDensity 5 38) ∧
    (PairDensity 5 38 → PairDensity 3 23) ∧
    (PairDensity 3 23 → PairDensity 4 31) ∧
    (PairDensity 4 31 → PairDensity 13 101) ∧
    (PairDensity 13 101 → PairDensity 1 8) ∧
    (PairDensity 1 8 → PairDensity 15 121) ∧
    (PairDensity 15 121 → PairDensity 5 41) ∧
    (PairDensity 5 41 → PairDensity 4 33) ∧
    (PairDensity 4 33 → PairDensity 7 58) :=
  ⟨pairDensity_mono (by decide) (by decide),
   pairDensity_mono (by decide) (by decide),
   pairDensity_mono (by decide) (by decide),
   pairDensity_mono (by decide) (by decide),
   pairDensity_mono (by decide) (by decide),
   pairDensity_mono (by decide) (by decide),
   pairDensity_mono (by decide) (by decide),
   pairDensity_mono (by decide) (by decide),
   pairDensity_mono (by decide) (by decide),
   pairDensity_mono (by decide) (by decide)⟩

/-! ## Positive-Entropy Bridges via `Rule30PhaseCensus` -/

section PositiveEntropy

open Rule30MaskedJen Rule30PhaseCensus

private def obs7 (t n : Nat) : List Bool := segment (orCol 0) t n

private theorem seg7_add (f : Nat → Bool) (t m n : Nat) :
    segment f t (m + n) = segment f t m ++ segment f (t + m) n := by
  induction m generalizing t with
  | zero => simp [segment]
  | succ m ih =>
    simpa only [Nat.succ_add, segment, List.cons_append, List.cons.injEq, true_and,
      show t + 1 + m = t + (m + 1) by omega] using congrArg (f t :: ·) (ih (t + 1))

private theorem seg7_cut (f : Nat → Bool) (t n k : Nat) (h : n ≤ k) :
    (segment f t k).take n = segment f t n := by
  induction n generalizing t k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => simp [segment, ih (t + 1) k (by omega)]

private theorem seg7_length (f : Nat → Bool) (t n : Nat) : (segment f t n).length = n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp [segment, ih]

private theorem seg7_take_succ (f : Nat → Bool) (t n : Nat) :
    (segment f t (n + 1)).take n = segment f t n :=
  seg7_cut f t n (n + 1) (Nat.le_succ n)

private theorem point7 {f : Nat → Bool} {a b n : Nat} (h : segment f a n = segment f b n)
    (j : Nat) (hj : j < n) : f (a + j) = f (b + j) := by
  induction n generalizing a b j with
  | zero => omega
  | succ n ih =>
    have hh := List.cons.inj h
    cases j with
    | zero => simpa using hh.1
    | succ j =>
      simpa only [show a + (j + 1) = a + 1 + j by omega, show b + (j + 1) = b + 1 + j by omega] using
        ih hh.2 j (by omega)

private noncomputable def decode7 (w : Nat) (c m : List Bool) : List Bool :=
  row w (Classical.epsilon (fun t => clock t (w + 1) = c ∧ obs7 t w = m))

private theorem decode7_row (w t : Nat) :
    decode7 w (clock t (w + 1)) (obs7 t w) = row w t := by
  let u := Classical.epsilon (fun b => clock b (w + 1) = clock t (w + 1) ∧ obs7 b w = obs7 t w)
  have witness : ∃ b, clock b (w + 1) = clock t (w + 1) ∧ obs7 b w = obs7 t w := ⟨t, rfl, rfl⟩
  have equal : clock u (w + 1) = clock t (w + 1) ∧ obs7 u w = obs7 t w :=
    Classical.epsilon_spec witness
  apply List.map_congr_left
  intro k hk
  have h := (determine (i := 0) w (fun i hi => point7 equal.1 i (by omega))
    (fun i hi => point7 equal.2 i hi) k 0 (by have := List.mem_range.mp hk; omega)).1
  simpa [u, decode7] using h

private noncomputable def fibre7 (w : Nat) (c : List Bool) : List (List Bool) :=
  (Rule30Certificates.HorizontalDiversitySevenSharp.words (c.take w) 0).map (decode7 w c)

private theorem fibre7_mem (t w : Nat) : row w t ∈ fibre7 w (clock t (w + 1)) := by
  have obs := Rule30Certificates.HorizontalDiversitySevenSharp.observations_mem seed t w
  simp only [evol_seed] at obs
  have oo : orCol 0 = (fun k => cell k 0 || cell k 1) := rfl
  apply List.mem_map.mpr
  exact ⟨obs7 t w, by simpa [clock, obs7, oo, seg7_take_succ] using obs, decode7_row w t⟩

private theorem fibre7_size (c : List Bool) {w : Nat} (hw : w ≤ c.length) :
    (fibre7 w c).length ≤ 10 * 13 ^ w / 11 ^ w := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 11))).mpr
  have e : (c.take w).length = w := by simp [Nat.min_eq_left hw]
  simpa only [fibre7, List.length_map, e] using
    Rule30Certificates.HorizontalDiversitySevenSharp.masked_word_count (c.take w)

private theorem cover7_size (words : List (List Bool)) (w : Nat)
    (size : ∀ c ∈ words, w ≤ c.length) :
    (words.flatMap (fibre7 w)).length ≤ words.length * (10 * 13 ^ w / 11 ^ w) := by
  induction words with
  | nil => simp
  | cons c rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add (fibre7_size c (size c (by simp)))
      (ih (fun z hz => size z (by simp [hz])))) (Nat.le_of_eq (Nat.add_comm ..))

/-- Seven-cell `L = 11` bound on horizontal vocabulary from any cover of observed length-`(w+1)` center
words, without any periodicity assumption. -/
theorem horizontal_from_clocks_seven_sharp (w : Nat) (words : List (List Bool))
    (size : ∀ c ∈ words, c.length = w + 1) (cover : ∀ t, clock t (w + 1) ∈ words) :
    H w ≤ words.length * (10 * 13 ^ w / 11 ^ w) := by
  apply Nat.le_trans (count_le_cover (L := words.flatMap (fibre7 w)) _)
  · exact cover7_size words w (fun c hc => by have := size c hc; omega)
  · intro t
    exact List.mem_flatMap.mpr ⟨_, cover t, fibre7_mem t w⟩

/-- Cofinal temporal-vocabulary growth forced by `PairDensity a b` through the seven-cell `L = 11`
channel `10 * (13/11)^w`. -/
theorem pairDensity_forces_temporal_growth_sharp {a b : Nat} (_hb : 0 < b)
    (ab : PairDensity a b) (L : Nat) :
    ∃ s ≥ L, ∀ words : List (List Bool),
      (∀ c ∈ words, c.length = s + 1) → (∀ t, clock t (s + 1) ∈ words) →
      (4 ^ a * 11 ^ b) ^ s ≤ (10 * words.length) ^ b * (13 ^ b) ^ s := by
  obtain ⟨s, hs, N, hN, c, hm⟩ := ab L
  refine ⟨s, hs, ?_⟩
  intro words size cover
  have gain : (4 ^ a) ^ s ≤ (H s) ^ b := by
    have hh : ((4 ^ a) ^ s) ^ N ≤ ((H s) ^ b) ^ N := calc
      ((4 ^ a) ^ s) ^ N = 4 ^ (a * (s * N)) := by
        rw [← Nat.pow_mul, ← Nat.pow_mul]
      _ ≤ 4 ^ (b * pairSum c.pairs s) := Nat.pow_le_pow_right (by decide) hm
      _ = (4 ^ pairSum c.pairs s) ^ b := by rw [← Nat.pow_mul, Nat.mul_comm]
      _ ≤ ((H s) ^ N) ^ b := Nat.pow_le_pow_left (vocabulary_budget c) b
      _ = ((H s) ^ b) ^ N := Nat.pow_right_comm ..
    exact Nat.le_of_not_lt (fun h => (Nat.not_lt_of_ge hh) (Nat.pow_lt_pow_left h (by omega)))
  have h := Nat.le_trans (Nat.mul_le_mul_right (11 ^ s) (horizontal_from_clocks_seven_sharp s words size cover))
    (show words.length * (10 * 13 ^ s / 11 ^ s) * 11 ^ s ≤ (10 * words.length) * 13 ^ s by
      rw [Nat.mul_assoc, Nat.mul_comm 10 words.length, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..))
  calc
    (4 ^ a * 11 ^ b) ^ s = (4 ^ a) ^ s * (11 ^ s) ^ b := by rw [Nat.mul_pow, Nat.pow_right_comm 11]
    _ ≤ (H s) ^ b * (11 ^ s) ^ b := Nat.mul_le_mul_right _ gain
    _ = (H s * 11 ^ s) ^ b := (Nat.mul_pow ..).symm
    _ ≤ ((10 * words.length) * 13 ^ s) ^ b := Nat.pow_le_pow_left h b
    _ = (10 * words.length) ^ b * (13 ^ b) ^ s := by rw [Nat.mul_pow, Nat.pow_right_comm 13]

private def blocks7 (words : List (List Bool)) : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => words.flatMap (fun u => (blocks7 words n).map (u ++ ·))

private theorem blocks7_size (words : List (List Bool)) (n : Nat) :
    (blocks7 words n).length = words.length ^ n := by
  have const_sum (L : List (List Bool)) (v : Nat) :
      (L.map (fun _ => v)).sum = L.length * v := by
    induction L with
    | nil => simp
    | cons _ tail ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  induction n with
  | zero => simp [blocks7]
  | succ n ih =>
    rw [blocks7, List.length_flatMap]
    simp [ih, Nat.pow_succ, Nat.mul_comm, const_sum]

private theorem blocks7_mem (words : List (List Bool)) (k T : Nat)
    (cover : ∀ t, T ≤ t → clock t k ∈ words) (r t : Nat) (ht : T ≤ t) :
    clock t (k * r) ∈ blocks7 words r := by
  induction r generalizing t with
  | zero => simp [clock, segment, blocks7]
  | succ r ih =>
    rw [Nat.mul_succ, Nat.add_comm (k * r) k]
    exact List.mem_flatMap.mpr ⟨clock t k, cover t ht, List.mem_map.mpr
      ⟨_, ih (t + k) (by omega), (seg7_add _ _ _ _).symm⟩⟩

private theorem expand_eventual_cover {k n m T : Nat} (hn : n ≤ k * m) (words : List (List Bool))
    (cover : ∀ t, T ≤ t → clock t k ∈ words) :
    ∃ out : List (List Bool), out.length ≤ T + words.length ^ m ∧
      (∀ c ∈ out, c.length = n) ∧ ∀ t, clock t n ∈ out := by
  let early := (List.range T).map (fun t => clock t n)
  let late := ((blocks7 words m).map (List.take n)).filter (fun x => x.length == n)
  refine ⟨early ++ late, ?_, ?_, ?_⟩
  · rw [List.length_append]
    have h1 : early.length = T := by simp [early]
    have h2 : late.length ≤ words.length ^ m := by
      simpa [late, blocks7_size] using
        List.length_filter_le (fun x : List Bool => x.length == n) ((blocks7 words m).map (List.take n))
    omega
  · intro c hc
    rcases List.mem_append.mp hc with he | hl
    · obtain ⟨t, _, rfl⟩ := List.mem_map.mp he
      exact seg7_length _ t n
    · exact beq_iff_eq.mp (List.mem_filter.mp hl).2
  · intro t
    by_cases ht : t < T
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)
    · refine List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_map.mpr
        ⟨_, blocks7_mem words k T cover m t (by omega), seg7_cut _ _ _ _ hn⟩, ?_⟩)
      simp [clock, seg7_length]

private theorem gap7 (a b K : Nat) (ha : 0 < a) (hab : a < b) :
    ∃ L, ∀ s ≥ L, K * a ^ s < b ^ s := by
  have h (s : Nat) : (s + a) * a ^ s ≤ a * b ^ s := by
    induction s with
    | zero => simp
    | succ s ih =>
      have one : (s + 1 + a) * a ≤ (a + 1) * (s + a) := calc
        _ = (s + a) * a + a := by rw [show s + 1 + a = (s + a) + 1 by omega, Nat.add_mul, Nat.one_mul]
        _ ≤ (s + a) * a + (s + a) := Nat.add_le_add_left (by omega) _
        _ = _ := by rw [Nat.add_mul a 1 (s + a), Nat.one_mul, Nat.mul_comm a (s + a)]
      calc
        _ = ((s + 1 + a) * a) * a ^ s := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ ((a + 1) * (s + a)) * a ^ s := Nat.mul_le_mul_right _ one
        _ = (a + 1) * ((s + a) * a ^ s) := Nat.mul_assoc ..
        _ ≤ b * (a * b ^ s) := Nat.mul_le_mul (by omega) ih
        _ = _ := by rw [Nat.pow_succ]; ac_rfl
  refine ⟨a * K + 1, ?_⟩
  intro s hs
  apply Nat.lt_of_not_ge
  intro low
  have cmp := Nat.le_trans (h s) (Nat.mul_le_mul_left a low)
  rw [← Nat.mul_assoc] at cmp
  exact Nat.not_lt_of_ge cmp (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos ha))

/-- Single-length exponential cover lower bound from `PairDensity a b` and `HorizontalCap 10 13 11`:
for any eventual cover `words` of length-`k` center temporal words (`∃ T, ∀ t ≥ T, clock t k ∈ words`),
`(4 ^ a * 11 ^ b) ^ k ≤ words.length ^ b * (13 ^ b) ^ k`. -/
theorem every_length_of_pairDensity_sharp {a b : Nat} (hb : 0 < b) (ab : PairDensity a b)
    (k : Nat) (hk : 0 < k) (words : List (List Bool))
    (cover : ∃ T, ∀ t, T ≤ t → clock t k ∈ words) :
    (4 ^ a * 11 ^ b) ^ k ≤ words.length ^ b * (13 ^ b) ^ k := by
  obtain ⟨T, hT⟩ := cover
  let A := 4 ^ a * 11 ^ b
  let B := 13 ^ b
  let V := words.length
  have hv : 0 < V := List.length_pos_of_mem (hT T (Nat.le_refl T))
  change A ^ k ≤ V ^ b * B ^ k
  apply Nat.le_of_not_lt
  intro small
  let C := 10 * (T + 1)
  obtain ⟨L, hL⟩ := gap7 (V ^ b * B ^ k) (A ^ k) (C ^ (b * k) * (V ^ b) ^ (k + 1))
    (Nat.mul_pos (Nat.pow_pos hv) (Nat.pow_pos (Nat.pow_pos (by decide : 0 < 13)))) small
  obtain ⟨s, hs, cofinal⟩ := pairDensity_forces_temporal_growth_sharp hb ab L
  let m := (s + 1) / k + 1
  have hmod := Nat.mod_add_div (s + 1) k
  have hm : s + 1 ≤ k * m := by
    dsimp [m]; rw [Nat.mul_succ]; have := Nat.mod_lt (s + 1) hk; omega
  have upper : k * m ≤ s + (k + 1) := by dsimp [m]; rw [Nat.mul_succ]; omega
  obtain ⟨out, sz, sizes, all⟩ := expand_eventual_cover hm words hT
  have hvm_pos : 1 ≤ V ^ m := Nat.pow_pos hv
  have sz' : out.length ≤ (T + 1) * V ^ m := by
    have htv : T + V ^ m ≤ (T + 1) * V ^ m := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right T hvm_pos) _
    exact Nat.le_trans sz htv
  have h10 : 10 * out.length ≤ C * V ^ m := by
    dsimp only [C]; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 10 sz'
  have hb_s : A ^ s ≤ (C * V ^ m) ^ b * B ^ s :=
    Nat.le_trans (cofinal out sizes all) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h10 b))
  have ee : (V ^ m) ^ (b * k) ≤ (V ^ b) ^ (s + (k + 1)) := calc
    (V ^ m) ^ (b * k) = (V ^ b) ^ (k * m) := by rw [← Nat.pow_mul, ← Nat.pow_mul]; congr 1; ac_rfl
    _ ≤ (V ^ b) ^ (s + (k + 1)) := Nat.pow_le_pow_right (Nat.pow_pos hv) upper
  have impossible : (A ^ k) ^ s ≤ (C ^ (b * k) * (V ^ b) ^ (k + 1)) * (V ^ b * B ^ k) ^ s := calc
    (A ^ k) ^ s = (A ^ s) ^ k := Nat.pow_right_comm ..
    _ ≤ ((C * V ^ m) ^ b * B ^ s) ^ k := Nat.pow_le_pow_left hb_s k
    _ = C ^ (b * k) * (V ^ m) ^ (b * k) * (B ^ k) ^ s := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_pow, Nat.pow_right_comm B]
    _ ≤ C ^ (b * k) * (V ^ b) ^ (s + (k + 1)) * (B ^ k) ^ s :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ee)
    _ = (C ^ (b * k) * (V ^ b) ^ (k + 1)) * (V ^ b * B ^ k) ^ s := by
      rw [Nat.pow_add, Nat.mul_pow (V ^ b) (B ^ k) s]; ac_rfl
  exact Nat.not_lt_of_ge impossible (hL s hs)

/-- Exact positive topological entropy margin under `PairDensity 1 8` (`13^8 < 4 * 11^8`,
so `c = 1/4 - log₂(13/11) > 0`). -/
theorem one_in_eight_entropy_margin : 13 ^ 8 < 4 * 11 ^ 8 := by decide +kernel

/-- Exact positive topological entropy margin under `PairDensity 7 58` (`13^58 < 4^7 * 11^58`,
so `c = 14/58 - log₂(13/11) > 0`). -/
theorem seven_in_fiftyEight_entropy_margin : 13 ^ 58 < 4 ^ 7 * 11 ^ 58 := by decide +kernel

/-- Positive-Entropy Cover Bound under `PairDensity 1 8` (`one_in_eight_every_length`):
every eventual cover `words` of length-`k` center temporal words satisfies
`(4 * 11 ^ 8) ^ k ≤ words.length ^ 8 * (13 ^ 8) ^ k` (`words.length ≥ 2^(c * k)` with
`c = 1/4 - log₂(13/11) > 0`). -/
theorem one_in_eight_every_length (ab : PairDensity 1 8)
    (k : Nat) (hk : 0 < k) (words : List (List Bool))
    (cover : ∃ T, ∀ t, T ≤ t → clock t k ∈ words) :
    (4 * 11 ^ 8) ^ k ≤ words.length ^ 8 * (13 ^ 8) ^ k := by
  simpa only [Nat.pow_one] using every_length_of_pairDensity_sharp (by decide) ab k hk words cover

/-- Positive-Entropy Cover Bound under `PairDensity 7 58` (`seven_in_fiftyEight_every_length`):
every eventual cover `words` of length-`k` center temporal words satisfies
`(4 ^ 7 * 11 ^ 58) ^ k ≤ words.length ^ 58 * (13 ^ 58) ^ k` (`words.length ≥ 2^(c * k)` with
`c = 7/29 - log₂(13/11) > 0`). -/
theorem seven_in_fiftyEight_every_length (ab : PairDensity 7 58)
    (k : Nat) (hk : 0 < k) (words : List (List Bool))
    (cover : ∃ T, ∀ t, T ≤ t → clock t k ∈ words) :
    (4 ^ 7 * 11 ^ 58) ^ k ≤ words.length ^ 58 * (13 ^ 58) ^ k :=
  every_length_of_pairDensity_sharp (by decide) ab k hk words cover

end PositiveEntropy

end Ruliology.CellularAutomata.Rule30HorizontalHearingSharpened
