module

public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30RingOrbits

/-!
# Rule 30: period-12 travelling subshift, multi-column observation fibers, and single-column transducer

In the co-moving frame moving one cell right per tick (`Rule30RingOrbits.Phi`, iterate
`Rule30RingOrbits.orbit`), a bi-infinite configuration `z : Int → Bool` satisfies
`orbit z 12 = z` if and only if `Rule30Realization.evol z 12 (i + 12) = z i` for all `i : Int`
(`Rule30RingOrbits.orbit_eq_iff`). Prior catalog modules establish that `12` is the least moving
return period admitting positive spatial entropy (`Rule30MovingWaves`, two 34-cell tiles, rate
`1 / 34`) and give a three-tile period-12 code of length 34 (`Rule30TernaryWaves`, rate
`log2(3) / 34`).

This module studies a variable-length prefix-free Markov code `Y_12` over three atomic words
`Code3 = {A4 (14), C4 (20), D4 (14)}` forbidding only the consecutive pair `(A4, D4)`:

1. Bi-infinite travelling subshift (`y12_travelling_sft_iff_orbit12`): `streamRow` injects
   `Nat → Code3` into `Int → Bool` (tiling `C4` periodically on `i < 0` and concatenating `s` on
   `i ≥ 0`). Within `streamRow`, `orbit (streamRow s) 12 = streamRow s` (equivalently for
   `Rule30Realization.evol · 12 (· + 12)`) holds if and only if
   `∀ k, validPair (s k) (s (k + 1)) = true`, and `{A4, C4}^ℕ` embeds injectively into period-12
   returning rows. This does not classify all period-12 rows or assert least period 12.
2. Exact 28th-order recurrence and sign change (`y12_perron_recurrence_and_root_bracket`):
   `allY12Bitstrings n` enumerates `y12Count n` distinct complete admissible `Y_12` concatenations
   of exact bit-length `n` (vanishing at odd `n`), every one appearing on `[0, n)` of a bi-infinite
   configuration with `orbit z 12 = z`. The counts satisfy
   `y12Count (n + 28) + y12Count n = 2 * y12Count (n + 14) + y12Count (n + 8)` for all `n`, and
   the integer polynomial `r^28 - 2 r^14 - r^8 + 1` changes sign between `10600 / 10000` and
   `10601 / 10000`.
3. All-width co-moving observation fibers (`y12_all_width_observation_fiber_and_sharp_wall`):
   every admissible stream starting with `A4` or `C4` produces the same 5-column co-moving
   periodic wall (`wall5Bit`) for all phases `j` and all `t : Nat`, while column `5` separates
   `A4^∞` from `C4 · A4^∞` at some tick for every phase `j < 12`. Prepending any finite prefix `P`
   with `1 ≤ W ≤ P.length + 5` embeds an uncountable binary family (at phase `0`) into a single
   permanent `W`-column co-moving observation fiber of `Rule30Realization.evol`; arbitrary prefixes
   need not preserve `orbit z 12 = z`.
4. Exact 36-state, 96-transition single-center-column transducer
   (`y12_center_column_transducer_context_independent`,
   `y12_center_column_transducer_injective`,
   `y12_center_column_density_spectrum`): across all 36 states `(ph, r0) ∈ Fin 12 × Code3` and 96
   valid transitions `(ph, r0, X)`, the vertical column block emitted under `Rule30Realization.evol`
   on any bi-infinite `orbit z 12 = z` with the stated compatible right window depends only on
   `(ph, r0, X)` and agrees for all `t : Nat` with `transducerStream (ph, r0) u t` along compatible
   admissible leftward streams `u`. One-block emissions can overlap, but two emitted blocks
   identify the first input symbol from a fixed state, making `transducerStream st` injective from
   each of the 36 states (at most 36 `(state, stream)` pairs per output). Integer Bellman-Ford
   potentials and explicit closed cycles determine the sharp closed-walk black-density bounds
   `[11 / 24, 3 / 5]` on even phases (where `3 / 5` matches the stationary rectangle bulk ceiling
   of `Rule30BulkStationaryDensity`, a separate observable) and `[7 / 16, 6 / 11]` on odd phases,
   giving sharp overall bounds `[7 / 16, 3 / 5]`.

The construction starts from bi-infinite two-sided travelling configurations rather than the
single-seed evolution `Rule30Jen.cell`; Rule 30 Prize Problems 1, 2, and 3 remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Y12CenterColumnTransducer

open Rule30Jen (rule)
open Rule30Realization (evol)
open Rule30RingOrbits (Phi orbit orbit_evol orbit_eq_iff orbit_add)

-- =============================================================================
-- SECTION 1: ATOMIC CODEWORDS, FINITE LIST EVOLUTION, AND BI-INFINITE `Y_12`
-- =============================================================================

/-- The three atomic prefix-free codewords of the period-12 travelling subshift `Y_12`. -/
inductive Code3 where
  | A4
  | C4
  | D4
  deriving DecidableEq

/-- Bit patterns of `A4` (length 14), `C4` (length 20), and `D4` (length 14). -/
def codeWord : Code3 → List Bool
  | .A4 => [false, false, false, true, true, true, false, false, false, false, false, false, false, true]
  | .C4 => [false, false, false, true, true, true, false, false, false, true, true, true, true, true, true, false, false, false, false, true]
  | .D4 => [false, false, false, true, true, true, true, true, true, false, false, false, false, true]

/-- Markov transition rule of `Y_12`: every adjacent pair is allowed except `(A4, D4)`. -/
def validPair : Code3 → Code3 → Bool
  | .A4, .D4 => false
  | _, _ => true

/-- Concatenate a finite codeword list into a `List Bool`. -/
def flattenCodes : List Code3 → List Bool
  | [] => []
  | c :: cs => codeWord c ++ flattenCodes cs

/-- Fuel-bounded bit reader for an infinite codeword stream `s : Nat → Code3`. -/
def readCodes : Nat → (Nat → Code3) → Nat → Bool
  | 0, s, i => (codeWord (s 0)).getD i false
  | fuel + 1, s, i =>
    let w0 := codeWord (s 0)
    if i < w0.length then w0.getD i false
    else readCodes fuel (fun k => s (k + 1)) (i - w0.length)

/-- Bi-infinite configuration placing `s 0, s 1, ...` on `i ≥ 0` and periodic `C4` on `i < 0`. -/
def streamRow (s : Nat → Code3) (i : Int) : Bool :=
  if 0 ≤ i then readCodes i.toNat s i.toNat
  else (codeWord .C4).getD (i % 20).toNat false

/-- One finite-list co-moving Rule 30 step using `Rule30Jen.rule`, shrinking length by 2. -/
def stepT30List : List Bool → List Bool
  | a :: b :: c :: rest => rule a b c :: stepT30List (b :: c :: rest)
  | _ => []

/-- Table `[xs, stepT30List xs, ..., stepT30List^(n - 1) xs]` of `n` consecutive co-moving rows. -/
def t30Table : Nat → List Bool → List (List Bool)
  | 0, _ => []
  | n + 1, xs => xs :: t30Table n (stepT30List xs)

private theorem codeWord_len_ge_14 (c : Code3) : 14 ≤ (codeWord c).length := by
  cases c <;> decide

private theorem mem_allCode3 (c : Code3) : c ∈ [Code3.A4, .C4, .D4] := by
  cases c <;> decide

private theorem orbit_local (p : Nat) {x y : Int → Bool} {i : Int}
    (h : ∀ k ≤ 2 * p, x (i + (k : Int)) = y (i + (k : Int))) :
    orbit x p i = orbit y p i := by
  induction p generalizing i with
  | zero =>
    simpa [orbit] using h 0 (Nat.zero_le _)
  | succ p ih =>
    show xor (orbit x p i) (orbit x p (i + 1) || orbit x p (i + 2)) =
      xor (orbit y p i) (orbit y p (i + 1) || orbit y p (i + 2))
    have h0 := ih (i := i) (fun k hk => h k (by omega))
    have h1 := ih (i := i + 1) (fun k hk => by
      have ha : i + 1 + (k : Int) = i + ((1 + k : Nat) : Int) := by omega
      rw [ha]; exact h (1 + k) (by omega))
    have h2 := ih (i := i + 2) (fun k hk => by
      have ha : i + 2 + (k : Int) = i + ((2 + k : Nat) : Int) := by omega
      rw [ha]; exact h (2 + k) (by omega))
    rw [h0, h1, h2]

private theorem orbit_shift (p : Nat) (off : Int) (x : Int → Bool) (i : Int) :
    orbit (fun n => x (off + n)) p i = orbit x p (off + i) := by
  induction p generalizing i with
  | zero => rfl
  | succ p ih =>
    show xor (orbit (fun n => x (off + n)) p i)
        (orbit (fun n => x (off + n)) p (i + 1) || orbit (fun n => x (off + n)) p (i + 2)) =
      xor (orbit x p (off + i))
        (orbit x p (off + i + 1) || orbit x p (off + i + 2))
    rw [ih i, ih (i + 1), ih (i + 2)]
    have h1 : off + (i + 1) = off + i + 1 := by omega
    have h2 : off + (i + 2) = off + i + 2 := by omega
    rw [h1, h2]

private theorem stepT30List_len : ∀ (xs : List Bool),
    (stepT30List xs).length = xs.length - 2
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | _ :: b :: c :: rest => by
    dsimp [stepT30List]
    rw [stepT30List_len (b :: c :: rest)]
    simp

private theorem stepT30List_getD : ∀ (xs : List Bool) (i : Nat),
    i + 2 < xs.length →
    (stepT30List xs).getD i false =
      rule (xs.getD i false) (xs.getD (i + 1) false) (xs.getD (i + 2) false)
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | [_, _], _, h => by simp at h; omega
  | _ :: _ :: _ :: _, 0, _ => rfl
  | _ :: b :: c :: rest, i + 1, h => by
    dsimp [stepT30List]
    rw [List.length_cons] at h
    exact stepT30List_getD (b :: c :: rest) i (by omega)

private theorem repeat_stepT30List_len : ∀ (p : Nat) (xs : List Bool),
    (Nat.repeat stepT30List p xs).length = xs.length - 2 * p
  | 0, _ => by simp [Nat.repeat]
  | p + 1, xs => by
    dsimp [Nat.repeat]
    rw [stepT30List_len, repeat_stepT30List_len p xs]
    omega

private theorem repeat_stepT30List_val : ∀ (p : Nat) (xs : List Bool) (z : Int → Bool) (anchor : Int),
    (∀ k < xs.length, z (anchor + (k : Int)) = xs.getD k false) →
    ∀ i, i + 2 * p < xs.length →
      (Nat.repeat stepT30List p xs).getD i false = orbit z p (anchor + (i : Int))
  | 0, xs, z, anchor, hz, i, hi => (hz i (by omega)).symm
  | p + 1, xs, z, anchor, hz, i, hi => by
    dsimp [Nat.repeat]
    have hlen : i + 2 < (Nat.repeat stepT30List p xs).length := by
      rw [repeat_stepT30List_len]; omega
    rw [stepT30List_getD _ i hlen,
        repeat_stepT30List_val p xs z anchor hz i (by omega),
        repeat_stepT30List_val p xs z anchor hz (i + 1) (by omega),
        repeat_stepT30List_val p xs z anchor hz (i + 2) (by omega)]
    have h1 : anchor + ((i + 1 : Nat) : Int) = anchor + (i : Int) + 1 := by omega
    have h2 : anchor + ((i + 2 : Nat) : Int) = anchor + (i : Int) + 2 := by omega
    rw [h1, h2]
    rfl

private theorem repeat_stepT30List_comm : ∀ (r : Nat) (xs : List Bool),
    Nat.repeat stepT30List r (stepT30List xs) = Nat.repeat stepT30List (r + 1) xs
  | 0, _ => rfl
  | r + 1, xs => by
    change stepT30List (Nat.repeat stepT30List r (stepT30List xs)) =
      stepT30List (Nat.repeat stepT30List (r + 1) xs)
    rw [repeat_stepT30List_comm r xs]

private theorem t30Table_getD : ∀ (n r : Nat) (xs : List Bool),
    r < n → (t30Table n xs).getD r [] = Nat.repeat stepT30List r xs
  | 0, _, _, h => by omega
  | _ + 1, 0, _, _ => rfl
  | n + 1, r + 1, xs, h => by
    have hcons : (t30Table (n + 1) xs).getD (r + 1) [] = (t30Table n (stepT30List xs)).getD r [] := rfl
    rw [hcons, t30Table_getD n r (stepT30List xs) (by omega), repeat_stepT30List_comm]

private theorem orbit_mul12_of_fix12 {z : Int → Bool} (hfix : orbit z 12 = z) (q : Nat) :
    orbit z (12 * q) = z := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have hmul : 12 * (q + 1) = 12 * q + 12 := by omega
    rw [hmul, orbit_add, ih, hfix]

private theorem orbit_mod12_of_fix12 {z : Int → Bool} (hfix : orbit z 12 = z) (t : Nat) :
    orbit z t = orbit z (t % 12) := by
  have hdiv : t = 12 * (t / 12) + t % 12 := by omega
  conv => lhs; rw [hdiv]
  rw [orbit_add, orbit_mul12_of_fix12 hfix (t / 12)]

private theorem evol_shift_mul12_of_fix12 {z : Int → Bool} (hfix : orbit z 12 = z)
    (q s : Nat) (p : Int) :
    evol z (s + 12 * q) (p + ((12 * q : Nat) : Int)) = evol z s p := by
  have h1 : evol z (s + 12 * q) (p + ((12 * q : Nat) : Int)) =
      orbit z (12 * q + s) (p - (s : Int)) := by
    rw [orbit_evol]
    congr 1
    · omega
    · omega
  rw [h1, orbit_add, orbit_mul12_of_fix12 hfix q, orbit_evol]
  congr 1
  omega

private def checkTriple12 (X Y Z : Code3) : Bool :=
  let wX := codeWord X
  let xyz := wX ++ codeWord Y ++ codeWord Z
  (Nat.repeat stepT30List 12 xyz).take wX.length == wX

private theorem all_27_triples_dichotomy_bool :
    ([Code3.A4, .C4, .D4].all fun X =>
      [Code3.A4, .C4, .D4].all fun Y =>
        [Code3.A4, .C4, .D4].all fun Z =>
          checkTriple12 X Y Z == validPair X Y) = true := by decide +kernel

private theorem checkTriple12_eq_validPair (X Y Z : Code3) :
    checkTriple12 X Y Z = validPair X Y := by
  have h1 := List.all_eq_true.mp all_27_triples_dichotomy_bool X (mem_allCode3 X)
  have h2 := List.all_eq_true.mp h1 Y (mem_allCode3 Y)
  have h3 := List.all_eq_true.mp h2 Z (mem_allCode3 Z)
  exact beq_iff_eq.mp h3

private theorem triple_orbit12_iff (X Y Z : Code3) (z : Int → Bool) (anchor : Int)
    (hz : ∀ k < (codeWord X ++ codeWord Y ++ codeWord Z).length,
      z (anchor + (k : Int)) = (codeWord X ++ codeWord Y ++ codeWord Z).getD k false) :
    (∀ i < (codeWord X).length, orbit z 12 (anchor + (i : Int)) = (codeWord X).getD i false) ↔
      validPair X Y = true := by
  have hY14 := codeWord_len_ge_14 Y
  have hZ14 := codeWord_len_ge_14 Z
  have hxyz_len : (codeWord X ++ codeWord Y ++ codeWord Z).length =
      (codeWord X).length + (codeWord Y).length + (codeWord Z).length := by
    rw [List.length_append, List.length_append]
  have hout_len : (Nat.repeat stepT30List 12 (codeWord X ++ codeWord Y ++ codeWord Z)).length =
      (codeWord X ++ codeWord Y ++ codeWord Z).length - 24 := repeat_stepT30List_len 12 _
  have hchk := checkTriple12_eq_validPair X Y Z
  constructor
  · intro hall
    rw [← hchk]
    dsimp [checkTriple12]
    rw [beq_iff_eq]
    have htake_len : ((Nat.repeat stepT30List 12 (codeWord X ++ codeWord Y ++ codeWord Z)).take (codeWord X).length).length =
        (codeWord X).length := by
      rw [List.length_take]
      omega
    apply List.ext_getElem htake_len
    intro i hi1 hi2
    have hgd := repeat_stepT30List_val 12 (codeWord X ++ codeWord Y ++ codeWord Z) z anchor hz i (by omega)
    rw [List.getElem_take]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at hgd
    have hri := hall i hi2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2] at hri
    exact hgd.trans hri
  · intro hvp i hi
    rw [hvp] at hchk
    dsimp [checkTriple12] at hchk
    have htake_eq : (Nat.repeat stepT30List 12 (codeWord X ++ codeWord Y ++ codeWord Z)).take (codeWord X).length = codeWord X :=
      beq_iff_eq.mp hchk
    rw [← repeat_stepT30List_val 12 (codeWord X ++ codeWord Y ++ codeWord Z) z anchor hz i (by omega)]
    have htk : ((Nat.repeat stepT30List 12 (codeWord X ++ codeWord Y ++ codeWord Z)).take (codeWord X).length).getD i false =
        (Nat.repeat stepT30List 12 (codeWord X ++ codeWord Y ++ codeWord Z)).getD i false := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
    rw [← htk, htake_eq]

private theorem codeWord_prefix_free (c1 c2 : Code3) {r1 r2 : List Bool}
    (h : codeWord c1 ++ r1 = codeWord c2 ++ r2) : c1 = c2 ∧ r1 = r2 := by
  have hsame : c1 = c2 := by
    by_cases hne : c1 = c2
    · exact hne
    · exfalso
      have hdiff : ∃ j, j < (codeWord c1).length ∧ j < (codeWord c2).length ∧
          (codeWord c1).getD j false ≠ (codeWord c2).getD j false := by
        cases c1 <;> cases c2 <;> first
          | exact absurd rfl hne
          | exact ⟨6, by decide, by decide, by decide⟩
          | exact ⟨9, by decide, by decide, by decide⟩
      rcases hdiff with ⟨j, hj1, hj2, hneq⟩
      have heq_j : (codeWord c1 ++ r1).getD j false = (codeWord c2 ++ r2).getD j false := by rw [h]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj1, List.getElem?_append_left hj2] at heq_j
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at hneq
      exact hneq heq_j
  subst hsame
  refine ⟨rfl, ?_⟩
  have hd : List.drop (codeWord c1).length (codeWord c1 ++ r1) =
            List.drop (codeWord c1).length (codeWord c1 ++ r2) := by rw [h]
  rwa [List.drop_append_length, List.drop_append_length] at hd

private theorem flattenCodes_injective : ∀ {ws1 ws2 : List Code3},
    flattenCodes ws1 = flattenCodes ws2 → ws1 = ws2
  | [], [], _ => rfl
  | c :: _, [], h => by
    dsimp [flattenCodes] at h
    have hlen := congrArg List.length h
    rw [List.length_append] at hlen
    have h14 := codeWord_len_ge_14 c
    have h0 : ([] : List Bool).length = 0 := rfl
    rw [h0] at hlen
    omega
  | [], c :: _, h => by
    dsimp [flattenCodes] at h
    have hlen := congrArg List.length h
    rw [List.length_append] at hlen
    have h14 := codeWord_len_ge_14 c
    have h0 : ([] : List Bool).length = 0 := rfl
    rw [h0] at hlen
    omega
  | c1 :: cs1, c2 :: cs2, h => by
    dsimp [flattenCodes] at h
    rcases codeWord_prefix_free c1 c2 h with ⟨rfl, hrest⟩
    rw [flattenCodes_injective hrest]

private theorem readCodes_irrel : ∀ (f1 f2 : Nat) (s : Nat → Code3) (i : Nat),
    i ≤ f1 → i ≤ f2 → readCodes f1 s i = readCodes f2 s i
  | 0, 0, _, _, _, _ => rfl
  | 0, _ + 1, s, i, hi1, _ => by
    have hi0 : i = 0 := by omega
    subst hi0
    have h0 : 0 < (codeWord (s 0)).length := by have := codeWord_len_ge_14 (s 0); omega
    dsimp [readCodes]
    simp [h0]
  | _ + 1, 0, s, i, _, hi2 => by
    have hi0 : i = 0 := by omega
    subst hi0
    have h0 : 0 < (codeWord (s 0)).length := by have := codeWord_len_ge_14 (s 0); omega
    dsimp [readCodes]
    simp [h0]
  | f1 + 1, f2 + 1, s, i, hi1, hi2 => by
    dsimp [readCodes]
    by_cases hlt : i < (codeWord (s 0)).length
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have h14 := codeWord_len_ge_14 (s 0)
      exact readCodes_irrel f1 f2 (fun k => s (k + 1)) (i - (codeWord (s 0)).length)
        (by omega) (by omega)

private theorem streamRow_nat_unfold (s : Nat → Code3) (i : Nat) :
    streamRow s (i : Int) =
      if i < (codeWord (s 0)).length then (codeWord (s 0)).getD i false
      else streamRow (fun k => s (k + 1)) ((i - (codeWord (s 0)).length : Nat) : Int) := by
  dsimp [streamRow]
  have h14 := codeWord_len_ge_14 (s 0)
  rw [readCodes_irrel i (i + 1) s i (Nat.le_refl _) (by omega)]
  dsimp [readCodes]
  by_cases hlt : i < (codeWord (s 0)).length
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    exact readCodes_irrel i (i - (codeWord (s 0)).length) (fun k => s (k + 1))
      (i - (codeWord (s 0)).length) (by omega) (Nat.le_refl _)

private theorem streamRow_nat_shift_first (s : Nat → Code3) (j : Nat) :
    streamRow s (((codeWord (s 0)).length + j : Nat) : Int) =
      streamRow (fun k => s (k + 1)) (j : Int) := by
  rw [streamRow_nat_unfold]
  have hnot : ¬ ((codeWord (s 0)).length + j < (codeWord (s 0)).length) := by omega
  simp [hnot]

private theorem streamRow_prefix3 (s : Nat → Code3) (k : Nat)
    (hk : k < (codeWord (s 0) ++ codeWord (s 1) ++ codeWord (s 2)).length) :
    streamRow s (0 + (k : Int)) =
      (codeWord (s 0) ++ codeWord (s 1) ++ codeWord (s 2)).getD k false := by
  rw [Int.zero_add]
  rw [List.append_assoc] at hk ⊢
  rw [streamRow_nat_unfold]
  by_cases hk0 : k < (codeWord (s 0)).length
  · simp only [hk0, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left hk0]
  · simp only [hk0, ↓reduceIte]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt hk0)]
    rw [streamRow_nat_unfold]
    by_cases hk1 : k - (codeWord (s 0)).length < (codeWord (s 1)).length
    · simp only [hk1, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left hk1]
    · simp only [hk1, ↓reduceIte, List.getElem?_append_right (Nat.le_of_not_lt hk1)]
      rw [streamRow_nat_unfold]
      have hk2 : k - (codeWord (s 0)).length - (codeWord (s 1)).length < (codeWord (s 2)).length := by
        simp only [List.length_append] at hk
        omega
      simp [hk2, List.getD_eq_getElem?_getD]

private theorem streamRow_injective_aux {s1 s2 : Nat → Code3}
    (h : ∀ n : Nat, streamRow s1 (n : Int) = streamRow s2 (n : Int)) : s1 = s2 := by
  funext k
  induction k generalizing s1 s2 with
  | zero =>
    by_cases heq : s1 0 = s2 0
    · exact heq
    · exfalso
      have hdiff : ∃ j, j < (codeWord (s1 0)).length ∧ j < (codeWord (s2 0)).length ∧
          (codeWord (s1 0)).getD j false ≠ (codeWord (s2 0)).getD j false := by
        cases hc1 : s1 0 <;> cases hc2 : s2 0 <;> rw [hc1, hc2] at heq <;> first
          | exact absurd rfl heq
          | exact ⟨6, by decide, by decide, by decide⟩
          | exact ⟨9, by decide, by decide, by decide⟩
      rcases hdiff with ⟨j, hj1, hj2, hneq⟩
      have hj_eq : streamRow s1 (j : Int) = streamRow s2 (j : Int) := h j
      rw [streamRow_nat_unfold s1 j, streamRow_nat_unfold s2 j] at hj_eq
      simp only [hj1, hj2, ↓reduceIte] at hj_eq
      exact hneq hj_eq
  | succ k ih =>
    have h0 : s1 0 = s2 0 := by
      by_cases heq : s1 0 = s2 0
      · exact heq
      · exfalso
        have hdiff : ∃ j, j < (codeWord (s1 0)).length ∧ j < (codeWord (s2 0)).length ∧
            (codeWord (s1 0)).getD j false ≠ (codeWord (s2 0)).getD j false := by
          cases hc1 : s1 0 <;> cases hc2 : s2 0 <;> rw [hc1, hc2] at heq <;> first
            | exact absurd rfl heq
            | exact ⟨6, by decide, by decide, by decide⟩
            | exact ⟨9, by decide, by decide, by decide⟩
        rcases hdiff with ⟨j, hj1, hj2, hneq⟩
        have hj_eq : streamRow s1 (j : Int) = streamRow s2 (j : Int) := h j
        rw [streamRow_nat_unfold s1 j, streamRow_nat_unfold s2 j] at hj_eq
        simp only [hj1, hj2, ↓reduceIte] at hj_eq
        exact hneq hj_eq
    apply ih (s1 := fun m => s1 (m + 1)) (s2 := fun m => s2 (m + 1))
    intro j
    rw [← streamRow_nat_shift_first s1 j, ← streamRow_nat_shift_first s2 j, h0]
    exact h ((codeWord (s2 0)).length + j)

private theorem streamRow_neg_block (s : Nat → Code3) (q : Int) (hq : q < 0) (m : Nat) (hm : m < 20) :
    streamRow s (20 * q + (m : Int)) = (codeWord .C4).getD m false := by
  have hneg : ¬ (0 ≤ 20 * q + (m : Int)) := by omega
  have hmod : ((20 * q + (m : Int)) % 20).toNat = m := by omega
  dsimp [streamRow]
  simp only [hneg, ↓reduceIte, hmod]

private theorem streamRow_orbit12_iff (s : Nat → Code3) :
    orbit (streamRow s) 12 = streamRow s ↔
      ∀ k : Nat, validPair (s k) (s (k + 1)) = true := by
  have hshift_k : ∀ (k : Nat) (s : Nat → Code3),
      ∃ off : Nat, ∀ j : Nat,
        streamRow s ((off + j : Nat) : Int) = streamRow (fun m => s (k + m)) (j : Int) := by
    intro k
    induction k with
    | zero =>
      intro s
      exact ⟨0, fun j => by simp⟩
    | succ k ih =>
      intro s
      rcases ih (fun m => s (1 + m)) with ⟨off1, hoff1⟩
      refine ⟨(codeWord (s 0)).length + off1, fun j => ?_⟩
      rw [Nat.add_assoc, streamRow_nat_shift_first s (off1 + j)]
      have hfn : (fun k_1 => s (k_1 + 1)) = (fun m => s (1 + m)) := by
        funext m; congr 1; omega
      rw [hfn, hoff1 j]
      congr 1; funext m; congr 1; omega
  constructor
  · intro hfix k
    rcases hshift_k k s with ⟨off, hoff⟩
    let s' : Nat → Code3 := fun m => s (k + m)
    have hfix' : ∀ i < (codeWord (s' 0)).length,
        orbit (streamRow s') 12 (0 + (i : Int)) = (codeWord (s' 0)).getD i false := by
      intro i hi
      rw [Int.zero_add]
      have hloc : orbit (streamRow s') 12 (i : Int) =
          orbit (fun n => streamRow s ((off : Int) + n)) 12 (i : Int) := by
        apply orbit_local 12
        intro d _
        have h1 : (i : Int) + (d : Int) = ((i + d : Nat) : Int) := by omega
        have h2 : (off : Int) + ((i + d : Nat) : Int) = ((off + (i + d) : Nat) : Int) := by omega
        rw [h1, h2, hoff (i + d)]
      rw [hloc, orbit_shift 12 (off : Int) (streamRow s) (i : Int), hfix]
      have h3 : (off : Int) + (i : Int) = ((off + i : Nat) : Int) := by omega
      rw [h3, hoff i, streamRow_nat_unfold]
      dsimp only [s'] at hi ⊢
      rw [Nat.add_zero] at hi ⊢
      simp [hi]
    have h0 : s' 0 = s k := rfl
    have h1 : s' 1 = s (k + 1) := rfl
    have hmp := (triple_orbit12_iff (s' 0) (s' 1) (s' 2) (streamRow s') 0
      (fun m hm => streamRow_prefix3 s' m hm)).mp hfix'
    rwa [h0, h1] at hmp
  · intro hvalid
    have hnonneg : ∀ (n : Nat) (s' : Nat → Code3),
        (∀ k : Nat, validPair (s' k) (s' (k + 1)) = true) →
        orbit (streamRow s') 12 (n : Int) = streamRow s' (n : Int) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro s' hv'
        by_cases hn : n < (codeWord (s' 0)).length
        · have h0 := (triple_orbit12_iff (s' 0) (s' 1) (s' 2) (streamRow s') 0
            (fun m hm => streamRow_prefix3 s' m hm)).mpr (hv' 0) n hn
          rw [Int.zero_add] at h0
          rw [h0, streamRow_nat_unfold]
          simp [hn]
        · let L0 := (codeWord (s' 0)).length
          have hL0 := codeWord_len_ge_14 (s' 0)
          let s1 : Nat → Code3 := fun k => s' (k + 1)
          have hv1 : ∀ k, validPair (s1 k) (s1 (k + 1)) = true := fun k => hv' (k + 1)
          have hsplit : (n : Int) = (L0 : Int) + ((n - L0 : Nat) : Int) := by omega
          rw [hsplit, ← orbit_shift 12 (L0 : Int) (streamRow s') ((n - L0 : Nat) : Int)]
          have hloc : orbit (fun j => streamRow s' ((L0 : Int) + j)) 12 ((n - L0 : Nat) : Int) =
              orbit (streamRow s1) 12 ((n - L0 : Nat) : Int) := by
            apply orbit_local 12
            intro d _
            have ha : (L0 : Int) + (((n - L0 : Nat) : Int) + (d : Int)) =
                ((L0 + (n - L0 + d) : Nat) : Int) := by omega
            have hb : ((n - L0 : Nat) : Int) + (d : Int) = ((n - L0 + d : Nat) : Int) := by omega
            rw [ha, hb, streamRow_nat_shift_first s' (n - L0 + d)]
          rw [hloc, ih (n - L0) (by omega) s1 hv1]
          have hc : (L0 : Int) + ((n - L0 : Nat) : Int) = ((L0 + (n - L0) : Nat) : Int) := by omega
          rw [hc, streamRow_nat_shift_first s' (n - L0)]
    funext i
    by_cases hi : 0 ≤ i
    · have hni : i = (i.toNat : Int) := by omega
      rw [hni]
      exact hnonneg i.toNat s hvalid
    · by_cases h1 : -20 ≤ i
      · let r : Nat := (i + 20).toNat
        have hr : r < 20 := by omega
        have hi_eq : i = -20 + (r : Int) := by omega
        have hwin : ∀ k < (codeWord .C4 ++ codeWord (s 0) ++ codeWord (s 1)).length,
            streamRow s (-20 + (k : Int)) =
              (codeWord .C4 ++ codeWord (s 0) ++ codeWord (s 1)).getD k false := by
          intro k hk
          have hC4 : (codeWord .C4).length = 20 := rfl
          rw [List.append_assoc] at hk ⊢
          by_cases hk0 : k < 20
          · have hlt : k < (codeWord .C4).length := by rw [hC4]; exact hk0
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
            have hq : (-20 : Int) + (k : Int) = 20 * (-1 : Int) + (k : Int) := by omega
            rw [hq, streamRow_neg_block s (-1) (by omega) k hk0, List.getD_eq_getElem?_getD]
          · have hge : (codeWord .C4).length ≤ k := by rw [hC4]; omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hC4]
            have hpos : (-20 : Int) + (k : Int) = 0 + ((k - 20 : Nat) : Int) := by omega
            have hk_sub : k - 20 < (codeWord (s 0) ++ codeWord (s 1)).length := by
              simp only [List.length_append, hC4] at hk ⊢; omega
            have hk3 : k - 20 < (codeWord (s 0) ++ codeWord (s 1) ++ codeWord (s 2)).length := by
              simp only [List.length_append] at hk_sub ⊢; omega
            rw [hpos, streamRow_prefix3 s (k - 20) hk3]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk_sub]
        have hres := (triple_orbit12_iff .C4 (s 0) (s 1) (streamRow s) (-20) hwin).mpr
          (by cases s 0 <;> rfl) r hr
        rw [hi_eq, hres]
        have hq : (-20 : Int) + (r : Int) = 20 * (-1 : Int) + (r : Int) := by omega
        rw [hq]
        exact (streamRow_neg_block s (-1) (by omega) r hr).symm
      · by_cases h2 : -40 ≤ i
        · let r : Nat := (i + 40).toNat
          have hr : r < 20 := by omega
          have hi_eq : i = -40 + (r : Int) := by omega
          have hwin : ∀ k < (codeWord .C4 ++ codeWord .C4 ++ codeWord (s 0)).length,
              streamRow s (-40 + (k : Int)) =
                (codeWord .C4 ++ codeWord .C4 ++ codeWord (s 0)).getD k false := by
            intro k hk
            have hC4 : (codeWord .C4).length = 20 := rfl
            rw [List.append_assoc] at hk ⊢
            by_cases hk0 : k < 20
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hC4]; exact hk0)]
              have hq : (-40 : Int) + (k : Int) = 20 * (-2 : Int) + (k : Int) := by omega
              rw [hq, streamRow_neg_block s (-2) (by omega) k hk0, List.getD_eq_getElem?_getD]
            · have hge0 : (codeWord .C4).length ≤ k := by rw [hC4]; omega
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge0, hC4]
              by_cases hk1 : k - 20 < 20
              · have hlt1 : k - 20 < (codeWord .C4).length := by rw [hC4]; exact hk1
                simp only [List.getElem?_append_left hlt1]
                have hq : (-40 : Int) + (k : Int) = 20 * (-1 : Int) + ((k - 20 : Nat) : Int) := by omega
                rw [hq, streamRow_neg_block s (-1) (by omega) (k - 20) hk1, List.getD_eq_getElem?_getD]
              · have hge1 : (codeWord .C4).length ≤ k - 20 := by rw [hC4]; omega
                simp only [List.getElem?_append_right hge1, hC4]
                have hk2 : k - 20 - 20 < (codeWord (s 0)).length := by
                  simp only [List.length_append, hC4] at hk; omega
                have hpos : (-40 : Int) + (k : Int) = ((k - 20 - 20 : Nat) : Int) := by omega
                rw [hpos, streamRow_nat_unfold]
                simp [hk2, List.getD_eq_getElem?_getD]
          have hres := (triple_orbit12_iff .C4 .C4 (s 0) (streamRow s) (-40) hwin).mpr rfl r hr
          rw [hi_eq, hres]
          have hq : (-40 : Int) + (r : Int) = 20 * (-2 : Int) + (r : Int) := by omega
          rw [hq]
          exact (streamRow_neg_block s (-2) (by omega) r hr).symm
        · let q : Int := i / 20
          let r : Nat := (i % 20).toNat
          have hq_le : q ≤ -3 := by omega
          have hr : r < 20 := by omega
          have hi_eq : i = 20 * q + (r : Int) := by omega
          have hwin : ∀ k < (codeWord .C4 ++ codeWord .C4 ++ codeWord .C4).length,
              streamRow s (20 * q + (k : Int)) =
                (codeWord .C4 ++ codeWord .C4 ++ codeWord .C4).getD k false := by
            intro k hk
            have hC4 : (codeWord .C4).length = 20 := rfl
            rw [List.append_assoc] at hk ⊢
            by_cases hk0 : k < 20
            · have hlt0 : k < (codeWord .C4).length := by rw [hC4]; exact hk0
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt0]
              rw [streamRow_neg_block s q (by omega) k hk0, List.getD_eq_getElem?_getD]
            · have hge0 : (codeWord .C4).length ≤ k := by rw [hC4]; omega
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge0, hC4]
              by_cases hk1 : k - 20 < 20
              · have hlt1 : k - 20 < (codeWord .C4).length := by rw [hC4]; exact hk1
                simp only [List.getElem?_append_left hlt1]
                have ha : 20 * q + (k : Int) = 20 * (q + 1) + ((k - 20 : Nat) : Int) := by omega
                rw [ha, streamRow_neg_block s (q + 1) (by omega) (k - 20) hk1, List.getD_eq_getElem?_getD]
              · have hge1 : (codeWord .C4).length ≤ k - 20 := by rw [hC4]; omega
                simp only [List.getElem?_append_right hge1, hC4]
                have hk2 : k - 20 - 20 < 20 := by
                  simp only [List.length_append, hC4] at hk; omega
                have ha : 20 * q + (k : Int) = 20 * (q + 2) + ((k - 20 - 20 : Nat) : Int) := by omega
                rw [ha, streamRow_neg_block s (q + 2) (by omega) (k - 20 - 20) hk2, List.getD_eq_getElem?_getD]
          have hres := (triple_orbit12_iff .C4 .C4 .C4 (streamRow s) (20 * q) hwin).mpr rfl r hr
          rw [hi_eq, hres]
          exact (streamRow_neg_block s q (by omega) r hr).symm

/-- Exact period-12 return characterization within `streamRow` (periodic `C4` on negative sites,
code boundaries anchored at `0`): `streamRow` and `flattenCodes` are injective,
`orbit (streamRow s) 12 = streamRow s` (equivalently
`∀ i, evol (streamRow s) 12 (i + 12) = streamRow s i`) holds if and only if
`∀ k, validPair (s k) (s (k + 1)) = true`, and `{A4, C4}^ℕ` embeds injectively into
`{z | orbit z 12 = z}`. -/
theorem y12_travelling_sft_iff_orbit12 :
    (∀ s1 s2 : Nat → Code3, streamRow s1 = streamRow s2 → s1 = s2) ∧
    (∀ ws1 ws2 : List Code3, flattenCodes ws1 = flattenCodes ws2 → ws1 = ws2) ∧
    (∀ s : Nat → Code3,
      orbit (streamRow s) 12 = streamRow s ↔ ∀ k : Nat, validPair (s k) (s (k + 1)) = true) ∧
    (∀ s : Nat → Code3,
      (∀ i : Int, evol (streamRow s) 12 (i + 12) = streamRow s i) ↔
        ∀ k : Nat, validPair (s k) (s (k + 1)) = true) ∧
    (∀ b : Nat → Bool,
      orbit (streamRow (fun k => if b k then .C4 else .A4)) 12 =
        streamRow (fun k => if b k then .C4 else .A4)) ∧
    (∀ b1 b2 : Nat → Bool,
      streamRow (fun k => if b1 k then .C4 else .A4) =
        streamRow (fun k => if b2 k then .C4 else .A4) → b1 = b2) := by
  refine ⟨fun _ _ h => streamRow_injective_aux (fun n => congrFun h (n : Int)),
    fun _ _ h => flattenCodes_injective h,
    streamRow_orbit12_iff,
    fun s => (orbit_eq_iff (streamRow s) 12).symm.trans (streamRow_orbit12_iff s),
    ?_, ?_⟩
  · intro b
    apply (streamRow_orbit12_iff _).mpr
    intro k
    cases b k <;> cases b (k + 1) <;> rfl
  · intro b1 b2 h
    have hs := streamRow_injective_aux (fun n => congrFun h (n : Int))
    funext k
    have hk : (if b1 k then Code3.C4 else Code3.A4) = (if b2 k then Code3.C4 else Code3.A4) :=
      congrFun hs k
    cases hb1 : b1 k <;> cases hb2 : b2 k <;> rw [hb1, hb2] at hk <;> first | rfl | cases hk

-- =============================================================================
-- SECTION 2: EXACT 28TH-ORDER PERRON RECURRENCE AND BI-INFINITE WORD REALIZATION
-- =============================================================================

/-- Admissibility of a finite codeword list (no consecutive `(A4, D4)`). -/
def validWordList : List Code3 → Bool
  | [] => true
  | [_] => true
  | c1 :: c2 :: rest => validPair c1 c2 && validWordList (c2 :: rest)

private def startsWithD4 : List Code3 → Bool
  | .D4 :: _ => true
  | _ => false

/-- Sliding history of `(D4-starting, non-D4-starting)` admissible `Y_12` codeword lists by exact
bit-length `m, m - 1, ..., 0`. -/
def y12Hist : Nat → List (List (List Code3) × List (List Code3))
  | 0 => [([], [[]])]
  | m + 1 =>
    let prev := y12Hist m
    let p14 := prev.getD 13 ([], [])
    let p20 := prev.getD 19 ([], [])
    let dWords := (p14.1 ++ p14.2).map (Code3.D4 :: ·)
    let nonDWords := p14.2.map (Code3.A4 :: ·) ++ (p20.1 ++ p20.2).map (Code3.C4 :: ·)
    (dWords, nonDWords) :: prev

/-- Duplicate-free list of all bit-length-`n` admissible `Y_12` bitstrings. -/
def allY12Bitstrings (n : Nat) : List (List Bool) :=
  let pair := (y12Hist n).headD ([], [])
  (pair.1 ++ pair.2).map flattenCodes

/-- Exact count of distinct bit-length-`n` admissible `Y_12` bitstrings. -/
def y12Count (n : Nat) : Nat :=
  (allY12Bitstrings n).length

private def y12PairAt (n : Nat) : List (List Code3) × List (List Code3) :=
  (y12Hist n).headD ([], [])

private theorem y12Hist_getD : ∀ (m k : Nat),
    (y12Hist m).getD k ([], []) = if k ≤ m then y12PairAt (m - k) else ([], [])
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | m + 1, 0 => by simp [y12PairAt, y12Hist]
  | m + 1, k + 1 => by
    have h := y12Hist_getD m k
    have hget : (y12Hist (m + 1)).getD (k + 1) ([], []) = (y12Hist m).getD k ([], []) := rfl
    rw [hget, h]
    by_cases hle : k ≤ m
    · have hle' : k + 1 ≤ m + 1 := by omega
      have hsub : m + 1 - (k + 1) = m - k := by omega
      simp [hle, hle', hsub]
    · have hle' : ¬ (k + 1 ≤ m + 1) := by omega
      simp [hle, hle']

private theorem y12PairAt_succ (m : Nat) :
    y12PairAt (m + 1) =
      let p14 := if 13 ≤ m then y12PairAt (m - 13) else ([], [])
      let p20 := if 19 ≤ m then y12PairAt (m - 19) else ([], [])
      ((p14.1 ++ p14.2).map (Code3.D4 :: ·),
       p14.2.map (Code3.A4 :: ·) ++ (p20.1 ++ p20.2).map (Code3.C4 :: ·)) := by
  have hh : y12PairAt (m + 1) = (y12Hist (m + 1)).headD ([], []) := rfl
  rw [hh]
  dsimp only [y12Hist, List.headD]
  rw [y12Hist_getD m 13, y12Hist_getD m 19]

private theorem y12Count_eq_pair (n : Nat) :
    y12Count n = (y12PairAt n).1.length + (y12PairAt n).2.length := by
  dsimp [y12Count, allY12Bitstrings, y12PairAt]
  rw [List.length_map, List.length_append]

private theorem y12Count_perron_recurrence (n : Nat) :
    y12Count (n + 28) + y12Count n = 2 * y12Count (n + 14) + y12Count (n + 8) := by
  have hp28 : y12PairAt (n + 28) =
      (((y12PairAt (n + 14)).1 ++ (y12PairAt (n + 14)).2).map (Code3.D4 :: ·),
       (y12PairAt (n + 14)).2.map (Code3.A4 :: ·) ++
         ((y12PairAt (n + 8)).1 ++ (y12PairAt (n + 8)).2).map (Code3.C4 :: ·)) := by
    have h := y12PairAt_succ (n + 27)
    have h1 : n + 27 + 1 = n + 28 := by omega
    have h13 : 13 ≤ n + 27 := by omega
    have h19 : 19 ≤ n + 27 := by omega
    have hs1 : n + 27 - 13 = n + 14 := by omega
    have hs2 : n + 27 - 19 = n + 8 := by omega
    rw [h1] at h
    simpa only [h13, h19, hs1, hs2, ↓reduceIte] using h
  have hp14_1 : ((y12PairAt (n + 14)).1).length = y12Count n := by
    have h := y12PairAt_succ (n + 13)
    have h1 : n + 13 + 1 = n + 14 := by omega
    have h13 : 13 ≤ n + 13 := by omega
    have hs1 : n + 13 - 13 = n := by omega
    rw [h1] at h
    have hfst := congrArg Prod.fst h
    simp only [h13, hs1, ↓reduceIte] at hfst
    rw [hfst, List.length_map, List.length_append, ← y12Count_eq_pair]
  have h14 := y12Count_eq_pair (n + 14)
  have h8 := y12Count_eq_pair (n + 8)
  have h28 := y12Count_eq_pair (n + 28)
  rw [hp28] at h28
  simp only [List.length_append, List.length_map] at h28
  omega

private theorem y12PairAt_spec (n : Nat) :
    (∀ ws, ws ∈ (y12PairAt n).1 ↔ (validWordList ws = true ∧ (flattenCodes ws).length = n ∧ startsWithD4 ws = true)) ∧
    (∀ ws, ws ∈ (y12PairAt n).2 ↔ (validWordList ws = true ∧ (flattenCodes ws).length = n ∧ startsWithD4 ws = false)) ∧
    (y12PairAt n).1.Nodup ∧ (y12PairAt n).2.Nodup := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      change (∀ ws, ws ∈ ([] : List (List Code3)) ↔ _) ∧
        (∀ ws, ws ∈ ([[]] : List (List Code3)) ↔ _) ∧
        ([] : List (List Code3)).Nodup ∧ ([[]] : List (List Code3)).Nodup
      refine ⟨?_, ?_, List.Pairwise.nil, List.Pairwise.cons (fun _ h => by simp at h) List.Pairwise.nil⟩
      · intro ws
        simp only [List.not_mem_nil, false_iff]
        rintro ⟨_, hbl, hsd⟩
        cases ws with
        | nil => simp [startsWithD4] at hsd
        | cons c rest =>
          have h14 := codeWord_len_ge_14 c
          simp only [flattenCodes, List.length_append] at hbl
          omega
      · intro ws
        simp only [List.mem_singleton]
        constructor
        · rintro rfl; exact ⟨rfl, rfl, rfl⟩
        · rintro ⟨_, hbl, _⟩
          cases ws with
          | nil => rfl
          | cons c rest =>
            have h14 := codeWord_len_ge_14 c
            simp only [flattenCodes, List.length_append] at hbl
            omega
    | succ m =>
      rw [y12PairAt_succ m]
      have valid_cons (c : Code3) (rest : List Code3) :
          validWordList (c :: rest) =
            ((if c == .A4 then !startsWithD4 rest else true) && validWordList rest) := by
        cases rest with
        | nil => cases c <;> rfl
        | cons c2 rs =>
          dsimp [validWordList]
          cases c <;> cases c2 <;> simp [startsWithD4, validPair]
      have nodup_cons {c : Code3} {xs : List (List Code3)} (hnd : xs.Nodup) :
          (xs.map (c :: ·)).Nodup := by
        induction xs with
        | nil => exact List.Pairwise.nil
        | cons u us ihu =>
          rcases List.pairwise_cons.mp hnd with ⟨hnot, htail⟩
          refine List.Pairwise.cons ?_ (ihu htail)
          intro y hy heq
          rcases List.mem_map.mp hy with ⟨w2, hw2, rfl⟩
          injection heq with _ hu_eq
          subst hu_eq
          exact hnot u hw2 rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro ws
        simp only [List.mem_map]
        constructor
        · rintro ⟨rest, hmem, rfl⟩
          by_cases h13 : 13 ≤ m
          · simp only [h13, ↓reduceIte, List.mem_append] at hmem
            rcases ih (m - 13) (by omega) with ⟨ih1, ih2, _, _⟩
            rcases hmem with hm1 | hm2
            · rcases (ih1 rest).mp hm1 with ⟨hv, hbl, _⟩
              refine ⟨?_, ?_, rfl⟩
              · rw [valid_cons]; simpa using hv
              · simp only [flattenCodes, List.length_append]; change 14 + (flattenCodes rest).length = m + 1; omega
            · rcases (ih2 rest).mp hm2 with ⟨hv, hbl, _⟩
              refine ⟨?_, ?_, rfl⟩
              · rw [valid_cons]; simpa using hv
              · simp only [flattenCodes, List.length_append]; change 14 + (flattenCodes rest).length = m + 1; omega
          · simp [h13] at hmem
        · rintro ⟨hv, hbl, hsd⟩
          cases ws with
          | nil => simp [startsWithD4] at hsd
          | cons c rest =>
            cases c with
            | A4 => simp [startsWithD4] at hsd
            | C4 => simp [startsWithD4] at hsd
            | D4 =>
              simp only [flattenCodes, List.length_append] at hbl
              change 14 + (flattenCodes rest).length = m + 1 at hbl
              have h13 : 13 ≤ m := by omega
              have hbl_r : (flattenCodes rest).length = m - 13 := by omega
              rw [valid_cons] at hv
              have hvr : validWordList rest = true := by simpa using hv
              rcases ih (m - 13) (by omega) with ⟨ih1, ih2, _, _⟩
              refine ⟨rest, ?_, rfl⟩
              simp only [h13, ↓reduceIte, List.mem_append]
              cases hsd_r : startsWithD4 rest
              · exact Or.inr ((ih2 rest).mpr ⟨hvr, hbl_r, hsd_r⟩)
              · exact Or.inl ((ih1 rest).mpr ⟨hvr, hbl_r, hsd_r⟩)
      · intro ws
        simp only [List.mem_append, List.mem_map]
        constructor
        · rintro (⟨rest, hmem, rfl⟩ | ⟨rest, hmem, rfl⟩)
          · by_cases h13 : 13 ≤ m
            · simp only [h13, ↓reduceIte] at hmem
              rcases ih (m - 13) (by omega) with ⟨_, ih2, _, _⟩
              rcases (ih2 rest).mp hmem with ⟨hv, hbl, hsd_r⟩
              refine ⟨?_, ?_, rfl⟩
              · rw [valid_cons, hsd_r]; simpa using hv
              · simp only [flattenCodes, List.length_append]; change 14 + (flattenCodes rest).length = m + 1; omega
            · simp [h13] at hmem
          · by_cases h19 : 19 ≤ m
            · simp only [h19, ↓reduceIte] at hmem
              rcases ih (m - 19) (by omega) with ⟨ih1, ih2, _, _⟩
              rcases hmem with hm1 | hm2
              · rcases (ih1 rest).mp hm1 with ⟨hv, hbl, _⟩
                refine ⟨?_, ?_, rfl⟩
                · rw [valid_cons]; simpa using hv
                · simp only [flattenCodes, List.length_append]; change 20 + (flattenCodes rest).length = m + 1; omega
              · rcases (ih2 rest).mp hm2 with ⟨hv, hbl, _⟩
                refine ⟨?_, ?_, rfl⟩
                · rw [valid_cons]; simpa using hv
                · simp only [flattenCodes, List.length_append]; change 20 + (flattenCodes rest).length = m + 1; omega
            · simp [h19] at hmem
        · rintro ⟨hv, hbl, hsd⟩
          cases ws with
          | nil => simp [flattenCodes] at hbl
          | cons c rest =>
            cases c with
            | D4 => simp [startsWithD4] at hsd
            | A4 =>
              simp only [flattenCodes, List.length_append] at hbl
              change 14 + (flattenCodes rest).length = m + 1 at hbl
              have h13 : 13 ≤ m := by omega
              have hbl_r : (flattenCodes rest).length = m - 13 := by omega
              rw [valid_cons] at hv
              simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hv
              rcases ih (m - 13) (by omega) with ⟨_, ih2, _, _⟩
              refine Or.inl ⟨rest, ?_, rfl⟩
              simp only [h13, ↓reduceIte]
              exact (ih2 rest).mpr ⟨hv.2, hbl_r, hv.1⟩
            | C4 =>
              simp only [flattenCodes, List.length_append] at hbl
              change 20 + (flattenCodes rest).length = m + 1 at hbl
              have h19 : 19 ≤ m := by omega
              have hbl_r : (flattenCodes rest).length = m - 19 := by omega
              rw [valid_cons] at hv
              have hvr : validWordList rest = true := by simpa using hv
              rcases ih (m - 19) (by omega) with ⟨ih1, ih2, _, _⟩
              refine Or.inr ⟨rest, ?_, rfl⟩
              simp only [h19, ↓reduceIte]
              cases hsd_r : startsWithD4 rest
              · exact Or.inr ((ih2 rest).mpr ⟨hvr, hbl_r, hsd_r⟩)
              · exact Or.inl ((ih1 rest).mpr ⟨hvr, hbl_r, hsd_r⟩)
      · by_cases h13 : 13 ≤ m
        · simp only [h13, ↓reduceIte]
          rcases ih (m - 13) (by omega) with ⟨ih1, ih2, hnd1, hnd2⟩
          apply nodup_cons
          refine List.pairwise_append.mpr ⟨hnd1, hnd2, ?_⟩
          intro u hu v hv heq
          subst heq
          have hsd1 := ((ih1 u).mp hu).2.2
          have hsd2 := ((ih2 u).mp hv).2.2
          rw [hsd1] at hsd2; cases hsd2
        · simp [h13]
      · have hndA : ((if 13 ≤ m then y12PairAt (m - 13) else ([], [])).2.map (Code3.A4 :: ·)).Nodup := by
          by_cases h13 : 13 ≤ m
          · simp only [h13, ↓reduceIte]
            exact nodup_cons (ih (m - 13) (by omega)).2.2.2
          · simp [h13]
        have hndC : (((if 19 ≤ m then y12PairAt (m - 19) else ([], [])).1 ++
                      (if 19 ≤ m then y12PairAt (m - 19) else ([], [])).2).map (Code3.C4 :: ·)).Nodup := by
          by_cases h19 : 19 ≤ m
          · simp only [h19, ↓reduceIte]
            rcases ih (m - 19) (by omega) with ⟨ih1, ih2, hnd1, hnd2⟩
            apply nodup_cons
            refine List.pairwise_append.mpr ⟨hnd1, hnd2, ?_⟩
            intro u hu v hv heq
            subst heq
            have hsd1 := ((ih1 u).mp hu).2.2
            have hsd2 := ((ih2 u).mp hv).2.2
            rw [hsd1] at hsd2; cases hsd2
          · simp [h19]
        refine List.pairwise_append.mpr ⟨hndA, hndC, ?_⟩
        intro u hu v hv heq
        rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hv with ⟨_, _, rfl⟩
        cases heq

private theorem validWordList_padC4 : ∀ (ws : List Code3),
    validWordList ws = true →
    ∀ k : Nat, validPair (ws.getD k .C4) (ws.getD (k + 1) .C4) = true
  | [], _, k => by cases k <;> rfl
  | [c], _, k => by
    cases k with
    | zero => cases c <;> rfl
    | succ _ => rfl
  | c1 :: c2 :: rest, hv, k => by
    dsimp [validWordList] at hv
    simp only [Bool.and_eq_true] at hv
    cases k with
    | zero => exact hv.1
    | succ k' => exact validWordList_padC4 (c2 :: rest) hv.2 k'

private theorem streamRow_padC4_prefix : ∀ (ws : List Code3) (i : Nat),
    i < (flattenCodes ws).length →
    streamRow (fun k => ws.getD k .C4) (i : Int) = (flattenCodes ws).getD i false
  | [], i, hi => by simp [flattenCodes] at hi
  | c :: cs, i, hi => by
    rw [streamRow_nat_unfold]
    dsimp [flattenCodes] at hi ⊢
    change (if i < (codeWord c).length then (codeWord c).getD i false
      else streamRow (fun k => cs.getD k .C4) ((i - (codeWord c).length : Nat) : Int)) = _
    by_cases hlt : i < (codeWord c).length
    · simp only [hlt, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    · simp only [hlt, ↓reduceIte]
      have hr : (codeWord c ++ flattenCodes cs).getD i false =
          (flattenCodes cs).getD (i - (codeWord c).length) false := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt hlt)]
      rw [hr]
      rw [List.length_append] at hi
      exact streamRow_padC4_prefix cs (i - (codeWord c).length) (by omega)

/-- Exact 28th-order recurrence, bi-infinite period-12 realization, and integer sign change for
`Y_12`: for every `n`, `allY12Bitstrings n` is duplicate-free of length `y12Count n`, consists of
all flattened complete admissible `Y_12` word lists of bit-length `n` (vanishing at odd `n`), and
every `bs ∈ allY12Bitstrings n` occurs on `[0, n)` of a bi-infinite configuration `z` with
`orbit z 12 = z`; `y12Count` satisfies
`y12Count (n + 28) + y12Count n = 2 * y12Count (n + 14) + y12Count (n + 8)` for all `n`; and
`r^28 - 2 r^14 - r^8 + 1` is negative at `10600 / 10000` and positive at `10601 / 10000`. -/
theorem y12_perron_recurrence_and_root_bracket :
    (∀ (n : Nat) (bs : List Bool),
      bs ∈ allY12Bitstrings n ↔
        ∃ ws : List Code3, validWordList ws = true ∧ (flattenCodes ws).length = n ∧ flattenCodes ws = bs) ∧
    (∀ n : Nat,
      (allY12Bitstrings n).Nodup ∧
      (allY12Bitstrings n).length = y12Count n ∧
      ∀ bs ∈ allY12Bitstrings n,
        bs.length = n ∧
        ∃ z : Int → Bool, orbit z 12 = z ∧ (∀ i : Int, evol z 12 (i + 12) = z i) ∧
          ∀ i < n, z (i : Int) = bs.getD i false) ∧
    (∀ n : Nat, y12Count (n + 28) + y12Count n = 2 * y12Count (n + 14) + y12Count (n + 8)) ∧
    (10600 ^ 28 + 10000 ^ 28 < 2 * (10600 ^ 14) * (10000 ^ 14) + (10600 ^ 8) * (10000 ^ 20) ∧
     10601 ^ 28 + 10000 ^ 28 > 2 * (10601 ^ 14) * (10000 ^ 14) + (10601 ^ 8) * (10000 ^ 20)) := by
  have hmem_pair (n : Nat) (ws : List Code3) :
      ws ∈ (y12PairAt n).1 ++ (y12PairAt n).2 ↔
        (validWordList ws = true ∧ (flattenCodes ws).length = n) := by
    rw [List.mem_append]
    rcases y12PairAt_spec n with ⟨h1, h2, _, _⟩
    rw [h1 ws, h2 ws]
    cases startsWithD4 ws <;> simp
  have hnd_pair (n : Nat) : ((y12PairAt n).1 ++ (y12PairAt n).2).Nodup := by
    rcases y12PairAt_spec n with ⟨h1, h2, hnd1, hnd2⟩
    refine List.pairwise_append.mpr ⟨hnd1, hnd2, ?_⟩
    intro u hu v hv heq
    subst heq
    have hsd1 := ((h1 u).mp hu).2.2
    have hsd2 := ((h2 u).mp hv).2.2
    rw [hsd1] at hsd2; cases hsd2
  have hmem_bs (n : Nat) (bs : List Bool) :
      bs ∈ allY12Bitstrings n ↔
        ∃ ws : List Code3, validWordList ws = true ∧ (flattenCodes ws).length = n ∧ flattenCodes ws = bs := by
    dsimp [allY12Bitstrings]
    rw [List.mem_map]
    constructor
    · rintro ⟨ws, hws, rfl⟩
      rcases (hmem_pair n ws).mp hws with ⟨hv, hl⟩
      exact ⟨ws, hv, hl, rfl⟩
    · rintro ⟨ws, hv, hl, rfl⟩
      exact ⟨ws, (hmem_pair n ws).mpr ⟨hv, hl⟩, rfl⟩
  refine ⟨hmem_bs, ?_, y12Count_perron_recurrence, ⟨by decide +kernel, by decide +kernel⟩⟩
  intro n
  refine ⟨Rule30Jen.nodup_map_of_inj flattenCodes (hnd_pair n)
    (fun _ _ _ _ h => flattenCodes_injective h), rfl, ?_⟩
  intro bs hbs
  rcases (hmem_bs n bs).mp hbs with ⟨ws, hv, hl, rfl⟩
  have horb : orbit (streamRow (fun k => ws.getD k .C4)) 12 = streamRow (fun k => ws.getD k .C4) :=
    (streamRow_orbit12_iff _).mpr (validWordList_padC4 ws hv)
  refine ⟨hl, streamRow (fun k => ws.getD k .C4), horb,
    (orbit_eq_iff _ 12).mp horb, ?_⟩
  intro i hi
  exact streamRow_padC4_prefix ws i (by omega)

-- =============================================================================
-- SECTION 3: ALL-WIDTH CO-MOVING OBSERVATION FIBERS AND SHARP 5-COLUMN WALL
-- =============================================================================

/-- Bit at column `c < 5` and phase `t < 12` of the common 5-column co-moving wall of `{A4, C4} · Y_12`. -/
def wall5Bit (c t : Nat) : Bool :=
  ([ [false, false, true, false, true, false, true, false, false, true, false, true],
     [false, true, false, true, true, false, true, false, false, true, true, true],
     [false, true, true, false, false, true, true, false, true, false, false, true],
     [true, false, true, false, true, false, true, false, true, false, false, true],
     [true, false, true, false, true, false, true, true, true, false, true, false] ].getD c []).getD t false

/-- Place finite bit prefix `P` on `[0, P.length)` and shift `x` rightward by `P.length` on `i ≥ P.length`. -/
def prependRow (P : List Bool) (x : Int → Bool) (i : Int) : Bool :=
  if i < 0 then false
  else if i.toNat < P.length then P.getD i.toNat false
  else x (i - (P.length : Int))

private def isShieldedTriple (X Y Z : Code3) : Bool :=
  !(X == .D4) && validPair X Y && validPair Y Z

private def checkTripleWall5 (X Y Z : Code3) : Bool :=
  let tbl := t30Table 12 (codeWord X ++ codeWord Y ++ codeWord Z)
  (List.range 12).all fun t =>
    let row := tbl.getD t []
    (List.range 5).all fun c =>
      row.getD c false == wall5Bit c t

private theorem shielded_wall5_and_sep_bool :
    ([Code3.A4, .C4, .D4].all fun X =>
      [Code3.A4, .C4, .D4].all fun Y =>
        [Code3.A4, .C4, .D4].all fun Z =>
          if isShieldedTriple X Y Z then checkTripleWall5 X Y Z else true) &&
    ((Nat.repeat stepT30List 2 (codeWord .A4 ++ codeWord .A4 ++ codeWord .A4)).getD 5 false == true) &&
    ((Nat.repeat stepT30List 2 (codeWord .C4 ++ codeWord .A4 ++ codeWord .A4)).getD 5 false == false) = true := by
  decide +kernel

private theorem prependRow_cons_agree {w : Nat} (hw : 2 ≤ w) {x y : Int → Bool}
    (hxy : ∀ t : Nat, ∀ c < w, orbit x t (c : Int) = orbit y t (c : Int)) (b : Bool) :
    ∀ t : Nat, ∀ c < w + 1,
      orbit (prependRow [b] x) t (c : Int) = orbit (prependRow [b] y) t (c : Int) := by
  have hsh : ∀ (z : Int → Bool) (t c : Nat),
      orbit (prependRow [b] z) t ((c + 1 : Nat) : Int) = orbit z t (c : Int) := by
    intro z t c
    have hc : ((c + 1 : Nat) : Int) = 1 + (c : Int) := by omega
    rw [hc, ← orbit_shift t 1 (prependRow [b] z) (c : Int)]
    apply orbit_local t
    intro k _
    have hge : ¬ (1 + ((c : Int) + (k : Int)) < 0) := by omega
    have hnotlt : ¬ ((1 + ((c : Int) + (k : Int))).toNat < 1) := by omega
    have hsub : 1 + ((c : Int) + (k : Int)) - 1 = (c : Int) + (k : Int) := by omega
    dsimp [prependRow]
    simp only [hge, hnotlt, ↓reduceIte, hsub]
  have hcol0 : ∀ t : Nat, orbit (prependRow [b] x) t 0 = orbit (prependRow [b] y) t 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change xor (orbit (prependRow [b] x) t 0)
          (orbit (prependRow [b] x) t ((0 + 1 : Nat) : Int) ||
            orbit (prependRow [b] x) t ((1 + 1 : Nat) : Int)) =
        xor (orbit (prependRow [b] y) t 0)
          (orbit (prependRow [b] y) t ((0 + 1 : Nat) : Int) ||
            orbit (prependRow [b] y) t ((1 + 1 : Nat) : Int))
      rw [ih, hsh x t 0, hsh x t 1, hsh y t 0, hsh y t 1,
          hxy t 0 (by omega), hxy t 1 (by omega)]
  intro t c hc
  cases c with
  | zero => exact hcol0 t
  | succ c' =>
    rw [hsh x t c', hsh y t c']
    exact hxy t c' (by omega)

private theorem prependRow_cons_eq (b : Bool) (bs : List Bool) (x : Int → Bool) (i : Int) (hi : 0 ≤ i) :
    prependRow (b :: bs) x i = prependRow [b] (prependRow bs x) i := by
  have hnotneg : ¬ (i < 0) := by omega
  dsimp [prependRow]
  rw [ite_eq_right hnotneg, ite_eq_right hnotneg]
  by_cases h0 : i = 0
  · subst h0; rfl
  · have hnot1 : ¬ (i.toNat < 1) := by omega
    have hge1 : ¬ (i - 1 < 0) := by omega
    rw [ite_eq_right hnot1, ite_eq_right hge1]
    by_cases hlt : i.toNat < bs.length + 1
    · have hlt' : (i - 1).toNat < bs.length := by omega
      have hidx : i.toNat = (i - 1).toNat + 1 := by omega
      rw [ite_eq_left hlt, ite_eq_left hlt', hidx]
      rfl
    · have hlt' : ¬ ((i - 1).toNat < bs.length) := by omega
      have hsub : i - ((bs.length : Int) + 1) = i - 1 - (bs.length : Int) := by omega
      rw [ite_eq_right hlt, ite_eq_right hlt', hsub]

private theorem prependRow_wall_growth : ∀ (P : List Bool) {w : Nat}, 2 ≤ w → {x y : Int → Bool} →
    (∀ t : Nat, ∀ c < w, orbit x t (c : Int) = orbit y t (c : Int)) →
    ∀ t : Nat, ∀ c < P.length + w,
      orbit (prependRow P x) t (c : Int) = orbit (prependRow P y) t (c : Int)
  | [], _, _, x, y, hxy, t, c, hc => by
    have hx : orbit (prependRow [] x) t (c : Int) = orbit x t (c : Int) := by
      apply orbit_local t
      intro k _
      have hge : ¬ ((c : Int) + (k : Int) < 0) := by omega
      dsimp [prependRow]
      simp [hge]
    have hy : orbit (prependRow [] y) t (c : Int) = orbit y t (c : Int) := by
      apply orbit_local t
      intro k _
      have hge : ¬ ((c : Int) + (k : Int) < 0) := by omega
      dsimp [prependRow]
      simp [hge]
    rw [hx, hy]
    exact hxy t c (by simpa using hc)
  | b :: bs, w, hw, x, y, hxy, t, c, hc => by
    have ih := prependRow_wall_growth bs hw hxy
    have hstep := prependRow_cons_agree (w := bs.length + w) (by omega) ih b t c
      (by simp only [List.length_cons] at hc; omega)
    have hl : orbit (prependRow (b :: bs) x) t (c : Int) =
        orbit (prependRow [b] (prependRow bs x)) t (c : Int) := by
      apply orbit_local t
      intro k _
      exact prependRow_cons_eq b bs x ((c : Int) + (k : Int)) (by omega)
    have hr : orbit (prependRow (b :: bs) y) t (c : Int) =
        orbit (prependRow [b] (prependRow bs y)) t (c : Int) := by
      apply orbit_local t
      intro k _
      exact prependRow_cons_eq b bs y ((c : Int) + (k : Int)) (by omega)
    rw [hl, hr]
    exact hstep

private theorem prependRow_streamRow_injective (P : List Bool) {s1 s2 : Nat → Code3}
    (h : prependRow P (streamRow s1) = prependRow P (streamRow s2)) : s1 = s2 := by
  apply streamRow_injective_aux
  intro n
  have hn := congrFun h ((P.length : Int) + (n : Int))
  have hge : ¬ ((P.length : Int) + (n : Int) < 0) := by omega
  have hnotlt : ¬ (((P.length : Int) + (n : Int)).toNat < P.length) := by omega
  have hsub : (P.length : Int) + (n : Int) - (P.length : Int) = (n : Int) := by omega
  dsimp [prependRow] at hn
  rw [ite_eq_right hge, ite_eq_right hnotlt, ite_eq_right hge, ite_eq_right hnotlt, hsub] at hn
  exact hn

/-- All-width permanent co-moving observation fiber collision and sharp 5-column wall separation:
every admissible `Y_12` stream starting with `A4` or `C4` matches `wall5Bit c ((t + j) % 12)` on
columns `c < 5` for every phase `j` and every `t : Nat` under `Rule30Realization.evol`, while
column `5` separates `A4^∞` from `C4 · A4^∞` at some tick `t < 12` for every phase `j < 12`. For
every width `W ≥ 1`, every prefix `P` with `W ≤ P.length + 5`, and every phase `j`, all shielded
streams under `prependRow P (orbit (streamRow s) j)` share identical `W`-column co-moving readings
for all `t : Nat`, and at phase `0`, `prependRow P ∘ streamRow` embeds `{A4, C4}^ℕ` injectively
into that single fiber (arbitrary prefixes need not preserve `orbit z 12 = z`). -/
theorem y12_all_width_observation_fiber_and_sharp_wall :
    (∀ (s : Nat → Code3),
      (∀ k : Nat, validPair (s k) (s (k + 1)) = true) →
      s 0 ≠ .D4 →
      ∀ (j t c : Nat), c < 5 →
        evol (orbit (streamRow s) j) t ((c : Int) + (t : Int)) = wall5Bit c ((t + j) % 12)) ∧
    (∀ j < 12, ∃ t < 12,
      evol (orbit (streamRow (fun _ => .A4)) j) t (5 + (t : Int)) ≠
      evol (orbit (streamRow (fun k => if k = 0 then .C4 else .A4)) j) t (5 + (t : Int))) ∧
    (∀ (W : Nat), 1 ≤ W → ∀ (P : List Bool), W ≤ P.length + 5 →
      ∀ (j : Nat) (s1 s2 : Nat → Code3),
        (∀ k : Nat, validPair (s1 k) (s1 (k + 1)) = true) →
        (∀ k : Nat, validPair (s2 k) (s2 (k + 1)) = true) →
        s1 0 ≠ .D4 → s2 0 ≠ .D4 →
        ∀ (t c : Nat), c < W →
          evol (prependRow P (orbit (streamRow s1) j)) t ((c : Int) + (t : Int)) =
          evol (prependRow P (orbit (streamRow s2) j)) t ((c : Int) + (t : Int))) ∧
    (∀ (W : Nat), 1 ≤ W → ∀ (P : List Bool), W ≤ P.length + 5 →
      ∀ (b1 b2 : Nat → Bool),
        (∀ (t c : Nat), c < W →
          evol (prependRow P (streamRow (fun k => if b1 k then .C4 else .A4))) t ((c : Int) + (t : Int)) =
          evol (prependRow P (streamRow (fun k => if b2 k then .C4 else .A4))) t ((c : Int) + (t : Int))) ∧
        (prependRow P (streamRow (fun k => if b1 k then .C4 else .A4)) =
         prependRow P (streamRow (fun k => if b2 k then .C4 else .A4)) → b1 = b2)) := by
  have hb := shielded_wall5_and_sep_bool
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  rcases hb with ⟨⟨hwall, hsepA⟩, hsepC⟩
  have hwall12 : ∀ (X Y Z : Code3) (z : Int → Bool),
      isShieldedTriple X Y Z = true →
      (∀ k < (codeWord X ++ codeWord Y ++ codeWord Z).length,
        z (0 + (k : Int)) = (codeWord X ++ codeWord Y ++ codeWord Z).getD k false) →
      ∀ (t : Nat), t < 12 → ∀ (c : Nat), c < 5 → orbit z t (c : Int) = wall5Bit c t := by
    intro X Y Z z hsh hz t ht c hc
    have h1 := List.all_eq_true.mp hwall X (mem_allCode3 X)
    have h2 := List.all_eq_true.mp h1 Y (mem_allCode3 Y)
    have h3 := List.all_eq_true.mp h2 Z (mem_allCode3 Z)
    simp only [hsh, ↓reduceIte] at h3
    dsimp [checkTripleWall5] at h3
    have ht_ok := List.all_eq_true.mp h3 t (List.mem_range.mpr ht)
    have hc_ok := beq_iff_eq.mp (List.all_eq_true.mp ht_ok c (List.mem_range.mpr hc))
    rw [t30Table_getD 12 t _ ht] at hc_ok
    have hlenX := codeWord_len_ge_14 X
    have hlenY := codeWord_len_ge_14 Y
    have hlenZ := codeWord_len_ge_14 Z
    have hlen3 : 42 ≤ (codeWord X ++ codeWord Y ++ codeWord Z).length := by
      simp only [List.length_append]; omega
    have hv := repeat_stepT30List_val t (codeWord X ++ codeWord Y ++ codeWord Z) z 0 hz c (by omega)
    rw [Int.zero_add] at hv
    rw [← hv, hc_ok]
  have hwall_orbit : ∀ (s : Nat → Code3),
      (∀ k : Nat, validPair (s k) (s (k + 1)) = true) →
      s 0 ≠ .D4 →
      ∀ (j t c : Nat), c < 5 →
        orbit (orbit (streamRow s) j) t (c : Int) = wall5Bit c ((t + j) % 12) := by
    intro s hval hnd j t c hc
    have hfix : orbit (streamRow s) 12 = streamRow s := (streamRow_orbit12_iff s).mpr hval
    rw [← orbit_add, Nat.add_comm j t, orbit_mod12_of_fix12 hfix (t + j)]
    have hsh : isShieldedTriple (s 0) (s 1) (s 2) = true := by
      dsimp [isShieldedTriple]
      have h0 : (s 0 == .D4) = false := by
        cases hc0 : s 0 <;> first | rfl | exact absurd hc0 hnd
      rw [h0, hval 0, hval 1]
      rfl
    exact hwall12 (s 0) (s 1) (s 2) (streamRow s) hsh
      (fun k hk => streamRow_prefix3 s k hk) ((t + j) % 12) (Nat.mod_lt _ (by decide)) c hc
  have hmain_orbit : ∀ (W : Nat), 1 ≤ W → ∀ (P : List Bool), W ≤ P.length + 5 →
      ∀ (j : Nat) (s1 s2 : Nat → Code3),
        (∀ k : Nat, validPair (s1 k) (s1 (k + 1)) = true) →
        (∀ k : Nat, validPair (s2 k) (s2 (k + 1)) = true) →
        s1 0 ≠ .D4 → s2 0 ≠ .D4 →
        ∀ (t c : Nat), c < W →
          orbit (prependRow P (orbit (streamRow s1) j)) t (c : Int) =
          orbit (prependRow P (orbit (streamRow s2) j)) t (c : Int) := by
    intro W _ P hWP j s1 s2 hv1 hv2 hnd1 hnd2 t c hc
    have h5 : ∀ (t' c' : Nat), c' < 5 →
        orbit (orbit (streamRow s1) j) t' (c' : Int) =
        orbit (orbit (streamRow s2) j) t' (c' : Int) := by
      intro t' c' hc'
      rw [hwall_orbit s1 hv1 hnd1 j t' c' hc', hwall_orbit s2 hv2 hnd2 j t' c' hc']
    exact prependRow_wall_growth P (w := 5) (by decide) h5 t c (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hval hnd j t c hc
    rw [← orbit_evol]
    exact hwall_orbit s hval hnd j t c hc
  · intro j hj
    refine ⟨(14 - j) % 12, Nat.mod_lt _ (by decide), ?_⟩
    rw [← orbit_evol, ← orbit_evol, ← orbit_add, ← orbit_add]
    have hfixA : orbit (streamRow (fun _ => .A4)) 12 = streamRow (fun _ => .A4) :=
      (streamRow_orbit12_iff _).mpr (fun _ => rfl)
    have hfixC : orbit (streamRow (fun k => if k = 0 then .C4 else .A4)) 12 =
        streamRow (fun k => if k = 0 then .C4 else .A4) :=
      (streamRow_orbit12_iff _).mpr (fun k => by by_cases hk : k = 0 <;> simp [hk, validPair])
    have hmod2 : (j + (14 - j) % 12) % 12 = 2 := by omega
    rw [orbit_mod12_of_fix12 hfixA, orbit_mod12_of_fix12 hfixC, hmod2]
    have hvA := repeat_stepT30List_val 2 (codeWord .A4 ++ codeWord .A4 ++ codeWord .A4)
      (streamRow (fun _ => .A4)) 0 (fun k hk => streamRow_prefix3 _ k hk) 5 (by decide)
    have hvC := repeat_stepT30List_val 2 (codeWord .C4 ++ codeWord .A4 ++ codeWord .A4)
      (streamRow (fun k => if k = 0 then .C4 else .A4)) 0 (fun k hk => streamRow_prefix3 _ k hk) 5 (by decide)
    rw [Int.zero_add] at hvA hvC
    change orbit (streamRow fun _ => .A4) 2 ((5 : Nat) : Int) ≠
      orbit (streamRow fun k => if k = 0 then .C4 else .A4) 2 ((5 : Nat) : Int)
    rw [← hvA, ← hvC, hsepA, of_decide_eq_true hsepC]
    decide
  · intro W hW P hWP j s1 s2 hv1 hv2 hnd1 hnd2 t c hc
    rw [← orbit_evol, ← orbit_evol]
    exact hmain_orbit W hW P hWP j s1 s2 hv1 hv2 hnd1 hnd2 t c hc
  · intro W hW P hWP b1 b2
    refine ⟨?_, ?_⟩
    · intro t c hc
      let sb1 : Nat → Code3 := fun k => if b1 k then .C4 else .A4
      let sb2 : Nat → Code3 := fun k => if b2 k then .C4 else .A4
      have hv1 : ∀ k, validPair (sb1 k) (sb1 (k + 1)) = true := by
        intro k; dsimp [sb1]; cases b1 k <;> cases b1 (k + 1) <;> rfl
      have hv2 : ∀ k, validPair (sb2 k) (sb2 (k + 1)) = true := by
        intro k; dsimp [sb2]; cases b2 k <;> cases b2 (k + 1) <;> rfl
      have hnd1 : sb1 0 ≠ .D4 := by dsimp [sb1]; cases b1 0 <;> decide
      have hnd2 : sb2 0 ≠ .D4 := by dsimp [sb2]; cases b2 0 <;> decide
      rw [← orbit_evol, ← orbit_evol]
      exact hmain_orbit W hW P hWP 0 sb1 sb2 hv1 hv2 hnd1 hnd2 t c hc
    · intro h
      have hs := prependRow_streamRow_injective P h
      funext k
      have hk : (if b1 k then Code3.C4 else Code3.A4) = (if b2 k then Code3.C4 else Code3.A4) :=
        congrFun hs k
      cases hb1 : b1 k <;> cases hb2 : b2 k <;> rw [hb1, hb2] at hk <;> first | rfl | cases hk

-- =============================================================================
-- SECTION 4: 36-STATE / 96-TRANSITION BI-INFINITE SINGLE-COLUMN TRANSDUCER
-- =============================================================================

/-- State `(ph, r0)` of the 36-state center-column transducer (`ph < 12`, `r0 : Code3`). -/
abbrev TransState := Nat × Code3

/-- Next transducer state after sweeping leftward across block `X`. -/
def transNext (st : TransState) (X : Code3) : TransState :=
  ((st.1 + (codeWord X).length) % 12, X)

/-- Center-column bitstring of length `|X|` (`14` or `20`) emitted by transition `(ph, r0, X)`. -/
def emitBlock (ph : Nat) (r0 X : Code3) : List Bool :=
  let tbl := t30Table 12 (codeWord X ++ codeWord r0 ++ codeWord .C4 ++ codeWord .C4)
  let L := (codeWord X).length
  (List.range L).map fun k => (tbl.getD ((ph + k) % 12) []).getD (L - k) false

/-- All 96 valid transitions `((ph, r0), X)` with `ph < 12` and `validPair X r0 = true`. -/
def allTransitions96 : List (TransState × Code3) :=
  ((List.range 12).foldr (fun ph acc => (ph, Code3.A4) :: (ph, .C4) :: (ph, .D4) :: acc) []).foldr
    (fun st acc =>
      ([Code3.A4, .C4, .D4].filter (fun X => decide (st.1 < 12) && validPair X st.2)).map
        (fun X => (st, X)) ++ acc) []

/-- Leftward admissibility of a codeword stream `u : Nat → Code3` starting immediately left of `r0`. -/
def admissibleLeftward (r0 : Code3) (u : Nat → Code3) : Prop :=
  validPair (u 0) r0 = true ∧ ∀ k : Nat, validPair (u (k + 1)) (u k) = true

/-- Cumulative bit offset of block `u m` to the left of an anchor site. -/
def leftOffset (u : Nat → Code3) : Nat → Nat
  | 0 => 0
  | m + 1 => leftOffset u m + (codeWord (u m)).length

/-- Fuel-bounded reader for the infinite center-column transducer output stream. -/
def readTransducer : Nat → TransState → (Nat → Code3) → Nat → Bool
  | 0, st, u, i => (emitBlock st.1 st.2 (u 0)).getD i false
  | fuel + 1, st, u, i =>
    let blk := emitBlock st.1 st.2 (u 0)
    if i < blk.length then blk.getD i false
    else readTransducer fuel (transNext st (u 0)) (fun k => u (k + 1)) (i - blk.length)

/-- Infinite center-column bit-stream emitted by the 36-state transducer from `st` on `u`. -/
def transducerStream (st : TransState) (u : Nat → Code3) (i : Nat) : Bool :=
  readTransducer i st u i

private theorem emitBlock_length (ph : Nat) (r0 X : Code3) :
    (emitBlock ph r0 X).length = (codeWord X).length := by
  dsimp [emitBlock]
  rw [List.length_map, List.length_range]

private theorem emitBlock_getD (ph : Nat) (r0 X : Code3) {k : Nat}
    (hk : k < (codeWord X).length) :
    (emitBlock ph r0 X).getD k false =
      ((t30Table 12 (codeWord X ++ codeWord r0 ++ codeWord .C4 ++ codeWord .C4)).getD
        ((ph + k) % 12) []).getD ((codeWord X).length - k) false := by
  dsimp [emitBlock]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

private theorem readTransducer_irrel : ∀ (f1 f2 : Nat) (st : TransState) (u : Nat → Code3) (i : Nat),
    i ≤ f1 → i ≤ f2 → readTransducer f1 st u i = readTransducer f2 st u i
  | 0, 0, _, _, _, _, _ => rfl
  | 0, _ + 1, st, u, i, hi1, _ => by
    have hi0 : i = 0 := by omega
    subst hi0
    have h0 : 0 < (emitBlock st.1 st.2 (u 0)).length := by
      rw [emitBlock_length]; have := codeWord_len_ge_14 (u 0); omega
    dsimp [readTransducer]
    simp [h0]
  | _ + 1, 0, st, u, i, _, hi2 => by
    have hi0 : i = 0 := by omega
    subst hi0
    have h0 : 0 < (emitBlock st.1 st.2 (u 0)).length := by
      rw [emitBlock_length]; have := codeWord_len_ge_14 (u 0); omega
    dsimp [readTransducer]
    simp [h0]
  | f1 + 1, f2 + 1, st, u, i, hi1, hi2 => by
    dsimp [readTransducer]
    by_cases hlt : i < (emitBlock st.1 st.2 (u 0)).length
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have h14 : 14 ≤ (emitBlock st.1 st.2 (u 0)).length := by
        rw [emitBlock_length]; exact codeWord_len_ge_14 (u 0)
      exact readTransducer_irrel f1 f2 (transNext st (u 0)) (fun k => u (k + 1))
        (i - (emitBlock st.1 st.2 (u 0)).length) (by omega) (by omega)

private theorem transducerStream_unfold (st : TransState) (u : Nat → Code3) (i : Nat) :
    transducerStream st u i =
      let blk := emitBlock st.1 st.2 (u 0)
      if i < blk.length then blk.getD i false
      else transducerStream (transNext st (u 0)) (fun k => u (k + 1)) (i - blk.length) := by
  dsimp [transducerStream]
  have h14 : 14 ≤ (emitBlock st.1 st.2 (u 0)).length := by
    rw [emitBlock_length]; exact codeWord_len_ge_14 (u 0)
  rw [readTransducer_irrel i (i + 1) st u i (Nat.le_refl _) (by omega)]
  dsimp [readTransducer]
  by_cases hlt : i < (emitBlock st.1 st.2 (u 0)).length
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    exact readTransducer_irrel i (i - (emitBlock st.1 st.2 (u 0)).length)
      (transNext st (u 0)) (fun k => u (k + 1)) (i - (emitBlock st.1 st.2 (u 0)).length)
      (by omega) (Nat.le_refl _)

private theorem transducerStream_shift_first (st : TransState) (u : Nat → Code3) (j : Nat) :
    transducerStream st u ((emitBlock st.1 st.2 (u 0)).length + j) =
      transducerStream (transNext st (u 0)) (fun k => u (k + 1)) j := by
  rw [transducerStream_unfold]
  dsimp only
  have hnot : ¬ ((emitBlock st.1 st.2 (u 0)).length + j < (emitBlock st.1 st.2 (u 0)).length) := by omega
  simp [hnot]

private def checkAll4BlockTables : Bool :=
  [Code3.A4, .C4, .D4].all fun X =>
    [Code3.A4, .C4, .D4].all fun r0 =>
      if validPair X r0 then
        let ref := t30Table 12 (codeWord X ++ codeWord r0 ++ codeWord .C4 ++ codeWord .C4)
        let L := (codeWord X).length
        [Code3.A4, .C4, .D4].all fun r1 =>
          if validPair r0 r1 then
            [Code3.A4, .C4, .D4].all fun r2 =>
              if validPair r1 r2 then
                let cur := t30Table 12 (codeWord X ++ codeWord r0 ++ codeWord r1 ++ codeWord r2)
                (List.range 12).all fun r =>
                  let rowCur := cur.getD r []
                  let rowRef := ref.getD r []
                  (List.range L).all fun k =>
                    rowCur.getD (L - k) false == rowRef.getD (L - k) false
              else true
          else true
      else true

private theorem trans96_and_context_indep_bool :
    (allTransitions96.length == 96) && checkAll4BlockTables = true := by decide +kernel

private theorem single_block_context_indep (z : Int → Bool) (hz : orbit z 12 = z)
    (i_X : Int) (ph : Nat) (X r0 r1 r2 : Code3)
    (hv0 : validPair X r0 = true) (hv1 : validPair r0 r1 = true) (hv2 : validPair r1 r2 = true)
    (hwin : ∀ m < (codeWord X ++ codeWord r0 ++ codeWord r1 ++ codeWord r2).length,
      z (i_X + (m : Int)) = (codeWord X ++ codeWord r0 ++ codeWord r1 ++ codeWord r2).getD m false)
    (k : Nat) (hk : k < (codeWord X).length) :
    evol z (ph + k) (i_X + ((codeWord X).length : Int) + (ph : Int)) =
      (emitBlock ph r0 X).getD k false := by
  have hb := trans96_and_context_indep_bool
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  have hctx := hb.2
  rw [emitBlock_getD ph r0 X hk]
  have hcoord : i_X + ((codeWord X).length : Int) + (ph : Int) =
      (i_X + (((codeWord X).length - k : Nat) : Int)) + ((ph + k : Nat) : Int) := by omega
  rw [hcoord, ← orbit_evol, orbit_mod12_of_fix12 hz (ph + k)]
  let w4 := codeWord X ++ codeWord r0 ++ codeWord r1 ++ codeWord r2
  have hr_lt : (ph + k) % 12 < 12 := Nat.mod_lt _ (by decide)
  have hlen0 := codeWord_len_ge_14 r0
  have hlen1 := codeWord_len_ge_14 r1
  have hlen2 := codeWord_len_ge_14 r2
  have hw4_len : (codeWord X).length + 42 ≤ w4.length := by
    dsimp [w4]; simp only [List.length_append]; omega
  rw [← repeat_stepT30List_val ((ph + k) % 12) w4 z i_X hwin ((codeWord X).length - k) (by omega)]
  have h1 := List.all_eq_true.mp hctx X (mem_allCode3 X)
  have h2 := List.all_eq_true.mp h1 r0 (mem_allCode3 r0)
  simp only [hv0, ↓reduceIte] at h2
  have h3 := List.all_eq_true.mp h2 r1 (mem_allCode3 r1)
  simp only [hv1, ↓reduceIte] at h3
  have h4 := List.all_eq_true.mp h3 r2 (mem_allCode3 r2)
  simp only [hv2, ↓reduceIte] at h4
  have h5 := List.all_eq_true.mp h4 ((ph + k) % 12) (List.mem_range.mpr hr_lt)
  have h6 := beq_iff_eq.mp (List.all_eq_true.mp h5 k (List.mem_range.mpr hk))
  rw [t30Table_getD 12 ((ph + k) % 12) w4 hr_lt] at h6
  exact h6

private theorem leftOffset_shift (u : Nat → Code3) (k : Nat) :
    leftOffset u (k + 1) = (codeWord (u 0)).length + leftOffset (fun m => u (m + 1)) k := by
  induction k with
  | zero => simp [leftOffset]
  | succ k ih =>
    change leftOffset u (k + 1) + (codeWord (u (k + 1))).length =
      (codeWord (u 0)).length + (leftOffset (fun m => u (m + 1)) k + (codeWord (u (k + 1))).length)
    rw [ih, Nat.add_assoc]

/-- Exact 36-state, 96-transition bi-infinite single-center-column transducer law:
`allTransitions96.length = 96`, every emitted block has length `(codeWord X).length`, every valid
4-block right window `(X, r0, r1, r2)` on any bi-infinite configuration with `orbit z 12 = z` emits
`emitBlock ph r0 X` on ticks `ph .. ph + |X| - 1` at fixed column `i_X + |X| + ph` independently of
the exterior configuration, and along any admissible leftward `Y_12` stream `u` backed by valid
right blocks `(r0, r1, r2)` the entire vertical column `evol z (ph + t) (i0 + ph)` equals
`transducerStream (ph, r0) u t` for every `t : Nat`. -/
theorem y12_center_column_transducer_context_independent :
    (allTransitions96.length = 96 ∧
      ∀ (ph : Nat) (r0 X : Code3), (emitBlock ph r0 X).length = (codeWord X).length) ∧
    (∀ (z : Int → Bool), orbit z 12 = z →
      ∀ (i_X : Int) (ph : Nat), ph < 12 →
      ∀ (X r0 r1 r2 : Code3),
        validPair X r0 = true → validPair r0 r1 = true → validPair r1 r2 = true →
        (∀ m < (codeWord X ++ codeWord r0 ++ codeWord r1 ++ codeWord r2).length,
          z (i_X + (m : Int)) = (codeWord X ++ codeWord r0 ++ codeWord r1 ++ codeWord r2).getD m false) →
        ∀ k < (codeWord X).length,
          evol z (ph + k) (i_X + ((codeWord X).length : Int) + (ph : Int)) =
            (emitBlock ph r0 X).getD k false) ∧
    (∀ (z : Int → Bool), orbit z 12 = z →
      ∀ (i0 : Int) (ph : Nat), ph < 12 →
      ∀ (r0 r1 r2 : Code3) (u : Nat → Code3),
        admissibleLeftward r0 u → validPair r0 r1 = true → validPair r1 r2 = true →
        (∀ m < (codeWord r0 ++ codeWord r1 ++ codeWord r2).length,
          z (i0 + (m : Int)) = (codeWord r0 ++ codeWord r1 ++ codeWord r2).getD m false) →
        (∀ k : Nat, ∀ m < (codeWord (u k)).length,
          z (i0 - (leftOffset u (k + 1) : Int) + (m : Int)) = (codeWord (u k)).getD m false) →
        ∀ t : Nat, evol z (ph + t) (i0 + (ph : Int)) = transducerStream (ph, r0) u t) := by
  have hb := trans96_and_context_indep_bool
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  refine ⟨⟨hb.1, emitBlock_length⟩,
    fun z hz i_X ph _ X r0 r1 r2 hv0 hv1 hv2 hwin k hk =>
      single_block_context_indep z hz i_X ph X r0 r1 r2 hv0 hv1 hv2 hwin k hk, ?_⟩
  intro z hz i0 ph hph r0 r1 r2 u hadm hr01 hr12 hright hleft t
  induction t using Nat.strongRecOn generalizing i0 ph r0 r1 r2 u with
  | ind t ih =>
    let L0 := (codeWord (u 0)).length
    have hL0_ge : 14 ≤ L0 := codeWord_len_ge_14 (u 0)
    have hwin4 : ∀ m < (codeWord (u 0) ++ codeWord r0 ++ codeWord r1 ++ codeWord r2).length,
        z (i0 - (L0 : Int) + (m : Int)) =
          (codeWord (u 0) ++ codeWord r0 ++ codeWord r1 ++ codeWord r2).getD m false := by
      intro m hm
      rw [List.append_assoc (codeWord (u 0)), List.append_assoc (codeWord (u 0))] at hm ⊢
      by_cases hm0 : m < L0
      · have hl : (codeWord (u 0) ++ (codeWord r0 ++ codeWord r1 ++ codeWord r2)).getD m false =
            (codeWord (u 0)).getD m false := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hm0]
        rw [hl]
        have hlo1 : leftOffset u 1 = L0 := by simp [leftOffset, L0]
        simpa [hlo1] using hleft 0 m hm0
      · have hr : (codeWord (u 0) ++ (codeWord r0 ++ codeWord r1 ++ codeWord r2)).getD m false =
            (codeWord r0 ++ codeWord r1 ++ codeWord r2).getD (m - L0) false := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt hm0), L0]
        rw [hr]
        have hm_r : m - L0 < (codeWord r0 ++ codeWord r1 ++ codeWord r2).length := by
          simp only [List.length_append] at hm ⊢; omega
        have hidx : i0 - (L0 : Int) + (m : Int) = i0 + ((m - L0 : Nat) : Int) := by omega
        rw [hidx]
        exact hright (m - L0) hm_r
    rw [transducerStream_unfold]
    dsimp only
    rw [emitBlock_length]
    by_cases ht : t < L0
    · rw [ite_eq_left ht]
      have h1 := single_block_context_indep z hz (i0 - (L0 : Int)) ph (u 0) r0 r1 r2
        hadm.1 hr01 hr12 hwin4 t ht
      have hcol : i0 - (L0 : Int) + (L0 : Int) + (ph : Int) = i0 + (ph : Int) := by omega
      rwa [hcol] at h1
    · rw [ite_eq_right ht]
      let ph' := (ph + L0) % 12
      let q := (ph + L0) / 12
      let i0' := i0 - (L0 : Int)
      let u' : Nat → Code3 := fun k => u (k + 1)
      have hph'_lt : ph' < 12 := Nat.mod_lt _ (by decide)
      have hshift_t : ph + t = (ph' + (t - L0)) + 12 * q := by omega
      have hshift_p : i0 + (ph : Int) = (i0' + (ph' : Int)) + ((12 * q : Nat) : Int) := by omega
      rw [hshift_t, hshift_p, evol_shift_mul12_of_fix12 hz q (ph' + (t - L0)) (i0' + (ph' : Int))]
      have hright' : ∀ m < (codeWord (u 0) ++ codeWord r0 ++ codeWord r1).length,
          z (i0' + (m : Int)) = (codeWord (u 0) ++ codeWord r0 ++ codeWord r1).getD m false := by
        intro m hm
        have hm4 : m < (codeWord (u 0) ++ codeWord r0 ++ codeWord r1 ++ codeWord r2).length := by
          simp only [List.length_append] at hm ⊢; omega
        rw [hwin4 m hm4]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hm]
      have hleft' : ∀ k : Nat, ∀ m < (codeWord (u' k)).length,
          z (i0' - (leftOffset u' (k + 1) : Int) + (m : Int)) = (codeWord (u' k)).getD m false := by
        intro k m hm
        have hoff : i0' - (leftOffset u' (k + 1) : Int) + (m : Int) =
            i0 - (leftOffset u (k + 2) : Int) + (m : Int) := by
          have hs : leftOffset u (k + 2) = L0 + leftOffset u' (k + 1) := leftOffset_shift u (k + 1)
          dsimp [i0']
          omega
        rw [hoff]
        exact hleft (k + 1) m hm
      exact ih (t - L0) (by omega) i0' ph' hph'_lt (u 0) r0 r1 u'
        ⟨hadm.2 0, fun k => hadm.2 (k + 1)⟩ hadm.1 hr01 hright' hleft'

-- =============================================================================
-- SECTION 5: 2-BLOCK UNIQUE DECODABILITY AND INFINITE-STREAM INJECTIVITY
-- =============================================================================

/-- Whether two bit lists agree on their common prefix of length `min u.length v.length`. -/
def isPrefixOverlap : List Bool → List Bool → Bool
  | [], _ => true
  | _, [] => true
  | a :: as, b :: bs => (a == b) && isPrefixOverlap as bs

private theorem isPrefixOverlap_false_diff : ∀ {u v : List Bool},
    isPrefixOverlap u v = false →
    ∃ j, j < u.length ∧ j < v.length ∧ u.getD j false ≠ v.getD j false
  | [], _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: as, b :: bs, h => by
    dsimp [isPrefixOverlap] at h
    by_cases hab : (a == b) = true
    · rw [hab] at h
      rcases isPrefixOverlap_false_diff h with ⟨j, hj1, hj2, hneq⟩
      exact ⟨j + 1, by simp; omega, by simp; omega, hneq⟩
    · refine ⟨0, by simp, by simp, ?_⟩
      intro heq
      change a = b at heq
      subst heq
      exact hab (beq_self_eq_true a)

private def twoBlockUniquelyDecodableAll36 : Bool :=
  (List.range 12).all fun ph =>
    [Code3.A4, .C4, .D4].all fun r0 =>
      [Code3.A4, .C4, .D4].all fun X1 =>
        [Code3.A4, .C4, .D4].all fun Y1 =>
          if validPair X1 r0 && validPair Y1 r0 && !(X1 == Y1) then
            let bX1 := emitBlock ph r0 X1
            let phX2 := (ph + (codeWord X1).length) % 12
            let bY1 := emitBlock ph r0 Y1
            let phY2 := (ph + (codeWord Y1).length) % 12
            [Code3.A4, .C4, .D4].all fun X2 =>
              [Code3.A4, .C4, .D4].all fun Y2 =>
                if validPair X2 X1 && validPair Y2 Y1 then
                  !isPrefixOverlap (bX1 ++ emitBlock phX2 X1 X2) (bY1 ++ emitBlock phY2 Y1 Y2)
                else true
          else true

private theorem twoBlock_decodable_bool : twoBlockUniquelyDecodableAll36 = true := by decide +kernel

private theorem oneBlock_overlap_witness :
    isPrefixOverlap (emitBlock 0 .A4 .A4) (emitBlock 0 .A4 .C4) = true ∨
    ∃ ph < 12, ∃ r0 X1 X2 : Code3,
      validPair X1 r0 = true ∧ validPair X2 r0 = true ∧ X1 ≠ X2 ∧
      isPrefixOverlap (emitBlock ph r0 X1) (emitBlock ph r0 X2) = true := by
  right
  have hcheck : (List.range 12).any (fun ph =>
    [Code3.A4, .C4, .D4].any fun r0 =>
      [Code3.A4, .C4, .D4].any fun X1 =>
        [Code3.A4, .C4, .D4].any fun X2 =>
          validPair X1 r0 && validPair X2 r0 && !(X1 == X2) &&
            isPrefixOverlap (emitBlock ph r0 X1) (emitBlock ph r0 X2)) = true := by decide +kernel
  rcases List.any_eq_true.mp hcheck with ⟨ph, hph_mem, h1⟩
  rcases List.any_eq_true.mp h1 with ⟨r0, _, h2⟩
  rcases List.any_eq_true.mp h2 with ⟨X1, _, h3⟩
  rcases List.any_eq_true.mp h3 with ⟨X2, _, h4⟩
  simp only [Bool.and_eq_true] at h4
  refine ⟨ph, List.mem_range.mp hph_mem, r0, X1, X2, h4.1.1.1, h4.1.1.2, ?_, h4.2⟩
  intro heq
  subst heq
  simp at h4

private theorem transducerStream_prefix2 (st : TransState) (u : Nat → Code3) (j : Nat)
    (hj : j < (emitBlock st.1 st.2 (u 0) ++
      emitBlock ((st.1 + (codeWord (u 0)).length) % 12) (u 0) (u 1)).length) :
    transducerStream st u j =
      (emitBlock st.1 st.2 (u 0) ++
        emitBlock ((st.1 + (codeWord (u 0)).length) % 12) (u 0) (u 1)).getD j false := by
  rw [transducerStream_unfold]
  dsimp only
  by_cases hj0 : j < (emitBlock st.1 st.2 (u 0)).length
  · simp only [hj0, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left hj0]
  · simp only [hj0, ↓reduceIte]
    have hr : (emitBlock st.1 st.2 (u 0) ++
        emitBlock ((st.1 + (codeWord (u 0)).length) % 12) (u 0) (u 1)).getD j false =
        (emitBlock ((st.1 + (codeWord (u 0)).length) % 12) (u 0) (u 1)).getD
          (j - (emitBlock st.1 st.2 (u 0)).length) false := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt hj0)]
    rw [hr, transducerStream_unfold]
    dsimp only [transNext]
    have hj1 : j - (emitBlock st.1 st.2 (u 0)).length <
        (emitBlock ((st.1 + (codeWord (u 0)).length) % 12) (u 0) (u 1)).length := by
      simp only [List.length_append] at hj; omega
    simp [hj1]

/-- One-block overlap, first-symbol decoding by two output blocks across all 36 states, and
infinite-stream injectivity of the single-center-column transducer: some valid state admits two
distinct transitions with prefix-overlapping one-block emissions. Two-block outputs from the same
valid state are prefix-disjoint if the first input symbols differ. Thus `transducerStream st` is
injective on admissible leftward `Y_12` streams from each of the 36 states. -/
theorem y12_center_column_transducer_injective :
    (∃ ph < 12, ∃ r0 X1 X2 : Code3,
      validPair X1 r0 = true ∧ validPair X2 r0 = true ∧ X1 ≠ X2 ∧
      isPrefixOverlap (emitBlock ph r0 X1) (emitBlock ph r0 X2) = true) ∧
    (∀ ph < 12, ∀ r0 X1 Y1 X2 Y2 : Code3,
      validPair X1 r0 = true → validPair Y1 r0 = true → X1 ≠ Y1 →
      validPair X2 X1 = true → validPair Y2 Y1 = true →
      isPrefixOverlap
        (emitBlock ph r0 X1 ++ emitBlock ((ph + (codeWord X1).length) % 12) X1 X2)
        (emitBlock ph r0 Y1 ++ emitBlock ((ph + (codeWord Y1).length) % 12) Y1 Y2) = false) ∧
    (∀ (st : TransState), st.1 < 12 →
      ∀ (u1 u2 : Nat → Code3),
        admissibleLeftward st.2 u1 →
        admissibleLeftward st.2 u2 →
        transducerStream st u1 = transducerStream st u2 →
        u1 = u2) := by
  have h1wit : ∃ ph < 12, ∃ r0 X1 X2 : Code3,
      validPair X1 r0 = true ∧ validPair X2 r0 = true ∧ X1 ≠ X2 ∧
      isPrefixOverlap (emitBlock ph r0 X1) (emitBlock ph r0 X2) = true := by
    rcases oneBlock_overlap_witness with h0 | hw
    · exact ⟨0, by decide, .A4, .A4, .C4, rfl, rfl, by decide, h0⟩
    · exact hw
  have h2dec : ∀ ph < 12, ∀ r0 X1 Y1 X2 Y2 : Code3,
      validPair X1 r0 = true → validPair Y1 r0 = true → X1 ≠ Y1 →
      validPair X2 X1 = true → validPair Y2 Y1 = true →
      isPrefixOverlap
        (emitBlock ph r0 X1 ++ emitBlock ((ph + (codeWord X1).length) % 12) X1 X2)
        (emitBlock ph r0 Y1 ++ emitBlock ((ph + (codeWord Y1).length) % 12) Y1 Y2) = false := by
    intro ph hph r0 X1 Y1 X2 Y2 hv1 hv2 hne hv12 hv22
    have ha1 := List.all_eq_true.mp twoBlock_decodable_bool ph (List.mem_range.mpr hph)
    have ha2 := List.all_eq_true.mp ha1 r0 (mem_allCode3 r0)
    have ha3 := List.all_eq_true.mp ha2 X1 (mem_allCode3 X1)
    have ha4 := List.all_eq_true.mp ha3 Y1 (mem_allCode3 Y1)
    have hne_b : (!(X1 == Y1)) = true := by
      cases hc : (X1 == Y1)
      · rfl
      · exact absurd (beq_iff_eq.mp hc) hne
    simp only [hv1, hv2, hne_b, Bool.and_self, ↓reduceIte] at ha4
    have ha5 := List.all_eq_true.mp ha4 X2 (mem_allCode3 X2)
    have ha6 := List.all_eq_true.mp ha5 Y2 (mem_allCode3 Y2)
    simp only [hv12, hv22, Bool.and_self, ↓reduceIte, Bool.not_eq_true'] at ha6
    exact ha6
  have hhead_eq : ∀ (st : TransState), st.1 < 12 →
      ∀ (u1 u2 : Nat → Code3),
        admissibleLeftward st.2 u1 →
        admissibleLeftward st.2 u2 →
        transducerStream st u1 = transducerStream st u2 →
        u1 0 = u2 0 := by
    intro st hst u1 u2 ⟨hv10, hv1s⟩ ⟨hv20, hv2s⟩ heq
    by_cases h0 : u1 0 = u2 0
    · exact h0
    · exfalso
      have hdisj := h2dec st.1 hst st.2 (u1 0) (u2 0) (u1 1) (u2 1) hv10 hv20 h0 (hv1s 0) (hv2s 0)
      rcases isPrefixOverlap_false_diff hdisj with ⟨j, hj1, hj2, hdiff⟩
      have heq_j : transducerStream st u1 j = transducerStream st u2 j := congrFun heq j
      rw [transducerStream_prefix2 st u1 j hj1, transducerStream_prefix2 st u2 j hj2] at heq_j
      exact hdiff heq_j
  refine ⟨h1wit, h2dec, ?_⟩
  intro st hst u1 u2 hadm1 hadm2 heq
  funext k
  induction k generalizing st u1 u2 with
  | zero => exact hhead_eq st hst u1 u2 hadm1 hadm2 heq
  | succ k ih =>
    have h0 : u1 0 = u2 0 := hhead_eq st hst u1 u2 hadm1 hadm2 heq
    let st' := transNext st (u1 0)
    have hst' : st'.1 < 12 := Nat.mod_lt _ (by decide)
    have hadm1' : admissibleLeftward st'.2 (fun m => u1 (m + 1)) :=
      ⟨hadm1.2 0, fun m => hadm1.2 (m + 1)⟩
    have hadm2' : admissibleLeftward st'.2 (fun m => u2 (m + 1)) := by
      dsimp [st', transNext]
      rw [h0]
      exact ⟨hadm2.2 0, fun m => hadm2.2 (m + 1)⟩
    apply ih st' hst' (fun m => u1 (m + 1)) (fun m => u2 (m + 1)) hadm1' hadm2'
    funext j
    have hsh1 := transducerStream_shift_first st u1 j
    have hsh2 := transducerStream_shift_first st u2 j
    rw [← h0] at hsh2
    rw [← hsh1, ← hsh2]
    exact congrFun heq ((emitBlock st.1 st.2 (u1 0)).length + j)

-- =============================================================================
-- SECTION 6: EXACT RATIONAL CENTER-COLUMN BLACK-DENSITY SPECTRUM
-- =============================================================================

/-- Whether a finite codeword walk from `st` follows valid transducer transitions throughout. -/
def validWalk : TransState → List Code3 → Bool
  | st, [] => decide (st.1 < 12)
  | st, X :: rest => decide (st.1 < 12) && validPair X st.2 && validWalk (transNext st X) rest

/-- Run a finite codeword walk from `st`, returning `(finalState, blackCount, tickCount)`. -/
def runWalk : TransState → List Code3 → TransState × Nat × Nat
  | st, [] => (st, 0, 0)
  | st, X :: rest =>
    let blk := emitBlock st.1 st.2 X
    let r := runWalk (transNext st X) rest
    (r.1, blk.count true + r.2.1, blk.length + r.2.2)

private def codeIdx : Code3 → Nat
  | .A4 => 0
  | .C4 => 1
  | .D4 => 2

private def potEvenMin (st : TransState) : Nat :=
  [24, 24, 38, 14, 58, 38, 28, 6, 52, 44, 20, 42, 58, 58, 56, 58, 58, 0].getD
    ((st.1 / 2) * 3 + codeIdx st.2) 0

private def potEvenMax (st : TransState) : Nat :=
  [10, 10, 2, 10, 5, 9, 10, 10, 7, 10, 10, 10, 10, 7, 7, 10, 0, 10].getD
    ((st.1 / 2) * 3 + codeIdx st.2) 0

private def potOddMin (st : TransState) : Nat :=
  [50, 4, 44, 50, 50, 34, 50, 36, 32, 50, 50, 14, 0, 8, 50, 46, 50, 14].getD
    (((st.1 - 1) / 2) * 3 + codeIdx st.2) 0

private def potOddMax (st : TransState) : Nat :=
  [15, 34, 13, 0, 2, 9, 7, 9, 27, 14, 16, 25, 34, 34, 10, 19, 19, 17].getD
    (((st.1 - 1) / 2) * 3 + codeIdx st.2) 0

private def checkBellmanFordAll96 : Bool :=
  (List.range 12).all fun ph =>
    [Code3.A4, .C4, .D4].all fun r0 =>
      let u : TransState := (ph, r0)
      (if ph % 2 == 0 then
        decide (potEvenMin u ≤ 58 ∧ potEvenMax u ≤ 10) &&
        ([Code3.A4, .C4, .D4].all fun X =>
          if validPair X r0 then
            let blk := emitBlock ph r0 X
            let v := transNext u X
            let ones := blk.count true
            let L := blk.length
            decide (v.1 < 12 ∧ v.1 % 2 = 0 ∧
              potEvenMin v + 11 * L ≤ potEvenMin u + 24 * ones ∧
              potEvenMax v + 5 * ones ≤ potEvenMax u + 3 * L)
          else true)
      else
        decide (potOddMin u ≤ 50 ∧ potOddMax u ≤ 34) &&
        ([Code3.A4, .C4, .D4].all fun X =>
          if validPair X r0 then
            let blk := emitBlock ph r0 X
            let v := transNext u X
            let ones := blk.count true
            let L := blk.length
            decide (v.1 < 12 ∧ v.1 % 2 = 1 ∧
              potOddMin v + 7 * L ≤ potOddMin u + 16 * ones ∧
              potOddMax v + 11 * ones ≤ potOddMax u + 6 * L)
          else true))

private theorem bellman_ford_all96_bool : checkBellmanFordAll96 = true := by decide +kernel

private theorem even_step_pot {st : TransState} {X : Code3}
    (hst : st.1 < 12) (heven : st.1 % 2 = 0) (hvp : validPair X st.2 = true) :
    let blk := emitBlock st.1 st.2 X
    let v := transNext st X
    potEvenMin st ≤ 58 ∧ potEvenMax st ≤ 10 ∧
    v.1 < 12 ∧ v.1 % 2 = 0 ∧
    potEvenMin v + 11 * blk.length ≤ potEvenMin st + 24 * blk.count true ∧
    potEvenMax v + 5 * blk.count true ≤ potEvenMax st + 3 * blk.length := by
  rcases st with ⟨ph, r0⟩
  dsimp at hst heven hvp ⊢
  have h1 := List.all_eq_true.mp bellman_ford_all96_bool ph (List.mem_range.mpr hst)
  have h2 := List.all_eq_true.mp h1 r0 (mem_allCode3 r0)
  have hev_b : (ph % 2 == 0) = true := beq_iff_eq.mpr heven
  simp only [hev_b, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h2
  rcases h2 with ⟨⟨hpmin, hpmax⟩, hallX⟩
  have h3 := List.all_eq_true.mp hallX X (mem_allCode3 X)
  simp only [hvp, ↓reduceIte, decide_eq_true_eq] at h3
  exact ⟨hpmin, hpmax, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩

private theorem odd_step_pot {st : TransState} {X : Code3}
    (hst : st.1 < 12) (hodd : st.1 % 2 = 1) (hvp : validPair X st.2 = true) :
    let blk := emitBlock st.1 st.2 X
    let v := transNext st X
    potOddMin st ≤ 50 ∧ potOddMax st ≤ 34 ∧
    v.1 < 12 ∧ v.1 % 2 = 1 ∧
    potOddMin v + 7 * blk.length ≤ potOddMin st + 16 * blk.count true ∧
    potOddMax v + 11 * blk.count true ≤ potOddMax st + 6 * blk.length := by
  rcases st with ⟨ph, r0⟩
  dsimp at hst hodd hvp ⊢
  have h1 := List.all_eq_true.mp bellman_ford_all96_bool ph (List.mem_range.mpr hst)
  have h2 := List.all_eq_true.mp h1 r0 (mem_allCode3 r0)
  have hev_b : (ph % 2 == 0) = false :=
    Bool.eq_false_iff.mpr (fun h => by have := beq_iff_eq.mp h; omega)
  simp only [hev_b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h2
  rcases h2 with ⟨⟨hpmin, hpmax⟩, hallX⟩
  have h3 := List.all_eq_true.mp hallX X (mem_allCode3 X)
  simp only [hvp, ↓reduceIte, decide_eq_true_eq] at h3
  exact ⟨hpmin, hpmax, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩

private theorem even_walk_pot_telescope : ∀ (ws : List Code3) (st : TransState),
    st.1 < 12 → st.1 % 2 = 0 → validWalk st ws = true →
    let res := runWalk st ws
    potEvenMin st ≤ 58 ∧ potEvenMax st ≤ 10 ∧
    potEvenMin res.1 + 11 * res.2.2 ≤ potEvenMin st + 24 * res.2.1 ∧
    potEvenMax res.1 + 5 * res.2.1 ≤ potEvenMax st + 3 * res.2.2
  | [], st, hst, hev, _ => by
    rcases even_step_pot hst hev (X := .C4) (by cases st.2 <;> rfl) with ⟨hmin, hmax, _⟩
    dsimp [runWalk]
    exact ⟨hmin, hmax, by omega, by omega⟩
  | X :: rest, st, hst, hev, hvw => by
    dsimp [validWalk] at hvw
    simp only [Bool.and_eq_true] at hvw
    rcases hvw with ⟨⟨_, hvp⟩, hvrest⟩
    rcases even_step_pot hst hev hvp with ⟨hmin, hmax, hst', hev', hstepMin, hstepMax⟩
    rcases even_walk_pot_telescope rest (transNext st X) hst' hev' hvrest with
      ⟨_, _, hrestMin, hrestMax⟩
    dsimp [runWalk]
    exact ⟨hmin, hmax, by omega, by omega⟩

private theorem odd_walk_pot_telescope : ∀ (ws : List Code3) (st : TransState),
    st.1 < 12 → st.1 % 2 = 1 → validWalk st ws = true →
    let res := runWalk st ws
    potOddMin st ≤ 50 ∧ potOddMax st ≤ 34 ∧
    potOddMin res.1 + 7 * res.2.2 ≤ potOddMin st + 16 * res.2.1 ∧
    potOddMax res.1 + 11 * res.2.1 ≤ potOddMax st + 6 * res.2.2
  | [], st, hst, hod, _ => by
    rcases odd_step_pot hst hod (X := .C4) (by cases st.2 <;> rfl) with ⟨hmin, hmax, _⟩
    dsimp [runWalk]
    exact ⟨hmin, hmax, by omega, by omega⟩
  | X :: rest, st, hst, hod, hvw => by
    dsimp [validWalk] at hvw
    simp only [Bool.and_eq_true] at hvw
    rcases hvw with ⟨⟨_, hvp⟩, hvrest⟩
    rcases odd_step_pot hst hod hvp with ⟨hmin, hmax, hst', hod', hstepMin, hstepMax⟩
    rcases odd_walk_pot_telescope rest (transNext st X) hst' hod' hvrest with
      ⟨_, _, hrestMin, hrestMax⟩
    dsimp [runWalk]
    exact ⟨hmin, hmax, by omega, by omega⟩

/-- Sharp closed-walk center-column black-density bounds for the 36-state `Y_12` transducer:
on every valid walk from an even-phase state (`st.1 % 2 = 0`), `(st', O, T) = runWalk st ws`
satisfies `11 * T ≤ 24 * O + 58` and `5 * O ≤ 3 * T + 10` (and `11 * T ≤ 24 * O` and
`5 * O ≤ 3 * T` on every closed cycle, attained by `[D4, C4, A4]` from `(2, A4)` with `(22, 48)`
and `[C4, C4, C4]` from `(2, C4)` with `(36, 60)`). On every valid walk from an odd-phase state
(`st.1 % 2 = 1`), `7 * T ≤ 16 * O + 50` and `11 * O ≤ 6 * T + 34` (and `7 * T ≤ 16 * O` and
`11 * O ≤ 6 * T` on every closed cycle, attained by `[D4, C4, A4]` from `(3, A4)` with `(21, 48)`
and `[A4, A4, D4, D4, D4, C4, A4, A4, A4]` from `(3, A4)` with `(72, 132)`). -/
theorem y12_center_column_density_spectrum :
    (∀ (st : TransState) (ws : List Code3),
      st.1 < 12 → st.1 % 2 = 0 → validWalk st ws = true →
      let res := runWalk st ws
      (11 * res.2.2 ≤ 24 * res.2.1 + 58 ∧ 5 * res.2.1 ≤ 3 * res.2.2 + 10) ∧
      (res.1 = st → 11 * res.2.2 ≤ 24 * res.2.1 ∧ 5 * res.2.1 ≤ 3 * res.2.2)) ∧
    ((validWalk (2, .A4) [.D4, .C4, .A4] = true ∧
      runWalk (2, .A4) [.D4, .C4, .A4] = ((2, .A4), 22, 48)) ∧
     (validWalk (2, .C4) [.C4, .C4, .C4] = true ∧
      runWalk (2, .C4) [.C4, .C4, .C4] = ((2, .C4), 36, 60))) ∧
    (∀ (st : TransState) (ws : List Code3),
      st.1 < 12 → st.1 % 2 = 1 → validWalk st ws = true →
      let res := runWalk st ws
      (7 * res.2.2 ≤ 16 * res.2.1 + 50 ∧ 11 * res.2.1 ≤ 6 * res.2.2 + 34) ∧
      (res.1 = st → 7 * res.2.2 ≤ 16 * res.2.1 ∧ 11 * res.2.1 ≤ 6 * res.2.2)) ∧
    ((validWalk (3, .A4) [.D4, .C4, .A4] = true ∧
      runWalk (3, .A4) [.D4, .C4, .A4] = ((3, .A4), 21, 48)) ∧
     (validWalk (3, .A4) [.A4, .A4, .D4, .D4, .D4, .C4, .A4, .A4, .A4] = true ∧
      runWalk (3, .A4) [.A4, .A4, .D4, .D4, .D4, .C4, .A4, .A4, .A4] = ((3, .A4), 72, 132))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro st ws hst hev hvw
    rcases even_walk_pot_telescope ws st hst hev hvw with ⟨hmin58, hmax10, hlo, hhi⟩
    dsimp only
    refine ⟨⟨by omega, by omega⟩, fun hcyc => ?_⟩
    rw [hcyc] at hlo hhi
    exact ⟨by omega, by omega⟩
  · exact ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩⟩
  · intro st ws hst hod hvw
    rcases odd_walk_pot_telescope ws st hst hod hvw with ⟨hmin50, hmax34, hlo, hhi⟩
    dsimp only
    refine ⟨⟨by omega, by omega⟩, fun hcyc => ?_⟩
    rw [hcyc] at hlo hhi
    exact ⟨by omega, by omega⟩
  · exact ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩⟩

end Ruliology.CellularAutomata.Rule30Y12CenterColumnTransducer
