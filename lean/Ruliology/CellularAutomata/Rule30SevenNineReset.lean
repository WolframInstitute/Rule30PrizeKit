module

public import Ruliology.CellularAutomata.Rule30MixedGapClocks
public import Ruliology.CellularAutomata.Rule30Certificates.SevenNineReset

/-!
# Seven- and nine-white gaps: a ten-gap reset excludes infinitely many centre clocks

Write `pulse q` for one black tick followed by `q` white ticks, and `blocks qs` for the pulses of a list of gaps
(`Rule30MixedGapClocks`). `EventuallyWord w` says that the centre column of Rule 30 from a single black cell equals
`w` repeated from some time on. A gap is safe when it is seven or at least nine (`Rule30MixedGapClocks.Strip.Safe`).

* `reset_motif`: the ten gaps `9, 9, 7, 9, 9, 7, 9, 9, 7, 9` carry Galindo's width-12 invariant set `F` into his
  set `E`, for both colours of the exterior cell at every one of the 94 ticks. The masks are in
  `Rule30Certificates.SevenNineReset`.
* `excludes_motif`: for any two finite lists of safe gaps, the centre cannot eventually repeat the first list, then
  the motif, then the second. Since a later onset turns any rotation into this one, no phase of such a cyclic
  word occurs either.
* `excludes_of_reset`, `excludes_of_iterate`: the criterion behind it. Any nonempty list of safe gaps that carries
  `F` into `E`, between any two safe lists, is excluded; so is any cyclic list of safe gaps whose repetition does.
  The motif is the unique shortest reset using only gaps of seven and nine, by finite enumeration.
  `excludes_cyclic` covers a motif appearing inside two copies of the written period.
* `seven_nine_family`: in particular the motif followed by `m` seven-white gaps is excluded for every `m`. These
  words use only gaps of seven and nine; for `m ≥ 2` the run of `m` sevens occurs once in each cycle, so their least
  periods `94 + 8 m` are all different.
* `nine_nine_seven`: the 28-tick clock `1 0^9 1 0^9 1 0^7`, whose fourfold repetition contains the motif
  (`eventuallyWord_twice`).

`Rule30MixedGapClocks` excludes safe lists that contain a gap of at least 22. This module reaches lists with no long
gap by the same passage from `F` into `E` and the same ranking on `E` (`ranked_gaps`, `no_word_ranked`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SevenNineReset

open Ruliology.CellularAutomata Rule30StripCertificates Rule30RunEnvelopes
open Rule30RankedWords Rule30MixedGapClocks Rule30MixedGapClocks.Strip
open Rule30MixedGapClocks.Rank Rule30FastImage Rule30SevenNineReset.Data

def motif : List Nat := [9, 9, 7, 9, 9, 7, 9, 9, 7, 9]


private def check : List Bool → Nat → List Nat → Bool
  | [], a, [] => a &&& E == a
  | c :: w, a, b :: rest => covers 12 c a b && check w b rest
  | _, _, _ => false

private theorem sound (w : List Bool) (a : Nat) (ms : List Nat)
    (h : check w a ms = true) : Sub (applyWord 12 w a) E := by
  induction w generalizing a ms with
  | nil =>
    cases ms with
    | cons => simp [check] at h
    | nil =>
      have eq : a &&& E = a := beq_iff_eq.mp h
      intro i hi
      change a.testBit i = true at hi
      have v := congrArg (fun n : Nat => n.testBit i) eq
      simpa only [Nat.testBit_and, hi, Bool.true_and] using v
  | cons c w ih =>
    cases ms with
    | nil => simp [check] at h
    | cons b rest =>
      obtain ⟨hstep, htail⟩ := Bool.and_eq_true_iff.mp h
      exact cover_cons (covers_sound hstep) (ih b rest htail)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem reset_motif : Sub (applyWord 12 (blocks motif) F) E :=
  sound _ _ Data.masks (by decide +kernel)

/-- Any written period containing the motif, with arbitrary other gaps of
seven or at least nine whites, is excluded at every singleton onset. -/
theorem excludes_motif (left right : List Nat)
    (hl : ∀ q ∈ left, Safe q) (hr : ∀ q ∈ right, Safe q) :
    ¬ EventuallyWord (blocks (left ++ motif ++ right)) := by
  let qs := left ++ motif ++ right
  have safe : ∀ q ∈ qs, Safe q := by
    intro q h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact hl _ h
      · have fixed : motif.all (fun x => x == 7 || decide (9 ≤ x)) = true := by decide
        simpa [Safe] using List.all_eq_true.mp fixed q h
    · exact hr _ h
  have hn : qs ≠ [] := by simp [qs, motif]
  have hp : 0 < (blocks qs).length := by
    cases he : qs with
    | nil => exact (hn he).elim
    | cons q rest => simp [blocks, pulse]
  have cap : Sub (applyWord 12 (blocks qs) F) E := by
    simp only [qs, blocks, List.flatMap_append, apply_append]
    exact sub_trans (word_mono 12
      (sub_trans (word_mono 12 (preserves F stableF left hl) _) reset_motif) _)
      (preserves E stableE right hr)
  obtain ⟨g, ranked⟩ := ranked_gaps qs safe
  apply no_word_ranked 12 E 2 (fun _ => 0) (blocks qs) g hp _ ranked
  exact sub_trans (word_mono 12 (first_period qs hn safe) _) cap

/-- A family that uses only seven- and nine-white gaps: the motif followed by `m` seven-white gaps. -/
theorem seven_nine_family (m : Nat) : ¬ EventuallyWord (blocks (motif ++ List.replicate m 7)) := by
  have h := excludes_motif [] (List.replicate m 7) (by simp)
    (fun q hq => Or.inl (List.eq_of_mem_replicate hq))
  simpa using h

/-- An eventual word is also an eventual word when written twice. -/
theorem eventuallyWord_twice {w : List Bool} (h : EventuallyWord w) : EventuallyWord (w ++ w) := by
  obtain ⟨T, hT⟩ := h
  refine ⟨T, fun t ht => ?_⟩
  rw [hT t ht]
  rcases Nat.eq_zero_or_pos w.length with hz | hp
  · simp [List.length_eq_zero_iff.mp hz]
  · have hl : (w ++ w).length = 2 * w.length := by simp; omega
    rw [hl]
    have hm : (t - T) % (2 * w.length) % w.length = (t - T) % w.length :=
      Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _)
    have hlt : (t - T) % (2 * w.length) < 2 * w.length := Nat.mod_lt _ (by omega)
    by_cases hi : (t - T) % (2 * w.length) < w.length
    · rw [← hm, Nat.mod_eq_of_lt hi]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
    · have hge : w.length ≤ (t - T) % (2 * w.length) := by omega
      rw [← hm, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge]

/-- The 28-tick clock `1 0^9 1 0^9 1 0^7`: four periods contain the motif. -/
theorem nine_nine_seven : ¬ EventuallyWord (blocks [9, 9, 7]) := by
  intro h
  have h4 := eventuallyWord_twice (eventuallyWord_twice h)
  have e : blocks [9, 9, 7] ++ blocks [9, 9, 7] ++ (blocks [9, 9, 7] ++ blocks [9, 9, 7]) =
      blocks ([] ++ motif ++ [9, 7]) := by decide
  rw [e] at h4
  exact excludes_motif [] [9, 7] (by simp)
    (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> simp [Safe]) h4

/-- **The criterion.** Any list of safe gaps that carries `F` into `E`, between any two lists of safe gaps. -/
theorem excludes_of_reset (u left right : List Nat) (hne : u ≠ []) (hu : ∀ q ∈ u, Safe q)
    (hl : ∀ q ∈ left, Safe q) (hr : ∀ q ∈ right, Safe q)
    (reset : Sub (applyWord 12 (blocks u) F) E) :
    ¬ EventuallyWord (blocks (left ++ u ++ right)) := by
  let qs := left ++ u ++ right
  have safe : ∀ q ∈ qs, Safe q := by
    intro q h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact hl _ h
      · exact hu _ h
    · exact hr _ h
  have hn : qs ≠ [] := by simp [qs, hne]
  have hp : 0 < (blocks qs).length := by
    cases he : qs with
    | nil => exact (hn he).elim
    | cons q rest => simp [blocks, pulse]
  have cap : Sub (applyWord 12 (blocks qs) F) E := by
    simp only [qs, blocks, List.flatMap_append, apply_append]
    exact sub_trans (word_mono 12
      (sub_trans (word_mono 12 (preserves F stableF left hl) _) reset) _)
      (preserves E stableE right hr)
  obtain ⟨g, ranked⟩ := ranked_gaps qs safe
  apply no_word_ranked 12 E 2 (fun _ => 0) (blocks qs) g hp _ ranked
  exact sub_trans (word_mono 12 (first_period qs hn safe) _) cap

theorem iter_mono (w : List Bool) : ∀ k {A B : Nat}, Sub A B → Sub (iterW 12 w k A) (iterW 12 w k B)
  | 0, _, _, h => h
  | k + 1, _, _, h => iter_mono w k (word_mono 12 h w)

/-- **The repeated criterion.** A cyclic list of safe gaps whose `k`-fold repetition carries `F` into `E`. -/
theorem excludes_of_iterate (qs : List Nat) (safe : ∀ q ∈ qs, Safe q) (hn : qs ≠ []) (k : Nat)
    (reset : Sub (iterW 12 (blocks qs) k F) E) : ¬ EventuallyWord (blocks qs) := by
  have hp : 0 < (blocks qs).length := by
    cases he : qs with
    | nil => exact (hn he).elim
    | cons q rest => simp [blocks, pulse]
  obtain ⟨g, ranked⟩ := ranked_gaps qs safe
  apply no_word_ranked 12 E (k + 1) (fun _ => 0) (blocks qs) g hp _ ranked
  exact sub_trans (iter_mono (blocks qs) k (first_period qs hn safe)) reset

/-- **The motif across the seam.** A cyclic list of safe gaps that contains the motif cyclically. -/
theorem excludes_cyclic (qs l r : List Nat) (safe : ∀ q ∈ qs, Safe q) (h : qs ++ qs = l ++ motif ++ r) :
    ¬ EventuallyWord (blocks qs) := by
  intro hw
  have h2 := eventuallyWord_twice hw
  have e : blocks qs ++ blocks qs = blocks (l ++ motif ++ r) := by
    rw [← h]; simp [blocks, List.flatMap_append]
  rw [e] at h2
  have hs : ∀ q ∈ l ++ motif ++ r, Safe q := by
    intro q hq
    rw [← h] at hq
    rcases List.mem_append.mp hq with h1 | h1 <;> exact safe q h1
  exact excludes_motif l r (fun q hq => hs q (by simp [hq])) (fun q hq => hs q (by simp [hq])) h2

set_option Elab.async false

/-! ## Exact 88-State Minimal `{7, 9}` Reset Automaton, Uniqueness, and Sharp Infinite Families -/

def quot79 (i : Nat) : Nat :=
  if i < 239 then (if i < 119 then (if i < 59 then (if i < 29 then (if i < 14 then (if i < 7 then (if i < 3 then (if i < 1 then 0 else (if i < 2 then 1 else 5)) else (if i < 5 then (if i < 4 then 11 else 4) else (if i < 6 then 12 else 6))) else (if i < 10 then (if i < 8 then 20 else (if i < 9 then 3 else 12)) else (if i < 12 then (if i < 11 then 6 else 21) else (if i < 13 then 2 else 16)))) else (if i < 21 then (if i < 17 then (if i < 15 then 34 else (if i < 16 then 25 else 7)) else (if i < 19 then (if i < 18 then 12 else 2) else (if i < 20 then 16 else 34))) else (if i < 25 then (if i < 23 then (if i < 22 then 19 else 2) else (if i < 24 then 13 else 8)) else (if i < 27 then (if i < 26 then 25 else 2) else (if i < 28 then 47 else 37))))) else (if i < 44 then (if i < 36 then (if i < 32 then (if i < 30 then 18 else (if i < 31 then 7 else 14)) else (if i < 34 then (if i < 33 then 33 else 18) else (if i < 35 then 2 else 13))) else (if i < 40 then (if i < 38 then (if i < 37 then 9 else 25) else (if i < 39 then 2 else 15)) else (if i < 42 then (if i < 41 then 2 else 13) else (if i < 43 then 8 else 61)))) else (if i < 51 then (if i < 47 then (if i < 45 then 41 else (if i < 46 then 50 else 33)) else (if i < 49 then (if i < 48 then 24 else 7) else (if i < 50 then 14 else 10))) else (if i < 55 then (if i < 53 then (if i < 52 then 21 else 41) else (if i < 54 then 56 else 33)) else (if i < 57 then (if i < 56 then 2 else 13) else (if i < 58 then 29 else 21)))))) else (if i < 89 then (if i < 74 then (if i < 66 then (if i < 62 then (if i < 60 then 37 else (if i < 61 then 2 else 8)) else (if i < 64 then (if i < 63 then 19 else 2) else (if i < 65 then 68 else 18))) else (if i < 70 then (if i < 68 then (if i < 67 then 45 else 26) else (if i < 69 then 34 else 61)) else (if i < 72 then (if i < 71 then 41 else 56) else (if i < 73 then 32 else 22)))) else (if i < 81 then (if i < 77 then (if i < 75 then 7 else (if i < 76 then 14 else 2)) else (if i < 79 then (if i < 78 then 20 else 45) else (if i < 80 then 34 else 65))) else (if i < 85 then (if i < 83 then (if i < 82 then 39 else 26) else (if i < 84 then 34 else 19)) else (if i < 87 then (if i < 86 then 41 else 50) else (if i < 88 then 70 else 74))))) else (if i < 104 then (if i < 96 then (if i < 92 then (if i < 90 then 36 else (if i < 91 then 59 else 37)) else (if i < 94 then (if i < 93 then 27 else 2) else (if i < 95 then 47 else 68))) else (if i < 100 then (if i < 98 then (if i < 97 then 41 else 52) else (if i < 99 then 31 else 2)) else (if i < 102 then (if i < 101 then 13 else 69) else (if i < 103 then 57 else 35)))) else (if i < 111 then (if i < 107 then (if i < 105 then 48 else (if i < 106 then 37 else 33)) else (if i < 109 then (if i < 108 then 73 else 74) else (if i < 110 then 43 else 81))) else (if i < 115 then (if i < 113 then (if i < 112 then 2 else 49) else (if i < 114 then 37 else 72)) else (if i < 117 then (if i < 116 then 37 else 24) else (if i < 118 then 35 else 63))))))) else (if i < 179 then (if i < 149 then (if i < 134 then (if i < 126 then (if i < 122 then (if i < 120 then 41 else (if i < 121 then 51 else 70)) else (if i < 124 then (if i < 123 then 76 else 33) else (if i < 125 then 71 else 2))) else (if i < 130 then (if i < 128 then (if i < 127 then 46 else 37) else (if i < 129 then 60 else 78)) else (if i < 132 then (if i < 131 then 53 else 86) else (if i < 133 then 75 else 2)))) else (if i < 141 then (if i < 137 then (if i < 135 then 13 else (if i < 136 then 37 else 62)) else (if i < 139 then (if i < 138 then 79 else 24) else (if i < 140 then 41 else 32))) else (if i < 145 then (if i < 143 then (if i < 142 then 2 else 46) else (if i < 144 then 69 else 67)) else (if i < 147 then (if i < 146 then 40 else 63) else (if i < 148 then 44 else 81))))) else (if i < 164 then (if i < 156 then (if i < 152 then (if i < 150 then 79 else (if i < 151 then 22 else 2)) else (if i < 154 then (if i < 153 then 13 else 9) else (if i < 155 then 61 else 68))) else (if i < 160 then (if i < 158 then (if i < 157 then 24 else 84) else (if i < 159 then 77 else 45)) else (if i < 162 then (if i < 161 then 64 else 82) else (if i < 163 then 42 else 81)))) else (if i < 171 then (if i < 167 then (if i < 165 then 2 else (if i < 166 then 41 else 50)) else (if i < 169 then (if i < 168 then 68 else 17) else (if i < 170 then 70 else 83))) else (if i < 175 then (if i < 173 then (if i < 172 then 68 else 71) else (if i < 174 then 2 else 55)) else (if i < 177 then (if i < 176 then 53 else 54) else (if i < 178 then 68 else 70)))))) else (if i < 209 then (if i < 194 then (if i < 186 then (if i < 182 then (if i < 180 then 74 else (if i < 181 then 85 else 80)) else (if i < 184 then (if i < 183 then 81 else 69) else (if i < 185 then 58 else 87))) else (if i < 190 then (if i < 188 then (if i < 187 then 53 else 86) else (if i < 189 then 33 else 22)) else (if i < 192 then (if i < 191 then 80 else 85) else (if i < 193 then 30 else 66)))) else (if i < 201 then (if i < 197 then (if i < 195 then 35 else (if i < 196 then 66 else 70)) else (if i < 199 then (if i < 198 then 86 else 37) else (if i < 200 then 71 else 84))) else (if i < 205 then (if i < 203 then (if i < 202 then 45 else 86) else (if i < 204 then 74 else 38)) else (if i < 207 then (if i < 206 then 28 else 68) else (if i < 208 then 60 else 68))))) else (if i < 224 then (if i < 216 then (if i < 212 then (if i < 210 then 60 else (if i < 211 then 79 else 39)) else (if i < 214 then (if i < 213 then 48 else 37) else (if i < 215 then 23 else 68))) else (if i < 220 then (if i < 218 then (if i < 217 then 35 else 48) else (if i < 219 then 37 else 31)) else (if i < 222 then (if i < 221 then 24 else 2) else (if i < 223 then 46 else 37)))) else (if i < 231 then (if i < 227 then (if i < 225 then 60 else (if i < 226 then 2 else 13)) else (if i < 229 then (if i < 228 then 9 else 68) else (if i < 230 then 2 else 13))) else (if i < 235 then (if i < 233 then (if i < 232 then 9 else 29) else (if i < 234 then 21 else 2)) else (if i < 237 then (if i < 236 then 13 else 9) else (if i < 238 then 2 else 9)))))))) else 0

def step79_7 (i : Nat) : Nat :=
  if i < 88 then (if i < 44 then (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0 else 5) else (if i < 3 then 2 else (if i < 4 then 7 else 3))) else (if i < 8 then (if i < 6 then 4 else (if i < 7 then 2 else 7)) else (if i < 9 then 2 else (if i < 10 then 29 else 2)))) else (if i < 16 then (if i < 13 then (if i < 12 then 6 else 6) else (if i < 14 then 9 else (if i < 15 then 10 else 8))) else (if i < 19 then (if i < 17 then 8 else (if i < 18 then 33 else 33)) else (if i < 20 then 33 else (if i < 21 then 34 else 34))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 31 else 31) else (if i < 25 then 32 else (if i < 26 then 37 else 37))) else (if i < 30 then (if i < 28 then 37 else (if i < 29 then 37 else 39)) else (if i < 31 then 38 else (if i < 32 then 41 else 41)))) else (if i < 38 then (if i < 35 then (if i < 34 then 41 else 2) else (if i < 36 then 2 else (if i < 37 then 2 else 41))) else (if i < 41 then (if i < 39 then 39 else (if i < 40 then 35 else 2)) else (if i < 42 then 45 else (if i < 43 then 53 else 53)))))) else (if i < 66 then (if i < 55 then (if i < 49 then (if i < 46 then (if i < 45 then 53 else 36) else (if i < 47 then 9 else (if i < 48 then 8 else 37))) else (if i < 52 then (if i < 50 then 37 else (if i < 51 then 34 else 40)) else (if i < 53 then 35 else (if i < 54 then 45 else 35)))) else (if i < 60 then (if i < 57 then (if i < 56 then 30 else 34) else (if i < 58 then 33 else (if i < 59 then 37 else 37))) else (if i < 63 then (if i < 61 then 68 else (if i < 62 then 68 else 68)) else (if i < 64 then 69 else (if i < 65 then 69 else 69))))) else (if i < 77 then (if i < 71 then (if i < 68 then (if i < 67 then 68 else 68) else (if i < 69 then 70 else (if i < 70 then 70 else 73))) else (if i < 74 then (if i < 72 then 79 else (if i < 73 then 79 else 78)) else (if i < 75 then 43 else (if i < 76 then 42 else 44)))) else (if i < 82 then (if i < 79 then (if i < 78 then 80 else 84) else (if i < 80 then 70 else (if i < 81 then 86 else 86))) else (if i < 85 then (if i < 83 then 87 else (if i < 84 then 80 else 85)) else (if i < 86 then 0 else (if i < 87 then 82 else 84))))))) else 0

def step79_9 (i : Nat) : Nat :=
  if i < 88 then (if i < 44 then (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0 else 11) else (if i < 3 then 13 else (if i < 4 then 12 else 12))) else (if i < 8 then (if i < 6 then 12 else (if i < 7 then 16 else 14)) else (if i < 9 then 15 else (if i < 10 then 21 else 20)))) else (if i < 16 then (if i < 13 then (if i < 12 then 20 else 21) else (if i < 14 then 25 else (if i < 15 then 21 else 19))) else (if i < 19 then (if i < 17 then 25 else (if i < 18 then 22 else 24)) else (if i < 20 then 18 else (if i < 21 then 25 else 19))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 22 else 24) else (if i < 25 then 22 else (if i < 26 then 18 else 27))) else (if i < 30 then (if i < 28 then 24 else (if i < 29 then 23 else 26)) else (if i < 31 then 28 else (if i < 32 then 51 else 52)))) else (if i < 38 then (if i < 35 then (if i < 34 then 56 else 47) else (if i < 36 then 46 else (if i < 37 then 49 else 50))) else (if i < 41 then (if i < 39 then 48 else (if i < 40 then 48 else 55)) else (if i < 42 then 26 else (if i < 43 then 51 else 50)))))) else (if i < 66 then (if i < 55 then (if i < 49 then (if i < 46 then (if i < 45 then 54 else 59) else (if i < 47 then 61 else (if i < 48 then 61 else 60))) else (if i < 52 then (if i < 50 then 62 else (if i < 51 then 61 else 63)) else (if i < 53 then 63 else (if i < 54 then 64 else 66)))) else (if i < 60 then (if i < 57 then (if i < 56 then 66 else 65) else (if i < 58 then 71 else (if i < 59 then 71 else 72))) else (if i < 63 then (if i < 61 then 24 else (if i < 62 then 18 else 17)) else (if i < 64 then 67 else (if i < 65 then 58 else 57))))) else (if i < 77 then (if i < 71 then (if i < 68 then (if i < 67 then 60 else 71) else (if i < 69 then 74 else (if i < 70 then 76 else 74))) else (if i < 74 then (if i < 72 then 22 else (if i < 73 then 24 else 74)) else (if i < 75 then 81 else (if i < 76 then 81 else 81)))) else (if i < 82 then (if i < 79 then (if i < 78 then 81 else 77) else (if i < 80 then 83 else (if i < 81 then 74 else 75))) else (if i < 85 then (if i < 83 then 74 else (if i < 84 then 85 else 77)) else (if i < 86 then 0 else (if i < 87 then 0 else 0))))))) else 0

def reachWord79 (i : Nat) : List Nat :=
  if i < 88 then (if i < 44 then (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then [9, 9, 7, 9, 9, 7, 9, 9, 7, 9] else []) else (if i < 3 then [9, 7, 7] else (if i < 4 then [7, 7, 7] else [7, 7]))) else (if i < 8 then (if i < 6 then [7] else (if i < 7 then [9, 7] else [7, 7, 7, 7])) else (if i < 9 then [9, 7, 9, 7] else (if i < 10 then [9, 7, 7, 9, 7] else [7, 7, 7, 7, 9, 7])))) else (if i < 16 then (if i < 13 then (if i < 12 then [9] else [7, 9]) else (if i < 14 then [9, 7, 7, 9] else (if i < 15 then [7, 7, 7, 7, 9] else [9, 7, 9, 7, 9]))) else (if i < 19 then (if i < 17 then [9, 7, 9] else (if i < 18 then [9, 9, 9, 7, 7, 7, 7, 9, 9, 9] else [9, 9, 9, 9])) else (if i < 20 then [7, 9, 9, 9] else (if i < 21 then [9, 9] else [7, 9, 9]))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then [9, 9, 9, 9, 9, 9] else [9, 9, 9, 9, 9, 9, 7, 9, 7, 9, 7, 9, 9]) else (if i < 25 then [9, 9, 9, 9, 9] else (if i < 26 then [9, 9, 9] else [9, 9, 9, 7, 7, 9]))) else (if i < 30 then (if i < 28 then [9, 9, 9, 7, 7, 9, 9] else (if i < 29 then [9, 9, 9, 9, 9, 9, 7, 9, 7, 9, 7, 9] else [9, 7, 7, 9, 7, 7])) else (if i < 31 then [9, 9, 9, 9, 9, 9, 7, 9, 7, 9, 7] else (if i < 32 then [9, 9, 9, 9, 9, 9, 7] else [9, 9, 9, 9, 9, 7])))) else (if i < 38 then (if i < 35 then (if i < 34 then [7, 9, 9, 9, 7] else [9, 9, 7]) else (if i < 36 then [9, 7, 7, 9, 7, 7, 7, 7] else (if i < 37 then [9, 9, 9, 7, 7, 7, 7] else [9, 9, 9, 7]))) else (if i < 41 then (if i < 39 then [9, 9, 9, 9, 9, 9, 7, 9, 7, 9, 7, 7] else (if i < 40 then [9, 7, 7, 9, 7, 7, 7] else [9, 9, 9, 9, 9, 9, 7, 9, 7])) else (if i < 42 then [9, 9, 9, 7, 7] else (if i < 43 then [9, 9, 7, 9, 9, 7, 9, 9, 9, 7] else [9, 9, 7, 9, 9, 7, 9, 7])))))) else (if i < 66 then (if i < 55 then (if i < 49 then (if i < 46 then (if i < 45 then [7, 9, 9, 9, 7, 9, 9, 7, 9, 7] else [9, 9, 9, 7, 7, 7]) else (if i < 47 then [9, 7, 7, 9, 7, 7, 7, 7, 9] else (if i < 48 then [9, 9, 7, 9] else [9, 7, 7, 9, 7, 7, 7, 9]))) else (if i < 52 then (if i < 50 then [9, 9, 9, 7, 7, 7, 7, 9] else (if i < 51 then [9, 9, 9, 7, 9] else [9, 9, 9, 9, 9, 9, 7, 9])) else (if i < 53 then [9, 9, 9, 9, 9, 7, 9] else (if i < 54 then [9, 9, 7, 9, 9, 7, 9, 7, 7] else [7, 9, 9, 9, 7, 9, 9, 7, 9, 7, 9])))) else (if i < 60 then (if i < 57 then (if i < 56 then [9, 9, 9, 9, 9, 9, 7, 9, 7, 9] else [7, 9, 9, 9, 7, 9]) else (if i < 58 then [7, 9, 9, 9, 7, 9, 9, 9] else (if i < 59 then [9, 9, 7, 9, 9, 7, 9, 7, 7, 9, 9] else [9, 9, 9, 7, 7, 7, 9]))) else (if i < 63 then (if i < 61 then [9, 7, 7, 9, 7, 7, 7, 9, 9] else (if i < 62 then [9, 9, 7, 9, 9] else [9, 9, 9, 7, 7, 7, 7, 9, 9])) else (if i < 64 then [9, 9, 9, 9, 9, 7, 9, 9] else (if i < 65 then [9, 9, 7, 9, 9, 7, 9, 7, 7, 9] else [7, 9, 9, 9, 7, 9, 9]))))) else (if i < 77 then (if i < 71 then (if i < 68 then (if i < 67 then [9, 9, 9, 9, 9, 9, 7, 9, 7, 9, 9] else [9, 9, 9, 9, 9, 7, 9, 9, 9]) else (if i < 69 then [9, 9, 7, 9, 9, 7] else (if i < 70 then [7, 9, 9, 9, 7, 9, 9, 7] else [9, 9, 7, 9, 9, 7, 7]))) else (if i < 74 then (if i < 72 then [7, 9, 9, 9, 7, 9, 9, 9, 9] else (if i < 73 then [9, 9, 9, 7, 7, 7, 9, 9] else [9, 9, 7, 9, 9, 7, 7, 7])) else (if i < 75 then [9, 9, 7, 9, 9, 7, 9] else (if i < 76 then [9, 9, 7, 9, 9, 7, 9, 9, 9] else [7, 9, 9, 9, 7, 9, 9, 7, 9])))) else (if i < 82 then (if i < 79 then (if i < 78 then [9, 9, 7, 9, 9, 7, 7, 7, 7, 9] else [9, 9, 7, 9, 9, 7, 7, 7, 7]) else (if i < 80 then [9, 9, 9, 7, 7, 7, 9, 9, 7] else (if i < 81 then [9, 9, 7, 9, 9, 7, 7, 7, 7, 9, 7] else [9, 9, 7, 9, 9, 7, 9, 9]))) else (if i < 85 then (if i < 83 then [9, 9, 7, 9, 9, 7, 9, 9, 7, 7] else (if i < 84 then [9, 9, 9, 7, 7, 7, 9, 9, 7, 9] else [9, 9, 7, 9, 9, 7, 7, 7, 7, 7])) else (if i < 86 then [9, 9, 7, 9, 9, 7, 7, 7, 7, 7, 7] else (if i < 87 then [9, 9, 7, 9, 9, 7, 9, 9, 7] else [9, 9, 7, 9, 9, 7, 9, 9, 7, 7, 7]))))))) else []

def potLen79 (i : Nat) : Nat :=
  if i < 88 then (if i < 44 then (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 10 else 0) else (if i < 3 then 3 else (if i < 4 then 3 else 2))) else (if i < 8 then (if i < 6 then 1 else (if i < 7 then 2 else 4)) else (if i < 9 then 4 else (if i < 10 then 5 else 6)))) else (if i < 16 then (if i < 13 then (if i < 12 then 1 else 2) else (if i < 14 then 4 else (if i < 15 then 5 else 5))) else (if i < 19 then (if i < 17 then 3 else (if i < 18 then 10 else 4)) else (if i < 20 then 4 else (if i < 21 then 2 else 3))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 6 else 13) else (if i < 25 then 5 else (if i < 26 then 3 else 6))) else (if i < 30 then (if i < 28 then 7 else (if i < 29 then 12 else 6)) else (if i < 31 then 11 else (if i < 32 then 7 else 6)))) else (if i < 38 then (if i < 35 then (if i < 34 then 5 else 3) else (if i < 36 then 8 else (if i < 37 then 7 else 4))) else (if i < 41 then (if i < 39 then 12 else (if i < 40 then 7 else 9)) else (if i < 42 then 5 else (if i < 43 then 10 else 8)))))) else (if i < 66 then (if i < 55 then (if i < 49 then (if i < 46 then (if i < 45 then 10 else 6) else (if i < 47 then 9 else (if i < 48 then 4 else 8))) else (if i < 52 then (if i < 50 then 8 else (if i < 51 then 5 else 8)) else (if i < 53 then 7 else (if i < 54 then 9 else 11)))) else (if i < 60 then (if i < 57 then (if i < 56 then 10 else 6) else (if i < 58 then 8 else (if i < 59 then 11 else 7))) else (if i < 63 then (if i < 61 then 9 else (if i < 62 then 5 else 9)) else (if i < 64 then 8 else (if i < 65 then 10 else 7))))) else (if i < 77 then (if i < 71 then (if i < 68 then (if i < 67 then 11 else 9) else (if i < 69 then 6 else (if i < 70 then 8 else 7))) else (if i < 74 then (if i < 72 then 9 else (if i < 73 then 8 else 8)) else (if i < 75 then 7 else (if i < 76 then 9 else 9)))) else (if i < 82 then (if i < 79 then (if i < 78 then 10 else 9) else (if i < 80 then 9 else (if i < 81 then 11 else 8))) else (if i < 85 then (if i < 83 then 10 else (if i < 84 then 10 else 10)) else (if i < 86 then 11 else (if i < 87 then 9 else 11))))))) else 0

def potNine79 (i : Nat) : Nat :=
  if i < 88 then (if i < 44 then (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 4 else 0) else (if i < 3 then 1 else (if i < 4 then 0 else 0))) else (if i < 8 then (if i < 6 then 0 else (if i < 7 then 1 else 0)) else (if i < 9 then 2 else (if i < 10 then 2 else 1)))) else (if i < 16 then (if i < 13 then (if i < 12 then 1 else 1) else (if i < 14 then 2 else (if i < 15 then 1 else 3))) else (if i < 19 then (if i < 17 then 2 else (if i < 18 then 6 else 4)) else (if i < 20 then 3 else (if i < 21 then 2 else 2))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 6 else 10) else (if i < 25 then 5 else (if i < 26 then 3 else 3))) else (if i < 30 then (if i < 28 then 4 else (if i < 29 then 9 else 2)) else (if i < 31 then 8 else (if i < 32 then 6 else 5)))) else (if i < 38 then (if i < 35 then (if i < 34 then 3 else 2) else (if i < 36 then 2 else (if i < 37 then 3 else 3))) else (if i < 41 then (if i < 39 then 8 else (if i < 40 then 2 else 7)) else (if i < 42 then 3 else (if i < 43 then 7 else 5)))))) else (if i < 66 then (if i < 55 then (if i < 49 then (if i < 46 then (if i < 45 then 6 else 3) else (if i < 47 then 3 else (if i < 48 then 3 else 3))) else (if i < 52 then (if i < 50 then 4 else (if i < 51 then 4 else 7)) else (if i < 53 then 6 else (if i < 54 then 5 else 7)))) else (if i < 60 then (if i < 57 then (if i < 56 then 8 else 4) else (if i < 58 then 6 else (if i < 59 then 7 else 4))) else (if i < 63 then (if i < 61 then 4 else (if i < 62 then 4 else 5)) else (if i < 64 then 7 else (if i < 65 then 6 else 5))))) else (if i < 77 then (if i < 71 then (if i < 68 then (if i < 67 then 8 else 8) else (if i < 69 then 4 else (if i < 70 then 5 else 4))) else (if i < 74 then (if i < 72 then 7 else (if i < 73 then 5 else 4)) else (if i < 75 then 5 else (if i < 76 then 7 else 6)))) else (if i < 82 then (if i < 79 then (if i < 78 then 5 else 4) else (if i < 80 then 5 else (if i < 81 then 5 else 6))) else (if i < 85 then (if i < 83 then 5 else (if i < 84 then 6 else 4)) else (if i < 86 then 4 else (if i < 87 then 5 else 5))))))) else 0

def potSeven79 (i : Nat) : Nat :=
  if i < 88 then (if i < 44 then (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 2 else 0) else (if i < 3 then 2 else (if i < 4 then 3 else 2))) else (if i < 8 then (if i < 6 then 1 else (if i < 7 then 1 else 4)) else (if i < 9 then 2 else (if i < 10 then 3 else 5)))) else (if i < 16 then (if i < 13 then (if i < 12 then 0 else 1) else (if i < 14 then 2 else (if i < 15 then 4 else 2))) else (if i < 19 then (if i < 17 then 1 else (if i < 18 then 4 else 0)) else (if i < 20 then 1 else (if i < 21 then 0 else 1))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 0 else 3) else (if i < 25 then 0 else (if i < 26 then 0 else 2))) else (if i < 30 then (if i < 28 then 2 else (if i < 29 then 3 else 4)) else (if i < 31 then 3 else (if i < 32 then 1 else 1)))) else (if i < 38 then (if i < 35 then (if i < 34 then 1 else 1) else (if i < 36 then 2 else (if i < 37 then 4 else 1))) else (if i < 41 then (if i < 39 then 4 else (if i < 40 then 5 else 2)) else (if i < 42 then 2 else (if i < 43 then 3 else 3)))))) else (if i < 66 then (if i < 55 then (if i < 49 then (if i < 46 then (if i < 45 then 3 else 3) else (if i < 47 then 2 else (if i < 48 then 1 else 4))) else (if i < 52 then (if i < 50 then 4 else (if i < 51 then 1 else 1)) else (if i < 53 then 1 else (if i < 54 then 4 else 3)))) else (if i < 60 then (if i < 57 then (if i < 56 then 2 else 1) else (if i < 58 then 1 else (if i < 59 then 4 else 3))) else (if i < 63 then (if i < 61 then 2 else (if i < 62 then 1 else 4)) else (if i < 64 then 1 else (if i < 65 then 4 else 1))))) else (if i < 77 then (if i < 71 then (if i < 68 then (if i < 67 then 2 else 1) else (if i < 69 then 2 else (if i < 70 then 2 else 3))) else (if i < 74 then (if i < 72 then 1 else (if i < 73 then 3 else 4)) else (if i < 75 then 2 else (if i < 76 then 2 else 2)))) else (if i < 82 then (if i < 79 then (if i < 78 then 5 else 5) else (if i < 80 then 2 else (if i < 81 then 3 else 2))) else (if i < 85 then (if i < 83 then 4 else (if i < 84 then 2 else 6)) else (if i < 86 then 2 else (if i < 87 then 3 else 5))))))) else 0

def potTick79 (i : Nat) : Nat :=
  if i < 88 then (if i < 44 then (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 94 else 0) else (if i < 3 then 26 else (if i < 4 then 24 else 16))) else (if i < 8 then (if i < 6 then 8 else (if i < 7 then 18 else 32)) else (if i < 9 then 36 else (if i < 10 then 44 else 50)))) else (if i < 16 then (if i < 13 then (if i < 12 then 10 else 18) else (if i < 14 then 36 else (if i < 15 then 42 else 46))) else (if i < 19 then (if i < 17 then 28 else (if i < 18 then 92 else 40)) else (if i < 20 then 38 else (if i < 21 then 20 else 28))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 60 else 124) else (if i < 25 then 50 else (if i < 26 then 30 else 56))) else (if i < 30 then (if i < 28 then 66 else (if i < 29 then 114 else 52)) else (if i < 31 then 104 else (if i < 32 then 68 else 58)))) else (if i < 38 then (if i < 35 then (if i < 34 then 46 else 28) else (if i < 36 then 68 else (if i < 37 then 62 else 38))) else (if i < 41 then (if i < 39 then 112 else (if i < 40 then 60 else 86)) else (if i < 42 then 46 else (if i < 43 then 94 else 74)))))) else (if i < 66 then (if i < 55 then (if i < 49 then (if i < 46 then (if i < 45 then 92 else 54) else (if i < 47 then 78 else (if i < 48 then 38 else 70))) else (if i < 52 then (if i < 50 then 72 else (if i < 51 then 48 else 78)) else (if i < 53 then 68 else (if i < 54 then 82 else 102)))) else (if i < 60 then (if i < 57 then (if i < 56 then 96 else 56) else (if i < 58 then 76 else (if i < 59 then 102 else 64))) else (if i < 63 then (if i < 61 then 80 else (if i < 62 then 48 else 82)) else (if i < 64 then 78 else (if i < 65 then 92 else 66))))) else (if i < 77 then (if i < 71 then (if i < 68 then (if i < 67 then 106 else 88) else (if i < 69 then 56 else (if i < 70 then 74 else 64))) else (if i < 74 then (if i < 72 then 86 else (if i < 73 then 74 else 72)) else (if i < 75 then 66 else (if i < 76 then 86 else 84)))) else (if i < 82 then (if i < 79 then (if i < 78 then 90 else 80) else (if i < 80 then 82 else (if i < 81 then 98 else 76))) else (if i < 85 then (if i < 83 then 92 else (if i < 84 then 92 else 88)) else (if i < 86 then 96 else (if i < 87 then 84 else 100))))))) else 0


def step79 (s q : Nat) : Nat :=
  if q == 7 then step79_7 s else step79_9 s

def run79 : Nat → List Nat → Nat
  | s, [] => s
  | s, q :: qs => run79 (step79 s q) qs

def run239 : Nat → List Nat → Nat
  | i, [] => i
  | i, q :: qs => run239 (if q == 7 then next239_7 i else next239_9 i) qs

private theorem testBit_notE (b : Nat) :
    notE_c.testBit b = (decide (b < 2 ^ 12) && !E.testBit b) := by
  rw [notE_eq_fullSet_xor_E, Nat.testBit_xor, testBit_fullSet]
  cases hb : decide (b < 2 ^ 12)
  · cases hE : E.testBit b
    · rfl
    · have hf := sub_E_fullSet b hE
      rw [testBit_fullSet, hb] at hf
      exact absurd hf (by decide)
  · cases E.testBit b <;> rfl

private theorem split_notE {S : Nat} (hS : Sub S (fullSet 12)) :
    (S &&& notE_c) ||| (S &&& E) = S := by
  apply Nat.eq_of_testBit_eq; intro b
  simp only [Nat.testBit_or, Nat.testBit_and, testBit_notE]
  cases hs : S.testBit b
  · simp
  · have hb := hS b hs; rw [testBit_fullSet] at hb
    simp only [hb, Bool.true_and]
    cases E.testBit b <;> rfl

private theorem sub_E_iff_and_notE_zero {S : Nat} (hS : Sub S (fullSet 12)) :
    Sub S E ↔ S &&& notE_c = 0 := by
  constructor
  · intro h; apply Nat.eq_of_testBit_eq; intro b
    simp only [Nat.testBit_and, testBit_notE, Nat.zero_testBit]
    cases hs : S.testBit b
    · rfl
    · simp [h b hs]
  · intro hz b hs
    have hb := hS b hs; rw [testBit_fullSet] at hb
    have v := congrArg (fun n : Nat => n.testBit b) hz
    simp only [Nat.testBit_and, testBit_notE, hs, hb, Bool.true_and, Nat.zero_testBit] at v
    cases hE : E.testBit b
    · rw [hE] at v; exact absurd v (by decide)
    · rfl


private theorem apply_pulse_and_notE {q S : Nat} (hq : Safe q) (hS : Sub S (fullSet 12)) :
    (applyWord 12 (pulse q) S) &&& notE_c =
    (applyWord 12 (pulse q) (S &&& notE_c)) &&& notE_c := by
  have hSE : Sub (S &&& E) E := by
    intro b hb; rw [Nat.testBit_and] at hb; exact (Bool.and_eq_true _ _).mp hb |>.2
  have himgE : Sub (applyWord 12 (pulse q) (S &&& E)) E :=
    sub_trans (word_mono 12 hSE (pulse q)) (by rw [apply_pulse]; exact stableE _ hq)
  have hzero : (applyWord 12 (pulse q) (S &&& E)) &&& notE_c = 0 :=
    (sub_E_iff_and_notE_zero (sub_trans himgE sub_E_fullSet)).mp himgE
  conv => lhs; rw [← split_notE hS]
  rw [applyWord_or, and_or_distrib_r, hzero, Nat.or_zero]

def hom239_88_ok : Bool :=
  (List.range 239).all (fun i =>
    (next239_7 i < 239) && (next239_9 i < 239) &&
    (quot79 i < 88) && ((quot79 i == 0) == (i == 0)) &&
    (quot79 (next239_7 i) == step79 (quot79 i) 7) &&
    (quot79 (next239_9 i) == step79 (quot79 i) 9)) &&
  (quot79 1 == 1)

set_option maxRecDepth 100000 in
private theorem hom239_88_ok_true : hom239_88_ok = true := by decide +kernel

private theorem hom239_spec {i : Nat} (hi : i < 239) :
    next239_7 i < 239 ∧ next239_9 i < 239 ∧ quot79 i < 88 ∧
    (quot79 i == 0) = (i == 0) ∧
    quot79 (next239_7 i) = step79 (quot79 i) 7 ∧
    quot79 (next239_9 i) = step79 (quot79 i) 9 := by
  have h0 := hom239_88_ok_true; unfold hom239_88_ok at h0
  simp only [Bool.and_eq_true] at h0
  have hi_spec := List.all_eq_true.mp h0.1 i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi_spec
  rcases hi_spec with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem run239_tracks : ∀ (qs : List Nat), (∀ q ∈ qs, q = 7 ∨ q = 9) →
    ∀ {S i : Nat}, Sub S F → i < 239 → S &&& notE_c = s79At i →
      run239 i qs < 239 ∧
      (applyWord 12 (blocks qs) S) &&& notE_c = s79At (run239 i qs) ∧
      quot79 (run239 i qs) = run79 (quot79 i) qs
  | [], _, _, i, _, hi, hSi => ⟨hi, hSi, rfl⟩
  | q :: qs, h79, S, i, hSF, hi, hSi => by
    have hq : q = 7 ∨ q = 9 := h79 q (by simp)
    have hrest : ∀ r ∈ qs, r = 7 ∨ r = 9 := fun r hr => h79 r (by simp [hr])
    have hsafe : Safe q := by rcases hq with rfl | rfl; exact Or.inl rfl; exact Or.inr (by decide)
    obtain ⟨_, ht7, ht9⟩ := chkOne79_spec (chk239_at hi)
    change applyWord 12 (pulse 7) (s79At i) &&& notE_c = s79At (next239_7 i) at ht7
    change applyWord 12 (pulse 9) (s79At i) &&& notE_c = s79At (next239_9 i) at ht9
    obtain ⟨hn7, hn9, _, _, hq7, hq9⟩ := hom239_spec hi
    have hnext_F : Sub (applyWord 12 (pulse q) S) F :=
      sub_trans (word_mono 12 hSF (pulse q)) (by rw [apply_pulse]; exact stableF _ hsafe)
    have hstep_eq := apply_pulse_and_notE hsafe (sub_trans hSF sub_F_fullSet)
    rw [hSi] at hstep_eq
    unfold blocks; rw [List.flatMap_cons, apply_append]
    rcases hq with rfl | rfl
    · rw [ht7] at hstep_eq
      obtain ⟨r1, r2, r3⟩ := run239_tracks qs hrest hnext_F hn7 hstep_eq
      have hd1 : run239 i (7 :: qs) = run239 (next239_7 i) qs := rfl
      have hd2 : run79 (quot79 i) (7 :: qs) = run79 (step79 (quot79 i) 7) qs := rfl
      rw [hd1, hd2, ← hq7]
      exact ⟨r1, r2, r3⟩
    · rw [ht9] at hstep_eq
      obtain ⟨r1, r2, r3⟩ := run239_tracks qs hrest hnext_F hn9 hstep_eq
      have hd1 : run239 i (9 :: qs) = run239 (next239_9 i) qs := rfl
      have hd2 : run79 (quot79 i) (9 :: qs) = run79 (step79 (quot79 i) 9) qs := rfl
      rw [hd1, hd2, ← hq9]
      exact ⟨r1, r2, r3⟩

/-- **Exact characterization of `{7, 9}` resets via the 88-state DFA (`↔`):**
for any `{7, 9}` gap word `qs`, `blocks qs` carries `F` into `E` if and only if
`run79 1 qs = 0` on the 88-state minimal DFA. -/
theorem reset79_iff_dfa {qs : List Nat} (h79 : ∀ q ∈ qs, q = 7 ∨ q = 9) :
    Sub (applyWord 12 (blocks qs) F) E ↔ run79 1 qs = 0 := by
  have hs_safe : ∀ q ∈ qs, Safe q := by
    intro q hq; rcases h79 q hq with rfl | rfl; exact Or.inl rfl; exact Or.inr (by decide)
  have himgF : Sub (applyWord 12 (blocks qs) F) F := preserves F stableF qs hs_safe
  rw [sub_E_iff_and_notE_zero (sub_trans himgF sub_F_fullSet)]
  have hinit : F &&& notE_c = s79At 1 := F_and_notE_eq_s79_1
  obtain ⟨hi_end, hmask_end, hquot_end⟩ := run239_tracks qs h79 (sub_refl F) (by decide : 1 < 239) hinit
  have hq1 : quot79 1 = 1 := by decide
  rw [hq1] at hquot_end
  rw [hmask_end]
  obtain ⟨hzero_spec, _, _⟩ := chkOne79_spec (chk239_at hi_end)
  obtain ⟨_, _, _, hq_zero, _, _⟩ := hom239_spec hi_end
  rw [hquot_end] at hq_zero
  constructor
  · intro hz
    have hb : (s79At (run239 1 qs) == 0) = true := beq_iff_eq.mpr hz
    rw [hzero_spec, ← hq_zero] at hb
    exact beq_iff_eq.mp hb
  · intro hr0
    have hb : (run79 1 qs == 0) = true := beq_iff_eq.mpr hr0
    rw [hq_zero, ← hzero_spec] at hb
    exact beq_iff_eq.mp hb

def preSig79 (i : Nat) : Nat :=
  if i < 88 then (if i < 44 then (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 67108863 else 0) else (if i < 3 then 35128352 else (if i < 4 then 34079744 else 34078720))) else (if i < 8 then (if i < 6 then 524288 else (if i < 7 then 35128320 else 34079776)) else (if i < 9 then 35259392 else (if i < 10 then 35275912 else 35128448)))) else (if i < 16 then (if i < 13 then (if i < 12 then 34078848 else 34209920) else (if i < 14 then 34226336 else (if i < 15 then 34226304 else 34218144))) else (if i < 19 then (if i < 17 then 34209952 else (if i < 18 then 51047393 else 51045345)) else (if i < 20 then 51045025 else (if i < 21 then 34210464 else 34218656))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 59436017 else 59433969) else (if i < 25 then 51047409 else (if i < 26 then 51012257 else 51004065))) else (if i < 30 then (if i < 28 then 51012577 else (if i < 29 then 51014369 else 35145384)) else (if i < 31 then 52053928 else (if i < 32 then 35341770 else 35341706)))) else (if i < 38 then (if i < 35 then (if i < 34 then 35276170 else 35259394) else (if i < 36 then 35259426 else (if i < 37 then 35259554 else 35275914))) else (if i < 41 then (if i < 39 then 35276458 else (if i < 40 then 35260066 else 35324962)) else (if i < 42 then 39339688 else (if i < 43 then 35341786 else 35275930)))))) else (if i < 66 then (if i < 55 then (if i < 49 then (if i < 46 then (if i < 45 then 35341466 else 52053666) else (if i < 47 then 34234532 else (if i < 48 then 34218148 else 51012261))) else (if i < 52 then (if i < 50 then 34235045 else (if i < 51 then 34218660 else 35335862)) else (if i < 53 then 35335846 else (if i < 54 then 39415468 else 35268262)))) else (if i < 60 then (if i < 57 then (if i < 56 then 35284142 else 34286244) else (if i < 58 then 51045349 else (if i < 59 then 51012581 else 51012325))) else (if i < 63 then (if i < 61 then 56289257 else (if i < 62 then 56288937 else 56289193)) else (if i < 64 then 64677551 else (if i < 65 then 64669355 else 64677547))))) else (if i < 77 then (if i < 71 then (if i < 68 then (if i < 67 then 56288941 else 56289261) else (if i < 69 then 56281003 else (if i < 70 then 56281067 else 56543147))) else (if i < 74 then (if i < 72 then 56291321 else (if i < 73 then 56289273 else 56547243)) else (if i < 75 then 51080165 else (if i < 76 then 59501557 else 51080181)))) else (if i < 82 then (if i < 79 then (if i < 78 then 56356845 else 56555439) else (if i < 80 then 56354735 else (if i < 81 then 64669627 else 64679931))) else (if i < 85 then (if i < 83 then 64935867 else (if i < 84 then 56356847 else 64944063)) else (if i < 86 then 65011711 else (if i < 87 then 56618991 else 56623087))))))) else 0

def sigMask79 (s : Nat) : List (List Nat) → Nat
  | [] => 0
  | w :: ws => (if run79 s w == 0 then 1 else 0) + 2 * sigMask79 s ws

def sepWords79 : List (List Nat) := [[7, 7, 7, 9, 9, 7, 9, 7, 7, 9], [9, 9, 7, 7, 9, 9, 7, 9], [9, 7, 9, 9, 7, 9], [7, 7, 9, 9, 7, 7, 9, 9, 7, 9], [7, 9, 9, 9, 7, 7, 7, 7, 7, 7, 7], [9, 7, 9, 7, 9, 9, 7, 7, 7, 7, 7, 7, 7], [9, 7, 9, 9, 9, 7, 7, 7, 7, 7, 7, 7], [9, 7, 9, 9, 7, 7, 7, 7, 7, 7, 7], [9, 9, 7, 9, 7, 9, 9, 9, 7, 7, 7, 7, 7, 7, 7], [7, 9, 9, 7, 7, 9, 9, 7, 9], [7, 9, 7, 9, 7, 9, 9, 7, 7, 7, 7, 7, 7, 7], [9, 7, 9, 7, 9, 9, 9, 7, 7, 7, 7, 7, 7, 7], [7, 7, 7, 7], [9, 7, 9, 9, 9, 9, 7, 9, 7, 7, 9], [7, 9, 7, 9, 9, 7, 7, 7, 7, 7, 7, 7], [7, 9, 9, 9, 9, 7, 9, 7, 7, 9], [9, 9, 9, 7, 7, 7, 7, 7, 7, 7], [9, 9, 7, 9, 9, 9, 9, 7, 9, 7, 7, 9], [7, 7, 7, 7, 7], [9, 9, 9, 7, 9, 9, 9, 9, 7, 9, 7, 7, 9], [7, 9, 7, 7, 9, 7, 9, 9, 7, 7, 7, 7, 7, 7, 7], [], [7, 9, 9, 7, 9, 7, 7, 9], [7, 9, 7, 9, 9, 9, 7, 7, 7, 7, 7, 7, 7], [9, 9, 7, 9, 9, 9, 7, 7, 7, 7, 7, 7, 7], [7, 7, 9, 7, 9, 7, 9, 9, 7, 7, 7, 7, 7, 7, 7]]

def dfa88_props_ok : Bool :=
  -- 1. Reachability of all 88 states from initial state 1
  (List.range 88).all (fun s =>
    (reachWord79 s).all (fun q => q == 7 || q == 9) && (run79 1 (reachWord79 s) == s)) &&
  -- 2. Pairwise Myhill-Nerode separability via 26-bit state signatures `preSig79`
  sepWords79.all (fun w => w.all (fun q => q == 7 || q == 9)) &&
  (List.range 88).all (fun s => sigMask79 s sepWords79 == preSig79 s) &&
  (List.range 88).all (fun s1 => (List.range 88).all (fun s2 => (s1 == s2) || (preSig79 s1 != preSig79 s2))) &&
  -- 3. Closure of `0..87`, sink `0`, and shortest-path potential inequalities
  (step79 0 7 == 0) && (step79 0 9 == 0) &&
  (potLen79 1 == 0) && (potLen79 0 == 10) &&
  (potNine79 1 == 0) && (potNine79 0 == 4) &&
  (potSeven79 1 == 0) && (potSeven79 0 == 2) &&
  (potTick79 1 == 0) && (potTick79 0 == 94) &&
  (List.range 88).all (fun s =>
    (step79 s 7 < 88) && (step79 s 9 < 88) &&
    (potLen79 (step79 s 7) ≤ potLen79 s + 1) && (potLen79 (step79 s 9) ≤ potLen79 s + 1) &&
    (potNine79 (step79 s 7) ≤ potNine79 s) && (potNine79 (step79 s 9) ≤ potNine79 s + 1) &&
    (potSeven79 (step79 s 7) ≤ potSeven79 s + 1) && (potSeven79 (step79 s 9) ≤ potSeven79 s) &&
    (potTick79 (step79 s 7) ≤ potTick79 s + 8) && (potTick79 (step79 s 9) ≤ potTick79 s + 10)) &&
  -- 4. Functional monoid stabilization of `7^m` and `9^m` + base cases `0..7` for both sharp families
  (List.range 88).all (fun s =>
    (run79 s (List.replicate 8 7) == run79 s (List.replicate 7 7)) &&
    (run79 s (List.replicate 8 9) == run79 s (List.replicate 6 9))) &&
  (List.range 8).all (fun m =>
    (run79 1 ((List.replicate 4 ([9, 9, 7, 9, 9] ++ List.replicate m 7)).flatten) == 0) &&
    (run79 1 ((List.replicate 8 ([9, 9, 9, 9, 7, 9, 9, 9, 9, 7] ++ List.replicate m 9)).flatten) == 0))

set_option maxRecDepth 100000 in
private theorem dfa88_props_ok_true : dfa88_props_ok = true := by decide +kernel

private theorem dfa88_unpack :
    ((List.range 88).all (fun s =>
      (reachWord79 s).all (fun q => q == 7 || q == 9) && (run79 1 (reachWord79 s) == s))) = true ∧
    (sepWords79.all (fun w => w.all (fun q => q == 7 || q == 9))) = true ∧
    ((List.range 88).all (fun s => sigMask79 s sepWords79 == preSig79 s)) = true ∧
    ((List.range 88).all (fun s1 => (List.range 88).all (fun s2 => (s1 == s2) || (preSig79 s1 != preSig79 s2)))) = true ∧
    ((List.range 88).all (fun s =>
      (step79 s 7 < 88) && (step79 s 9 < 88) &&
      (potLen79 (step79 s 7) ≤ potLen79 s + 1) && (potLen79 (step79 s 9) ≤ potLen79 s + 1) &&
      (potNine79 (step79 s 7) ≤ potNine79 s) && (potNine79 (step79 s 9) ≤ potNine79 s + 1) &&
      (potSeven79 (step79 s 7) ≤ potSeven79 s + 1) && (potSeven79 (step79 s 9) ≤ potSeven79 s) &&
      (potTick79 (step79 s 7) ≤ potTick79 s + 8) && (potTick79 (step79 s 9) ≤ potTick79 s + 10))) = true ∧
    ((List.range 88).all (fun s =>
      (run79 s (List.replicate 8 7) == run79 s (List.replicate 7 7)) &&
      (run79 s (List.replicate 8 9) == run79 s (List.replicate 6 9)))) = true ∧
    ((List.range 8).all (fun m =>
      (run79 1 ((List.replicate 4 ([9, 9, 7, 9, 9] ++ List.replicate m 7)).flatten) == 0) &&
      (run79 1 ((List.replicate 8 ([9, 9, 9, 9, 7, 9, 9, 9, 9, 7] ++ List.replicate m 9)).flatten) == 0))) = true := by
  have h := dfa88_props_ok_true; unfold dfa88_props_ok at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3a⟩, c3b⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, c4⟩, c5⟩, c6⟩
  exact ⟨c1, c2, c3a, c3b, c4, c5, c6⟩

private theorem sigMask79_eq_of_indist {s₁ s₂ : Nat} :
    ∀ (ws : List (List Nat)), (∀ w ∈ ws, (run79 s₁ w == 0) = (run79 s₂ w == 0)) →
      sigMask79 s₁ ws = sigMask79 s₂ ws
  | [], _ => rfl
  | w :: ws, h => by
    simp only [sigMask79, h w (by simp), sigMask79_eq_of_indist ws (fun u hu => h u (List.mem_cons_of_mem w hu))]


def words79_reset : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (words79_reset n).map (7 :: ·) ++ (words79_reset n).map (9 :: ·)

def motif_unique10_ok : Bool :=
  (words79_reset 10).all (fun w => !(run79 1 w == 0) || decide (w = motif))

set_option maxRecDepth 100000 in
private theorem motif_unique10_ok_true : motif_unique10_ok = true := by decide +kernel

/-- **Hopcroft minimality (Part 1 — Reachability):** every state `s < 88` is reached from `1`
by an explicit `{7, 9}` word. -/
theorem reset79_dfa_reachable {s : Nat} (hs : s < 88) :
    (∀ q ∈ reachWord79 s, q = 7 ∨ q = 9) ∧ run79 1 (reachWord79 s) = s := by
  have hs_ok := List.all_eq_true.mp dfa88_unpack.1 s (List.mem_range.mpr hs)
  simp only [Bool.and_eq_true, beq_iff_eq] at hs_ok
  refine ⟨fun q hq => ?_, hs_ok.2⟩
  have hqb := List.all_eq_true.mp hs_ok.1 q hq
  simp only [Bool.or_eq_true, beq_iff_eq] at hqb
  exact hqb

/-- **Hopcroft minimality (Part 2 — Myhill–Nerode separability):** any two distinct states
`s₁ ≠ s₂` in `0..87` are separated by a `{7, 9}` suffix word wrt state `0`. -/
theorem reset79_dfa_separable {s₁ s₂ : Nat} (h₁ : s₁ < 88) (h₂ : s₂ < 88) (hne : s₁ ≠ s₂) :
    ∃ w, (∀ q ∈ w, q = 7 ∨ q = 9) ∧ ((run79 s₁ w = 0) ↔ ¬ (run79 s₂ w = 0)) := by
  have hsep_wf := dfa88_unpack.2.1
  have hsig_eq := dfa88_unpack.2.2.1
  have hsig_ne := dfa88_unpack.2.2.2.1
  have e_s1 : sigMask79 s₁ sepWords79 = preSig79 s₁ :=
    beq_iff_eq.mp (List.all_eq_true.mp hsig_eq s₁ (List.mem_range.mpr h₁))
  have e_s2 : sigMask79 s₂ sepWords79 = preSig79 s₂ :=
    beq_iff_eq.mp (List.all_eq_true.mp hsig_eq s₂ (List.mem_range.mpr h₂))
  have hp := List.all_eq_true.mp (List.all_eq_true.mp hsig_ne s₁ (List.mem_range.mpr h₁)) s₂ (List.mem_range.mpr h₂)
  rw [beq_eq_false_iff_ne.mpr hne, Bool.false_or, bne_iff_ne] at hp
  apply Classical.byContradiction
  intro hno
  have hall_eq : ∀ w ∈ sepWords79, (run79 s₁ w == 0) = (run79 s₂ w == 0) := by
    intro w hw_mem
    have hw79 : ∀ q ∈ w, q = 7 ∨ q = 9 := by
      intro q hq
      have hb := List.all_eq_true.mp (List.all_eq_true.mp hsep_wf w hw_mem) q hq
      simp only [Bool.or_eq_true, beq_iff_eq] at hb; exact hb
    cases b1 : (run79 s₁ w == 0) <;> cases b2 : (run79 s₂ w == 0)
    · rfl
    · exfalso; apply hno; refine ⟨w, hw79, ?_⟩
      simp [beq_eq_false_iff_ne.mp b1, beq_iff_eq.mp b2]
    · exfalso; apply hno; refine ⟨w, hw79, ?_⟩
      simp [beq_iff_eq.mp b1, beq_eq_false_iff_ne.mp b2]
    · rfl
  have hsame : preSig79 s₁ = preSig79 s₂ := by
    rw [← e_s1, ← e_s2]; exact sigMask79_eq_of_indist sepWords79 hall_eq
  exact hp hsame

private theorem step79_pot_spec {s : Nat} (hs : s < 88) :
    step79 s 7 < 88 ∧ step79 s 9 < 88 ∧
    potLen79 (step79 s 7) ≤ potLen79 s + 1 ∧ potLen79 (step79 s 9) ≤ potLen79 s + 1 ∧
    potNine79 (step79 s 7) ≤ potNine79 s ∧ potNine79 (step79 s 9) ≤ potNine79 s + 1 ∧
    potSeven79 (step79 s 7) ≤ potSeven79 s + 1 ∧ potSeven79 (step79 s 9) ≤ potSeven79 s ∧
    potTick79 (step79 s 7) ≤ potTick79 s + 8 ∧ potTick79 (step79 s 9) ≤ potTick79 s + 10 := by
  have hs_ok := List.all_eq_true.mp dfa88_unpack.2.2.2.2.1 s (List.mem_range.mpr hs)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs_ok
  rcases hs_ok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨a1,a2⟩,a3⟩,a4⟩,a5⟩,a6⟩,a7⟩,a8⟩,a9⟩,a10⟩
  exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩

private theorem run79_pot_bounds : ∀ (qs : List Nat), (∀ q ∈ qs, q = 7 ∨ q = 9) →
    ∀ {s : Nat}, s < 88 →
      run79 s qs < 88 ∧
      potLen79 (run79 s qs) ≤ potLen79 s + qs.length ∧
      potNine79 (run79 s qs) ≤ potNine79 s + qs.count 9 ∧
      potSeven79 (run79 s qs) ≤ potSeven79 s + qs.count 7 ∧
      potTick79 (run79 s qs) ≤ potTick79 s + (blocks qs).length
  | [], _, s, hs => ⟨hs, by simp [run79], by simp [run79], by simp [run79], by simp [run79, blocks]⟩
  | q :: qs, h79, s, hs => by
    have hq : q = 7 ∨ q = 9 := h79 q (by simp)
    have hrest : ∀ r ∈ qs, r = 7 ∨ r = 9 := fun r hr => h79 r (by simp [hr])
    obtain ⟨lt7, lt9, l7, l9, n7, n9, v7, v9, t7, t9⟩ := step79_pot_spec hs
    rcases hq with rfl | rfl
    · obtain ⟨r_lt, rl, rn, rv, rt⟩ := run79_pot_bounds qs hrest lt7
      have hb : (blocks (7 :: qs)).length = 8 + (blocks qs).length := by
        simp [blocks, pulse]
        omega
      have hc9 : (7 :: qs).count 9 = qs.count 9 := by simp
      have hc7 : (7 :: qs).count 7 = qs.count 7 + 1 := by simp
      simp only [run79]
      exact ⟨r_lt, by simp; omega, by rw [hc9]; omega, by rw [hc7]; omega, by rw [hb]; omega⟩
    · obtain ⟨r_lt, rl, rn, rv, rt⟩ := run79_pot_bounds qs hrest lt9
      have hb : (blocks (9 :: qs)).length = 10 + (blocks qs).length := by
        simp [blocks, pulse]
        omega
      have hc9 : (9 :: qs).count 9 = qs.count 9 + 1 := by simp
      have hc7 : (9 :: qs).count 7 = qs.count 7 := by simp
      simp only [run79]
      exact ⟨r_lt, by simp; omega, by rw [hc9]; omega, by rw [hc7]; omega, by rw [hb]; omega⟩

/-- **Sharp structural lower bounds on every `{7, 9}` reset:**
every `{7, 9}` word carrying `F` into `E` has at least `10` gaps, at least `94` ticks,
at least `4` nine-gaps, and at least `2` seven-gaps. -/
theorem reset79_sharp_bounds {qs : List Nat} (h79 : ∀ q ∈ qs, q = 7 ∨ q = 9)
    (hres : Sub (applyWord 12 (blocks qs) F) E) :
    10 ≤ qs.length ∧ 94 ≤ (blocks qs).length ∧ 4 ≤ qs.count 9 ∧ 2 ≤ qs.count 7 := by
  have hr0 := (reset79_iff_dfa h79).mp hres
  obtain ⟨_, hl, hn, hv, ht⟩ := run79_pot_bounds qs h79 (by decide : 1 < 88)
  rw [hr0] at hl hn hv ht
  have hp : potLen79 1 = 0 ∧ potLen79 0 = 10 ∧ potNine79 1 = 0 ∧ potNine79 0 = 4 ∧
            potSeven79 1 = 0 ∧ potSeven79 0 = 2 ∧ potTick79 1 = 0 ∧ potTick79 0 = 94 := by decide
  omega

private theorem mem_words79_of_len : ∀ (qs : List Nat),
    (∀ q ∈ qs, q = 7 ∨ q = 9) → qs ∈ words79_reset qs.length
  | [], _ => by simp [words79_reset]
  | q :: qs, h79 => by
    have hq : q = 7 ∨ q = 9 := h79 q (by simp)
    have ih := mem_words79_of_len qs (fun r hr => h79 r (List.mem_cons_of_mem q hr))
    simp only [List.length_cons, words79_reset, List.mem_append, List.mem_map]
    rcases hq with rfl | rfl
    · exact Or.inl ⟨qs, ih, rfl⟩
    · exact Or.inr ⟨qs, ih, rfl⟩

/-- **Uniqueness of `motif` by gap count:** `motif` is the unique `{7, 9}` reset of length `≤ 10`. -/
theorem motif_unique_shortest_gaps {qs : List Nat} (h79 : ∀ q ∈ qs, q = 7 ∨ q = 9)
    (hres : Sub (applyWord 12 (blocks qs) F) E) (hlen : qs.length ≤ 10) :
    qs = motif := by
  have hge := (reset79_sharp_bounds h79 hres).1
  have heq10 : qs.length = 10 := by omega
  have hmem : qs ∈ words79_reset 10 := heq10 ▸ mem_words79_of_len qs h79
  have hr0 : (run79 1 qs == 0) = true := beq_iff_eq.mpr ((reset79_iff_dfa h79).mp hres)
  have hu := List.all_eq_true.mp motif_unique10_ok_true qs hmem
  rw [hr0] at hu
  simpa using hu

private theorem blocks79_length_eq : ∀ (qs : List Nat),
    (∀ q ∈ qs, q = 7 ∨ q = 9) → (blocks qs).length = 8 * qs.length + 2 * qs.count 9
  | [], _ => rfl
  | q :: qs, h79 => by
    have hq : q = 7 ∨ q = 9 := h79 q (by simp)
    have ih := blocks79_length_eq qs (fun r hr => h79 r (List.mem_cons_of_mem q hr))
    rcases hq with rfl | rfl
    · have hb : (blocks (7 :: qs)).length = 8 + (blocks qs).length := by simp [blocks, pulse]; omega
      have hc : (7 :: qs).count 9 = qs.count 9 := by simp
      rw [hb, ih, hc, List.length_cons]; omega
    · have hb : (blocks (9 :: qs)).length = 10 + (blocks qs).length := by simp [blocks, pulse]; omega
      have hc : (9 :: qs).count 9 = qs.count 9 + 1 := by simp
      rw [hb, ih, hc, List.length_cons]; omega

/-- **Uniqueness of `motif` by tick count:** `motif` is the unique `{7, 9}` reset of tick length `≤ 94`. -/
theorem motif_unique_shortest_ticks {qs : List Nat} (h79 : ∀ q ∈ qs, q = 7 ∨ q = 9)
    (hres : Sub (applyWord 12 (blocks qs) F) E) (hticks : (blocks qs).length ≤ 94) :
    qs = motif := by
  have h9 := (reset79_sharp_bounds h79 hres).2.2.1
  have hbl := blocks79_length_eq qs h79
  have hlen10 : qs.length ≤ 10 := by omega
  exact motif_unique_shortest_gaps h79 hres hlen10

private theorem run79_append : ∀ (u v : List Nat) (s : Nat),
    run79 s (u ++ v) = run79 (run79 s u) v
  | [], _, _ => rfl
  | q :: u, v, s => run79_append u v (step79 s q)

private theorem run79_zero_sink : ∀ (u : List Nat), (∀ q ∈ u, q = 7 ∨ q = 9) → run79 0 u = 0
  | [], _ => rfl
  | q :: u, h79 => by
    have hq : q = 7 ∨ q = 9 := h79 q (by simp)
    have hs0 : step79 0 q = 0 := by rcases hq with rfl | rfl <;> decide
    simp only [run79, hs0]
    exact run79_zero_sink u (fun r hr => h79 r (by simp [hr]))

def iterRun79 (qs : List Nat) : Nat → Nat → Nat
  | 0, s => s
  | k + 1, s => iterRun79 qs k (run79 s qs)

private theorem iterRun79_add (qs : List Nat) : ∀ (a b s : Nat),
    iterRun79 qs (a + b) s = iterRun79 qs b (iterRun79 qs a s)
  | 0, _, _ => by simp [iterRun79]
  | a + 1, b, s => by rw [Nat.succ_add]; exact iterRun79_add qs a b (run79 s qs)

private theorem iterRun79_eq_replicate (qs : List Nat) : ∀ (k s : Nat),
    iterRun79 qs k s = run79 s ((List.replicate k qs).flatten)
  | 0, _ => rfl
  | k + 1, s => by
    simp only [iterRun79, List.replicate_succ, List.flatten_cons, run79_append]
    exact iterRun79_eq_replicate qs k (run79 s qs)

private theorem iterW_blocks_eq_replicate (qs : List Nat) : ∀ (k A : Nat),
    iterW 12 (blocks qs) k A = applyWord 12 (blocks ((List.replicate k qs).flatten)) A
  | 0, _ => rfl
  | k + 1, A => by
    simp only [iterW, List.replicate_succ, List.flatten_cons, blocks, List.flatMap_append, apply_append]
    exact iterW_blocks_eq_replicate qs k _

private theorem replicate_mem79 {qs : List Nat} (h79 : ∀ q ∈ qs, q = 7 ∨ q = 9) :
    ∀ k q, q ∈ (List.replicate k qs).flatten → q = 7 ∨ q = 9
  | 0, _, hm => by simp at hm
  | k + 1, q, hm => by
    simp only [List.replicate_succ, List.flatten_cons, List.mem_append] at hm
    rcases hm with h1 | h2
    · exact h79 q h1
    · exact replicate_mem79 h79 k q h2

private theorem collision88 (a : Nat → Nat) (h : ∀ t, a t < 88) :
    ∃ i j, i < j ∧ j ≤ 88 ∧ a i = a j := by
  apply Classical.byContradiction
  intro hn
  have nd := Rule30Jen.nodup_map_of_inj a (List.nodup_range (n := 89)) (by
    intro i hi j hj e
    simp only [List.mem_range] at hi hj
    rcases Nat.lt_trichotomy i j with lt | eq | gt
    · exact (hn ⟨i, j, lt, by omega, e⟩).elim
    · exact eq
    · exact (hn ⟨j, i, gt, by omega, e.symm⟩).elim)
  have size := Rule30Jen.length_le_of_subset (l₂ := List.range 88) nd (by
    intro x hx
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (h t))
  simp at size

/-- **Decidable periodic `{7, 9}` reset theorem (`k ≤ 88`):**
some iterate of `blocks qs` resets `F` into `E` iff 88 repetitions reach state `0`. -/
theorem periodic_reset79_iff_pow88 {qs : List Nat} (h79 : ∀ q ∈ qs, q = 7 ∨ q = 9) :
    (∃ k, Sub (iterW 12 (blocks qs) k F) E) ↔
    run79 1 ((List.replicate 88 qs).flatten) = 0 := by
  have hiter_lt : ∀ k, iterRun79 qs k 1 < 88 := by
    intro k
    rw [iterRun79_eq_replicate]
    exact (run79_pot_bounds _ (replicate_mem79 h79 k) (by decide : 1 < 88)).1
  have hiter_zero_up : ∀ {a b}, a ≤ b → iterRun79 qs a 1 = 0 → iterRun79 qs b 1 = 0 := by
    intro a b hab ha
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [iterRun79_add, ha, iterRun79_eq_replicate]
    exact run79_zero_sink _ (replicate_mem79 h79 d)
  constructor
  · rintro ⟨k, hk⟩
    rw [iterW_blocks_eq_replicate, reset79_iff_dfa (replicate_mem79 h79 k), ← iterRun79_eq_replicate] at hk
    rw [← iterRun79_eq_replicate]
    obtain ⟨i, j, hij, hj88, heq⟩ := collision88 (fun t => iterRun79 qs t 1) hiter_lt
    -- Strong descent on `n`: for all `m ≤ n`, `iterRun79 qs m 1 = 0 → iterRun79 qs 88 1 = 0`!
    have hdesc : ∀ n m, m ≤ n → iterRun79 qs m 1 = 0 → iterRun79 qs 88 1 = 0 := by
      intro n
      induction n with
      | zero =>
        intro m hm hz
        have : m = 0 := by omega
        subst this
        exact hiter_zero_up (by decide) hz
      | succ n ih =>
        intro m hm hz
        by_cases hm88 : m ≤ 88
        · exact hiter_zero_up hm88 hz
        · have hsplit1 : m = j + (m - j) := by omega
          have hsplit2 : m - (j - i) = i + (m - j) := by omega
          have hred : iterRun79 qs (m - (j - i)) 1 = 0 := by
            rw [hsplit2, iterRun79_add, heq, ← iterRun79_add, ← hsplit1]
            exact hz
          exact ih (m - (j - i)) (by omega) hred
    exact hdesc k k (Nat.le_refl k) hk
  · intro h88
    refine ⟨88, ?_⟩
    rw [iterW_blocks_eq_replicate, reset79_iff_dfa (replicate_mem79 h79 88)]
    exact h88

theorem excludes_of_dfa79_pow88 {qs : List Nat} (hne : qs ≠ [])
    (h79 : ∀ q ∈ qs, q = 7 ∨ q = 9)
    (hacc : run79 1 ((List.replicate 88 qs).flatten) = 0) :
    ¬ EventuallyWord (blocks qs) := by
  have hs : ∀ q ∈ qs, Safe q := by
    intro q hq; rcases h79 q hq with rfl | rfl; exact Or.inl rfl; exact Or.inr (by decide)
  obtain ⟨k, hk⟩ := (periodic_reset79_iff_pow88 h79).mpr hacc
  exact excludes_of_iterate qs hs hne k hk

private theorem run79_rep7_stab {s : Nat} (hs : s < 88) :
    ∀ m, 7 ≤ m → run79 s (List.replicate m 7) = run79 s (List.replicate 7 7) := by
  have hstab := dfa88_unpack.2.2.2.2.2.1
  have hrep_nat : ∀ (n x : Nat), List.replicate (n + 1) x = List.replicate n x ++ [x] := by
    intro n x; induction n with
    | zero => rfl
    | succ n ihn => simp only [List.replicate_succ, List.cons_append]; exact congrArg (x :: ·) ihn
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero => rfl
  | succ d ih =>
    have hrep : List.replicate (7 + (d + 1)) 7 = List.replicate (7 + d) 7 ++ [7] := by
      rw [← Nat.add_assoc]; exact hrep_nat (7 + d) 7
    rw [hrep, run79_append, ih]
    have h8 : List.replicate 7 7 ++ [7] = List.replicate 8 7 := rfl
    rw [← run79_append, h8]
    have hs_eq := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hstab s (List.mem_range.mpr hs)) |>.1
    exact beq_iff_eq.mp hs_eq

private theorem run79_congr_word {u v : List Nat}
    (h : ∀ s, s < 88 → run79 s u = run79 s v) (hu79 : ∀ q ∈ u, q = 7 ∨ q = 9) :
    ∀ (k : Nat) {s : Nat}, s < 88 →
      run79 s ((List.replicate k u).flatten) = run79 s ((List.replicate k v).flatten)
  | 0, _, _ => rfl
  | k + 1, s, hs => by
    simp only [List.replicate_succ, List.flatten_cons, run79_append]
    have h1 := h s hs
    have hs_u : run79 s u < 88 := (run79_pot_bounds u hu79 hs).1
    rw [← h1]
    exact run79_congr_word h hu79 k hs_u

/-- **Sharp 4-nines infinite exclusion family (`∀ m : Nat`):**
`[9, 9, 7, 9, 9] ++ List.replicate m 7` has only `4` nine-gaps (attaining the sharp
minimum `4 ≤ qs.count 9`) and is excluded as an eventual center clock for every `m`. -/
theorem excludes_four_nines_family (m : Nat) :
    ¬ EventuallyWord (blocks ([9, 9, 7, 9, 9] ++ List.replicate m 7)) := by
  let w := [9, 9, 7, 9, 9] ++ List.replicate m 7
  have hw_ne : w ≠ [] := by simp [w]
  have hw79 : ∀ q ∈ w, q = 7 ∨ q = 9 := by
    intro q hq
    rcases List.mem_append.mp hq with h1 | h2
    · simp at h1; omega
    · exact Or.inl (List.eq_of_mem_replicate h2)
  have hs : ∀ q ∈ w, Safe q := by
    intro q hq; rcases hw79 q hq with rfl | rfl; exact Or.inl rfl; exact Or.inr (by decide)
  have hbase := dfa88_unpack.2.2.2.2.2.2
  have h4_zero : run79 1 ((List.replicate 4 w).flatten) = 0 := by
    by_cases hm7 : m < 8
    · have hc := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hbase m (List.mem_range.mpr hm7)) |>.1
      exact beq_iff_eq.mp hc
    · have h7 := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hbase 7 (List.mem_range.mpr (by decide))) |>.1
      have hcongr : ∀ s, s < 88 → run79 s w = run79 s ([9, 9, 7, 9, 9] ++ List.replicate 7 7) := by
        intro s hs_lt
        simp only [w, run79_append]
        have hs_mid : run79 s [9, 9, 7, 9, 9] < 88 :=
          (run79_pot_bounds [9, 9, 7, 9, 9] (by decide) hs_lt).1
        exact run79_rep7_stab hs_mid m (by omega)
      rw [run79_congr_word hcongr hw79 4 (by decide : 1 < 88)]
      exact beq_iff_eq.mp h7
  have hres : Sub (iterW 12 (blocks w) 4 F) E := by
    rw [iterW_blocks_eq_replicate, reset79_iff_dfa (replicate_mem79 hw79 4)]
    exact h4_zero
  exact excludes_of_iterate w hs hw_ne 4 hres

/-- **Sharp 2-sevens infinite exclusion family (`∀ m : Nat`):**
`[9, 9, 9, 9, 7, 9, 9, 9, 9, 7] ++ List.replicate m 9` has only `2` seven-gaps
(attaining the sharp minimum `2 ≤ qs.count 7`) and is excluded for every `m`. -/
theorem excludes_two_sevens_family (m : Nat) :
    ¬ EventuallyWord (blocks ([9, 9, 9, 9, 7, 9, 9, 9, 9, 7] ++ List.replicate m 9)) := by
  let pfx := [9, 9, 9, 9, 7, 9, 9, 9, 9, 7]
  let w := pfx ++ List.replicate m 9
  have hw_ne : w ≠ [] := by simp [w, pfx]
  have hw79 : ∀ q ∈ w, q = 7 ∨ q = 9 := by
    intro q hq
    rcases List.mem_append.mp hq with h1 | h2
    · simp [pfx] at h1; omega
    · exact Or.inr (List.eq_of_mem_replicate h2)
  have hs : ∀ q ∈ w, Safe q := by
    intro q hq; rcases hw79 q hq with rfl | rfl; exact Or.inl rfl; exact Or.inr (by decide)
  have hstab := dfa88_unpack.2.2.2.2.2.1
  have hbase := dfa88_unpack.2.2.2.2.2.2
  have hrep_nat : ∀ (n x : Nat), List.replicate (n + 1) x = List.replicate n x ++ [x] := by
    intro n x; induction n with
    | zero => rfl
    | succ n ihn => simp only [List.replicate_succ, List.cons_append]; exact congrArg (x :: ·) ihn
  have hm_unif : ∃ m', m' < 8 ∧ ∀ s, s < 88 → run79 s (List.replicate m 9) = run79 s (List.replicate m' 9) := by
    clear hs hw79 hw_ne w pfx hbase
    induction m with
    | zero => exact ⟨0, by decide, fun _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨m', hm'8, heq⟩ := ih
      by_cases hlt7 : m' < 7
      · refine ⟨m' + 1, by omega, fun s hs_lt => ?_⟩
        rw [hrep_nat k 9, run79_append, heq s hs_lt, ← run79_append, ← hrep_nat m' 9]
      · have hm'7 : m' = 7 := by omega
        subst hm'7
        refine ⟨6, by decide, fun s hs_lt => ?_⟩
        rw [hrep_nat k 9, run79_append, heq s hs_lt, ← run79_append, ← hrep_nat 7 9]
        have hs_eq := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hstab s (List.mem_range.mpr hs_lt)) |>.2
        exact beq_iff_eq.mp hs_eq
  obtain ⟨m', hm'8, hm'_eq⟩ := hm_unif
  have h8_zero : run79 1 ((List.replicate 8 w).flatten) = 0 := by
    have hc := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hbase m' (List.mem_range.mpr hm'8)) |>.2
    have hcongr : ∀ s, s < 88 → run79 s w = run79 s (pfx ++ List.replicate m' 9) := by
      intro s hs_lt
      simp only [w, run79_append]
      have hs_mid : run79 s pfx < 88 :=
        (run79_pot_bounds pfx (by decide) hs_lt).1
      exact hm'_eq (run79 s pfx) hs_mid
    rw [run79_congr_word hcongr hw79 8 (by decide : 1 < 88)]
    exact beq_iff_eq.mp hc
  have hres : Sub (iterW 12 (blocks w) 8 F) E := by
    rw [iterW_blocks_eq_replicate, reset79_iff_dfa (replicate_mem79 hw79 8)]
    exact h8_zero
  exact excludes_of_iterate w hs hw_ne 8 hres

end Ruliology.CellularAutomata.Rule30SevenNineReset
