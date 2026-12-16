module

public import Ruliology.CellularAutomata.Rule30Ether

/-!
# Open eastern half-space capture and plateau-dichotomy certificate engines

General rank-certificate and plateau-dichotomy checkers for open eastern Rule 30 half-spaces
driven by a periodic column-`0` word `word : List Bool`. No initial mask or finite-support
hypothesis on the eastern tape `E : Nat → Bool` is required.

* `runEastBlocks_eq_drv`: ties block-wise eastern evolution `runEastBlocks word n E` directly to
  `Rule30Ether.drv` driven by the periodic wall `periodicWall word`.
* `block_cone_sound`: proves that for every open east tape `E : Nat → Bool`, the next `width`-bit
  packed prefix and block OR-mask `orMaskInf word E` depend only on the `width + word.length`
  initial bits of `E`, matching the finite-state cone map `runCone word width`.
* `CaptureCert.checked_ranges` and `CaptureCert.capture`: any complete bounded-rank capture
  certificate forces `orMaskInf c.word (runEastBlocks c.word n E) ∈ c.alphabet` for every open
  east tape `E` and every block index `n ≥ c.bound`.
* `PlateauCert.checked_ranges` and `PlateauCert.dichotomy`: any complete non-increasing-rank
  plateau certificate forces every open east orbit to either eventually stay inside `c.alphabet`
  forever or eventually have a 2-periodic block OR-mask sequence (the OR-mask of block `j + 2`
  equals that of block `j`).
* `capture_0110`, `capture_011000`: two complete capture certificates. With wall word `0110` and
  width `4`, the block OR-mask lies in `[6, 7, 15]` from block `2` on, for every open east tape;
  with wall word `011000` and width `2`, it lies in `[55, 63]`. `first_block_0110` and
  `first_block_011000` show that the excluded masks (`14`; `6`, `38`, `54`, `62`) do occur at
  block `0`, so neither alphabet holds trivially.

**Relation to the catalog.** Like `Rule30StratifiedStripCertificates.StratifiedCert`, these
checkers follow the strip east of a column driven by a repeating word, with a rank that cannot
increase. Here the driven column is given as the wall word and every eastern tape
`E : Nat → Bool` is allowed; the rank of each packed prefix state is stored in one number
(`levels`, `ranks`) and each state is checked against all `2 ^ word.length` exterior extensions of
its cone; and the conclusion bounds the block OR-mask `orMaskInf`, the bits `c || E 0` that enter
the Rule 30 update of column `0`, instead of excluding an eventual period of the column.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30OpenEastCapture

open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Ether (drv)

/-- Periodic column-`0` driver repeating `word` (`false` if `word` is empty). -/
def periodicWall (word : List Bool) (t : Nat) : Bool :=
  if word.length = 0 then false else word.getD (t % word.length) false

/-- One Rule 30 step on an open eastern tape `E : Nat → Bool` with column-`0` wall bit `c`. -/
def eastStep (c : Bool) (E : Nat → Bool) : Nat → Bool
  | 0 => rule c (E 0) (E 1)
  | p + 1 => rule (E p) (E (p + 1)) (E (p + 2))

/-- Advance an open eastern tape `E` through a finite wall word `word`. -/
def runEastInf : List Bool → (Nat → Bool) → (Nat → Bool)
  | [], E => E
  | c :: cs, E => runEastInf cs (eastStep c E)

/-- Iterate `runEastInf word` for `n` full blocks. -/
def runEastBlocks (word : List Bool) : Nat → (Nat → Bool) → (Nat → Bool)
  | 0, E => E
  | n + 1, E => runEastInf word (runEastBlocks word n E)

/-- Bit-packed OR-mask `(c || E 0)` along a single block `word`. -/
def orMaskInf : List Bool → (Nat → Bool) → Nat
  | [], _ => 0
  | c :: cs, E => (c || E 0).toNat + 2 * orMaskInf cs (eastStep c E)

/-- Pack the first `width` bits `E 0, ..., E (width - 1)` into a natural number `< 2 ^ width`. -/
def packBits : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | width + 1, E => (E 0).toNat + 2 * packBits width (fun k => E (k + 1))

/-- Finite-cone one-step bit-parallel update on packed eastern prefixes. -/
def stepBits (c : Bool) (s : Nat) : Nat :=
  ((s <<< 1) ||| c.toNat) ^^^ (s ||| (s >>> 1))

/-- Auxiliary finite-cone runner returning `(finalState, orMask)`. -/
def runConeAux : List Bool → Nat → Nat × Nat
  | [], s => (s, 0)
  | c :: cs, s =>
    let res := runConeAux cs (stepBits c s)
    (res.1, (c || s.testBit 0).toNat + 2 * res.2)

/-- Finite-cone block transition truncated to `width` low bits, paired with its OR-mask. -/
def runCone (word : List Bool) (width s : Nat) : Nat × Nat :=
  let res := runConeAux word s
  (res.1 % 2 ^ width, res.2)

/-- Embed an open eastern tape `E` into `Rule30Ether.drv`'s 1-indexed right half. -/
def eastToDrvInit (E : Nat → Bool) : Nat → Bool
  | 0 => false
  | k + 1 => E k

theorem packBits_lt : ∀ (width : Nat) (E : Nat → Bool), packBits width E < 2 ^ width
  | 0, _ => by simp [packBits]
  | width + 1, E => by
    have ih := packBits_lt width (fun k => E (k + 1))
    have hb : (E 0).toNat ≤ 1 := by cases E 0 <;> decide
    rw [packBits, Nat.pow_succ]
    omega

private theorem testBit_packBits : ∀ (width : Nat) (E : Nat → Bool) (k : Nat),
    (packBits width E).testBit k = (if k < width then E k else false)
  | 0, _, k => by simp [packBits]
  | width + 1, E, k => by
    cases k with
    | zero =>
      simp only [packBits, Nat.testBit_zero, Nat.zero_lt_succ, ↓reduceIte]
      cases E 0 <;> simp
    | succ k' =>
      have hdiv : ((E 0).toNat + 2 * packBits width (fun j => E (j + 1))) / 2 =
          packBits width (fun j => E (j + 1)) := by
        cases E 0 <;> simp <;> omega
      rw [packBits, Nat.testBit_succ, hdiv, testBit_packBits width (fun j => E (j + 1)) k']
      by_cases hk : k' < width
      · simp [hk, show k' + 1 < width + 1 by omega]
      · simp [hk, show ¬(k' + 1 < width + 1) by omega]

private theorem packBits_split : ∀ (a b : Nat) (E : Nat → Bool),
    packBits (a + b) E = packBits a E + 2 ^ a * packBits b (fun k => E (a + k))
  | 0, b, E => by simp [packBits]
  | a + 1, b, E => by
    rw [show a + 1 + b = (a + b) + 1 by omega, packBits, packBits,
        packBits_split a b (fun k => E (k + 1)), Nat.pow_succ]
    have hshift : (fun k => E (a + k + 1)) = (fun k => E (a + 1 + k)) := by
      funext k; congr 1; omega
    rw [← hshift]
    have hmul : 2 * (packBits a (fun k => E (k + 1)) + 2 ^ a * packBits b (fun k => E (a + k + 1))) =
        2 * packBits a (fun k => E (k + 1)) + 2 ^ a * 2 * packBits b (fun k => E (a + k + 1)) := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ a)]
    omega

private theorem testBit_stepBits (c : Bool) (s k : Nat) :
    (stepBits c s).testBit k =
      rule (if k = 0 then c else s.testBit (k - 1)) (s.testBit k) (s.testBit (k + 1)) := by
  unfold stepBits rule
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or,
      Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_bool_toNat]
  cases k with
  | zero => simp
  | succ k' =>
    have h1 : 1 ≤ k' + 1 := by omega
    simp [h1, Nat.add_comm]

private theorem agree_packBits_stepBits (m : Nat) (c : Bool) (E : Nat → Bool) (s : Nat)
    (h : ∀ k < m + 1, s.testBit k = E k) :
    ∀ k < m, (stepBits c s).testBit k = eastStep c E k := by
  intro k hk
  rw [testBit_stepBits]
  cases k with
  | zero =>
    simp only [↓reduceIte, eastStep]
    rw [h 0 (by omega), h 1 (by omega)]
  | succ k' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, eastStep]
    rw [h k' (by omega), h (k' + 1) (by omega), h (k' + 2) (by omega)]

private theorem runConeAux_sound : ∀ (word : List Bool) (width : Nat) (E : Nat → Bool) (s : Nat),
    (∀ k < width + word.length, s.testBit k = E k) →
    (∀ k < width, (runConeAux word s).1.testBit k = runEastInf word E k) ∧
    (runConeAux word s).2 = orMaskInf word E
  | [], width, E, s, h => by
    simp only [runConeAux, runEastInf, orMaskInf, List.length_nil, Nat.add_zero] at h ⊢
    exact ⟨h, trivial⟩
  | c :: cs, width, E, s, h => by
    simp only [List.length_cons] at h
    have hstep := agree_packBits_stepBits (width + cs.length) c E s (by intro k hk; exact h k (by omega))
    have ih := runConeAux_sound cs width (eastStep c E) (stepBits c s) hstep
    have h0 : s.testBit 0 = E 0 := h 0 (by omega)
    simp only [runConeAux, runEastInf, orMaskInf, h0]
    exact ⟨ih.1, by rw [ih.2]⟩

/-- **Finite-cone soundness:** For every open east tape `E : Nat → Bool`, the next `width`-bit
packed prefix and block OR-mask depend only on `packBits (width + word.length) E`, matching
`runCone word width (packBits width E + 2 ^ width * hi)`. -/
theorem block_cone_sound (word : List Bool) (width : Nat) (E : Nat → Bool) :
    runCone word width (packBits width E + 2 ^ width * packBits word.length (fun k => E (width + k))) =
      (packBits width (runEastInf word E), orMaskInf word E) := by
  rw [← packBits_split width word.length E]
  have hinit : ∀ k < width + word.length, (packBits (width + word.length) E).testBit k = E k := by
    intro k hk
    rw [testBit_packBits, ite_eq_left hk]
  have ⟨hbits, hmask⟩ := runConeAux_sound word width E (packBits (width + word.length) E) hinit
  unfold runCone
  refine Prod.ext ?_ hmask
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_mod_two_pow, testBit_packBits]
  by_cases hk : k < width
  · simp [hk, hbits k hk]
  · simp [hk]

/-- Universal cone-check lifting: if `P` holds on every `2 ^ word.length` extension of `packBits width E`,
then `P` holds on `(packBits width (runEastInf word E), orMaskInf word E)`. -/
theorem block_cone_sound_forall (word : List Bool) (width : Nat) (E : Nat → Bool)
    (P : Nat × Nat → Bool)
    (h : ∀ hi < 2 ^ word.length, P (runCone word width (packBits width E + 2 ^ width * hi)) = true) :
    P (packBits width (runEastInf word E), orMaskInf word E) = true := by
  rw [← block_cone_sound word width E]
  exact h _ (packBits_lt word.length _)

private theorem drv_shift_step (wall : Nat → Bool) (E : Nat → Bool) :
    ∀ t p : Nat,
      drv (fun k => wall (k + 1)) (eastToDrvInit (eastStep (wall 0) E)) t (p + 1) =
        drv wall (eastToDrvInit E) (t + 1) (p + 1)
  | 0, p => by
    cases p with
    | zero =>
      simp only [drv, eastToDrvInit, eastStep]
      rfl
    | succ p' =>
      simp only [drv, eastToDrvInit, eastStep]
      rfl
  | t + 1, p => by
    cases p with
    | zero =>
      change rule (drv (fun k => wall (k + 1)) (eastToDrvInit (eastStep (wall 0) E)) t 0)
        (drv (fun k => wall (k + 1)) (eastToDrvInit (eastStep (wall 0) E)) t 1)
        (drv (fun k => wall (k + 1)) (eastToDrvInit (eastStep (wall 0) E)) t 2) =
        rule (drv wall (eastToDrvInit E) (t + 1) 0)
          (drv wall (eastToDrvInit E) (t + 1) 1)
          (drv wall (eastToDrvInit E) (t + 1) 2)
      rw [Rule30Ether.drv_col0, Rule30Ether.drv_col0,
          drv_shift_step wall E t 0, drv_shift_step wall E t 1]
    | succ p' =>
      change rule (drv (fun k => wall (k + 1)) (eastToDrvInit (eastStep (wall 0) E)) t (p' + 1))
        (drv (fun k => wall (k + 1)) (eastToDrvInit (eastStep (wall 0) E)) t (p' + 2))
        (drv (fun k => wall (k + 1)) (eastToDrvInit (eastStep (wall 0) E)) t (p' + 3)) =
        rule (drv wall (eastToDrvInit E) (t + 1) (p' + 1))
          (drv wall (eastToDrvInit E) (t + 1) (p' + 2))
          (drv wall (eastToDrvInit E) (t + 1) (p' + 3))
      rw [drv_shift_step wall E t p', drv_shift_step wall E t (p' + 1),
          drv_shift_step wall E t (p' + 2)]

private theorem runEastInf_eq_drv : ∀ (word : List Bool) (wall : Nat → Bool) (E : Nat → Bool) (p : Nat),
    (∀ i < word.length, wall i = word.getD i false) →
    runEastInf word E p = drv wall (eastToDrvInit E) word.length (p + 1)
  | [], wall, E, p, _ => by simp [runEastInf, drv, eastToDrvInit]
  | c :: cs, wall, E, p, hw => by
    have hc : wall 0 = c := by simpa using hw 0 (by simp)
    have hcs : ∀ i < cs.length, wall (i + 1) = cs.getD i false := fun i hi => by
      have := hw (i + 1) (by simp; omega)
      simpa using this
    rw [runEastInf, ← hc, runEastInf_eq_drv cs (fun k => wall (k + 1)) (eastStep (wall 0) E) p hcs,
        drv_shift_step]
    rfl

private theorem drv_add_time (wall : Nat → Bool) (R : Nat → Bool) (a : Nat) :
    ∀ b p : Nat,
      drv (fun k => wall (a + k)) (fun q => drv wall R a q) b p = drv wall R (a + b) p
  | 0, p => by
    cases p with
    | zero => simp [drv, Rule30Ether.drv_col0]
    | succ p' => simp [drv]
  | b + 1, p => by
    cases p with
    | zero => simp [drv, Nat.add_assoc]
    | succ p' =>
      rw [show a + (b + 1) = (a + b) + 1 by omega]
      simp only [drv]
      rw [drv_add_time wall R a b p', drv_add_time wall R a b (p' + 1),
          drv_add_time wall R a b (p' + 2)]

private theorem drv_eq_of_pos_init (wall : Nat → Bool) (R₁ R₂ : Nat → Bool)
    (h : ∀ k, R₁ (k + 1) = R₂ (k + 1)) :
    ∀ t p : Nat, drv wall R₁ t p = drv wall R₂ t p
  | 0, 0 => by simp [drv]
  | 0, p + 1 => by simp [drv, h p]
  | t + 1, 0 => by simp [drv]
  | t + 1, p + 1 => by
    simp only [drv]
    rw [drv_eq_of_pos_init wall R₁ R₂ h t p,
        drv_eq_of_pos_init wall R₁ R₂ h t (p + 1),
        drv_eq_of_pos_init wall R₁ R₂ h t (p + 2)]

/-- **Bridge to `Rule30Ether.drv`:** For every nonempty wall word `word`, every block index `n`,
every open east tape `E`, and every column `p`, `runEastBlocks word n E p` equals column `p + 1`
of `Rule30Ether.drv (periodicWall word) (eastToDrvInit E) (n * word.length)`. -/
theorem runEastBlocks_eq_drv (word : List Bool) (hne : 0 < word.length) (E : Nat → Bool) :
    ∀ n p : Nat,
      runEastBlocks word n E p = drv (periodicWall word) (eastToDrvInit E) (n * word.length) (p + 1)
  | 0, p => by simp [runEastBlocks, drv, eastToDrvInit]
  | n + 1, p => by
    have hwall : ∀ i < word.length, periodicWall word (n * word.length + i) = word.getD i false := by
      intro i hi
      unfold periodicWall
      have hne0 : word.length ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]
      have hmod : (n * word.length + i) % word.length = i := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
      rw [hmod]
    rw [runEastBlocks, runEastInf_eq_drv word (fun i => periodicWall word (n * word.length + i)) _ p hwall]
    have hinit : ∀ k, eastToDrvInit (runEastBlocks word n E) (k + 1) =
        drv (periodicWall word) (eastToDrvInit E) (n * word.length) (k + 1) := fun k => by
      simp only [eastToDrvInit]
      exact runEastBlocks_eq_drv word hne E n k
    rw [drv_eq_of_pos_init _ _ _ hinit, drv_add_time]
    congr 1
    rw [Nat.succ_mul]

/-! ## Section 1: Bounded-Rank Open-East Capture Engine -/

/-- Bounded-rank certificate forcing `orMaskInf word` into `alphabet` within `bound` blocks. -/
structure CaptureCert where
  word : List Bool
  width : Nat
  bound : Nat
  levels : Nat
  alphabet : List Nat

namespace CaptureCert

/-- 3-bit level of state `s` packed in `c.levels`. -/
def level (c : CaptureCert) (s : Nat) : Nat := (c.levels >>> (3 * s)) % 8

/-- Edge check: level-`0` states stay at level `0` and emit `c.alphabet`; higher levels drop strictly. -/
def edgeOK (c : CaptureCert) (s : Nat) (out : Nat × Nat) : Bool :=
  if level c s = 0 then decide (level c out.1 = 0) && c.alphabet.contains out.2
  else decide (level c out.1 < level c s)

/-- Row check across all `2 ^ c.word.length` exterior extensions of `s`. -/
def rowOK (c : CaptureCert) (s : Nat) : Bool :=
  decide (level c s ≤ c.bound) &&
    (List.range (2 ^ c.word.length)).all
      (fun h => edgeOK c s (runCone c.word c.width (s + 2 ^ c.width * h)))

/-- Page check for `count` consecutive states starting at `start`. -/
def pageOK (c : CaptureCert) (start count : Nat) : Bool :=
  (List.range count).all (fun i => rowOK c (start + i))

/-- Paged coverage lemma: verifying `pages` disjoint blocks of size `count` covers all `s < 2 ^ c.width`. -/
theorem checked_ranges (c : CaptureCert) (pages count : Nat) (positive : 0 < count)
    (cover : 2 ^ c.width = pages * count)
    (checked : ∀ p < pages, pageOK c (count * p) count = true) :
    ∀ s < 2 ^ c.width, rowOK c s = true := by
  intro s fit
  have div : s / count < pages := (Nat.div_lt_iff_lt_mul positive).mpr (by omega)
  have ok := List.all_eq_true.mp (checked (s / count) div) (s % count)
    (List.mem_range.mpr (Nat.mod_lt _ positive))
  rwa [Nat.add_comm, Nat.mod_add_div] at ok

/-- **Open-east capture soundness:** A complete capture certificate forces `orMaskInf c.word` into
`c.alphabet` on every open east tape `E : Nat → Bool` from block `c.bound` onward. -/
theorem capture (c : CaptureCert) (tested : ∀ s < 2 ^ c.width, rowOK c s = true)
    (E : Nat → Bool) (n : Nat) (late : c.bound ≤ n) :
    orMaskInf c.word (runEastBlocks c.word n E) ∈ c.alphabet := by
  have transition (x : Nat → Bool) :
      level c (packBits c.width x) ≤ c.bound ∧
      edgeOK c (packBits c.width x) (packBits c.width (runEastInf c.word x), orMaskInf c.word x) = true := by
    have test := tested _ (packBits_lt c.width x)
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at test
    exact ⟨test.1, block_cone_sound_forall _ _ x _ (fun h fit =>
      List.all_eq_true.mp test.2 h (List.mem_range.mpr fit))⟩
  have bound (k : Nat) :
      level c (packBits c.width (runEastBlocks c.word k E)) ≤ c.bound - k := by
    induction k with
    | zero => exact (transition E).1
    | succ k ih =>
      have move := (transition (runEastBlocks c.word k E)).2
      rw [runEastBlocks]
      unfold edgeOK at move
      split at move
      · rw [Bool.and_eq_true] at move
        have zero : level c (packBits c.width (runEastInf c.word (runEastBlocks c.word k E))) = 0 :=
          of_decide_eq_true move.1
        omega
      · have strict : level c (packBits c.width (runEastInf c.word (runEastBlocks c.word k E))) <
            level c (packBits c.width (runEastBlocks c.word k E)) := of_decide_eq_true move
        omega
  have zero : level c (packBits c.width (runEastBlocks c.word n E)) = 0 := by
    have := bound n; omega
  have moved := (transition (runEastBlocks c.word n E)).2
  simp only [edgeOK, zero, ite_true, Bool.and_eq_true] at moved
  exact List.contains_iff_mem.mp moved.2

end CaptureCert

/-! ## Section 2: Non-Increasing-Rank Plateau / 2-Periodic Dichotomy Engine -/

/-- Plateau certificate separating an open-east alphabet from an optional exceptional locus on which
the OR-mask follows an alternating phase bit. -/
structure PlateauCert where
  word : List Bool
  width : Nat
  ranks : Nat
  alphabet : List Nat
  exceptional : Nat
  phases : Nat
  alternate : Bool
  phaseZeroMask : Nat
  phaseOneMask : Nat

namespace PlateauCert

/-- 4-bit rank of state `s` packed in `c.ranks`. -/
def rank (c : PlateauCert) (s : Nat) : Nat := (c.ranks >>> (4 * s)) % 16

/-- Expected OR-mask on the exceptional locus as a function of the phase bit of `s`. -/
def expected (c : PlateauCert) (s : Nat) : Nat :=
  if c.phases.testBit s then c.phaseOneMask else c.phaseZeroMask

/-- Edge check: rank never rises; rank-preserving edges stay in the regular alphabet or track the
exceptional phase toggle. -/
def transitionOK (c : PlateauCert) (s : Nat) (out : Nat × Nat) : Bool :=
  decide (rank c out.1 ≤ rank c s) &&
    (if rank c out.1 = rank c s then
      if c.exceptional.testBit s then
        c.exceptional.testBit out.1 && (out.2 == expected c s) &&
          (c.phases.testBit out.1 == (c.phases.testBit s ^^ c.alternate))
      else !c.exceptional.testBit out.1 && c.alphabet.contains out.2
    else true)

/-- Row check across all `2 ^ c.word.length` exterior extensions of `s`. -/
def rowOK (c : PlateauCert) (s : Nat) : Bool :=
  (List.range (2 ^ c.word.length)).all (fun h =>
    transitionOK c s (runCone c.word c.width (s + 2 ^ c.width * h)))

/-- Page check for `count` consecutive states starting at `start`. -/
def pageOK (c : PlateauCert) (start count : Nat) : Bool :=
  (List.range count).all (fun i => rowOK c (start + i))

/-- Paged coverage lemma for plateau certificates. -/
theorem checked_ranges (c : PlateauCert) (pages count : Nat) (positive : 0 < count)
    (cover : 2 ^ c.width = pages * count)
    (checked : ∀ p < pages, pageOK c (count * p) count = true) :
    ∀ s < 2 ^ c.width, rowOK c s = true := by
  intro s fit
  have div : s / count < pages := (Nat.div_lt_iff_lt_mul positive).mpr (by omega)
  have ok := List.all_eq_true.mp (checked (s / count) div) (s % count)
    (List.mem_range.mpr (Nat.mod_lt _ positive))
  rwa [Nat.add_comm, Nat.mod_add_div] at ok

private theorem eventual_same_rank (r : Nat → Nat) (down : ∀ j, r (j + 1) ≤ r j) :
    ∃ K, ∀ j ≥ K, r j = r K := by
  have noninc (t j : Nat) (later : t ≤ j) : r j ≤ r t := by
    have atOffset (d : Nat) : r (t + d) ≤ r t := by
      induction d with
      | zero => exact Nat.le_refl _
      | succ d ih => exact Nat.le_trans (down (t + d)) ih
    simpa only [show t + (j - t) = j by omega] using atOffset (j - t)
  have smaller (v : Nat) : ∀ t, r t = v → ∃ K ≥ t, ∀ j ≥ K, r j = r K := by
    induction v using Nat.strongRecOn with
    | ind v ih =>
      intro t value
      by_cases drop : ∃ j ≥ t, r j < v
      · obtain ⟨j, jt, less⟩ := drop
        obtain ⟨K, later, fixed⟩ := ih (r j) less j rfl
        exact ⟨K, Nat.le_trans jt later, fixed⟩
      · refine ⟨t, Nat.le_refl _, fun j jt => ?_⟩
        apply Nat.le_antisymm (noninc t j jt)
        apply Nat.le_of_not_gt
        intro less
        exact drop ⟨j, jt, value ▸ less⟩
  obtain ⟨K, _, same⟩ := smaller (r 0) 0 rfl
  exact ⟨K, same⟩

/-- **Open-east plateau dichotomy:** Every open east orbit `E : Nat → Bool` under a complete
plateau certificate either eventually emits `c.alphabet` forever or eventually has a 2-periodic
block OR-mask sequence. -/
theorem dichotomy (c : PlateauCert) (checked : ∀ s < 2 ^ c.width, rowOK c s = true)
    (E : Nat → Bool) :
    (∃ K, ∀ j ≥ K, orMaskInf c.word (runEastBlocks c.word j E) ∈ c.alphabet) ∨
    (∃ K, ∀ j ≥ K, orMaskInf c.word (runEastBlocks c.word (j + 2) E) =
      orMaskInf c.word (runEastBlocks c.word j E)) := by
  let tape (j : Nat) := runEastBlocks c.word j E
  let state (j : Nat) := packBits c.width (tape j)
  let mask (j : Nat) := orMaskInf c.word (tape j)
  let bad (j : Nat) := c.exceptional.testBit (state j)
  let phase (j : Nat) := c.phases.testBit (state j)
  have edge (j : Nat) : transitionOK c (state j) (state (j + 1), mask j) = true := by
    have test := checked _ (packBits_lt c.width (tape j))
    have physical := block_cone_sound_forall c.word c.width (tape j)
      (transitionOK c (state j)) (fun h fit => List.all_eq_true.mp test h (List.mem_range.mpr fit))
    exact physical
  have facts (j : Nat) :
      rank c (state (j + 1)) ≤ rank c (state j) ∧
      (rank c (state (j + 1)) = rank c (state j) →
        bad (j + 1) = bad j ∧
        (bad j = false → mask j ∈ c.alphabet) ∧
        (bad j = true → mask j = expected c (state j) ∧ phase (j + 1) = (phase j ^^ c.alternate))) := by
    have chk := edge j
    simp only [transitionOK, Bool.and_eq_true, decide_eq_true_eq] at chk
    refine ⟨chk.1, fun same => ?_⟩
    have agreement := chk.2
    rw [ite_eq_left same] at agreement
    change (if bad j then
        bad (j + 1) && (mask j == expected c (state j)) &&
          (phase (j + 1) == (phase j ^^ c.alternate))
      else !bad (j + 1) && c.alphabet.contains (mask j)) = true at agreement
    cases mark : bad j
    · simp only [mark, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        Bool.not_eq_true'] at agreement
      exact ⟨agreement.1, fun _ => List.contains_iff_mem.mp agreement.2, fun h => Bool.noConfusion h⟩
    · simp [mark, beq_iff_eq] at agreement
      exact ⟨agreement.1.1, fun h => Bool.noConfusion h, fun _ => ⟨agreement.1.2, agreement.2⟩⟩
  obtain ⟨K, stable⟩ := eventual_same_rank (fun j => rank c (state j)) (fun j => (facts j).1)
  have steady (j : Nat) (late : K ≤ j) : rank c (state (j + 1)) = rank c (state j) :=
    (stable (j + 1) (by omega)).trans (stable j late).symm
  have stay (j : Nat) (late : K ≤ j) : bad j = bad K := by
    have offsets (s : Nat) : bad (K + s) = bad K := by
      induction s with
      | zero => rfl
      | succ s ih => exact ((facts (K + s)).2 (steady (K + s) (by omega))).1.trans ih
    simpa only [show K + (j - K) = j by omega] using offsets (j - K)
  cases sector : bad K with
  | false =>
    exact Or.inl ⟨K, fun j later => ((facts j).2 (steady j later)).2.1 ((stay j later).trans sector)⟩
  | true =>
    have behavior (j : Nat) (later : K ≤ j) :
        mask j = expected c (state j) ∧ phase (j + 1) = (phase j ^^ c.alternate) :=
      ((facts j).2 (steady j later)).2.2 ((stay j later).trans sector)
    refine Or.inr ⟨K, fun j late => ?_⟩
    have two : phase (j + 2) = phase j := by
      rw [(behavior (j + 1) (by omega)).2, (behavior j late).2]
      cases phase j <;> cases c.alternate <;> rfl
    change mask (j + 2) = mask j
    rw [(behavior (j + 2) (by omega)).1, (behavior j late).1]
    change (if phase (j + 2) then c.phaseOneMask else c.phaseZeroMask) =
      (if phase j then c.phaseOneMask else c.phaseZeroMask)
    rw [two]

end PlateauCert

/-! ## Section 3: Two Capture Certificates -/

/-- Capture certificate for the wall word `0110` at width `4`: alphabet `[6, 7, 15]` from
block `2` on. -/
def cert0110 : CaptureCert :=
  { word := [false, true, true, false], width := 4, bound := 2,
    levels := 5499705892994, alphabet := [6, 7, 15] }

/-- **Wall `0110`:** on every open east tape, from block `2` on, the block OR-mask is `6`, `7`
or `15`; mask `14` never occurs. -/
theorem capture_0110 (E : Nat → Bool) (n : Nat) (late : 2 ≤ n) :
    orMaskInf [false, true, true, false] (runEastBlocks [false, true, true, false] n E) ∈
      [6, 7, 15] :=
  CaptureCert.capture cert0110
    (CaptureCert.checked_ranges cert0110 1 16 (by decide) (by decide) (by decide)) E n late

/-- Mask `14` does occur at block `0` under the wall `0110`, so `capture_0110` excludes a
mask that one block can emit. -/
theorem first_block_0110 :
    orMaskInf [false, true, true, false] (fun k => decide (k = 1)) = 14 := by
  decide

/-- Capture certificate for the wall word `011000` at width `2`: alphabet `[55, 63]` from
block `2` on. -/
def cert011000 : CaptureCert :=
  { word := [false, true, true, false, false, false], width := 2, bound := 2,
    levels := 66, alphabet := [55, 63] }

/-- **Wall `011000`:** on every open east tape, from block `2` on, the block OR-mask is `55`
or `63`. -/
theorem capture_011000 (E : Nat → Bool) (n : Nat) (late : 2 ≤ n) :
    orMaskInf [false, true, true, false, false, false]
      (runEastBlocks [false, true, true, false, false, false] n E) ∈ [55, 63] :=
  CaptureCert.capture cert011000
    (CaptureCert.checked_ranges cert011000 1 4 (by decide) (by decide) (by decide)) E n late

/-- Masks `6`, `38`, `54` and `62` all occur at block `0` under the wall `011000`, so
`capture_011000` excludes four masks that one block can emit. -/
theorem first_block_011000 :
    orMaskInf [false, true, true, false, false, false] (fun k => decide (k = 3)) = 6 ∧
    orMaskInf [false, true, true, false, false, false] (fun k => decide (k = 4)) = 38 ∧
    orMaskInf [false, true, true, false, false, false] (fun _ => false) = 54 ∧
    orMaskInf [false, true, true, false, false, false] (fun k => decide (k = 1)) = 62 := by
  decide

end Ruliology.CellularAutomata.Rule30OpenEastCapture
