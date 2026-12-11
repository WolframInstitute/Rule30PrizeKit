module

public import Ruliology.CellularAutomata.Rule30FastImage
public import Ruliology.CellularAutomata.Rule30FiniteStrips
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30ShieldDiodeMixtures

/-!
# Short-run periodic mixtures and width-6 pumped clocks for `0^q 10 1^b 011`

Builds on `Rule30ShieldDiodeMixtures`, which excludes `0^q 10 1^r 011` for `q ≥ 8` and
`r ∈ {2, 3, 4}` or `r ≥ 6` (`not_eventually_mid10Run_leftFinite`, and mixtures of such blocks in
`not_eventually_diode_capturing_mixture_leftFinite`), and the blocks with `r = 1` or `r = 5` only in
mixtures that also contain a reset block (`not_eventually_diode_reset_mixture_leftFinite`).

* **New: periodic mixtures with `q ≥ 9, b ≥ 1` (`no_mixture`, `singleton_no_mixture`).** At width
  `9`, every nonempty periodic mixture of blocks `0^q 10 1^b 011` with `q ≥ 9` and `b ≥ 1` is
  excluded in every phase at every column of every left-finite Rule 30 configuration, and on
  `Rule30Prize.center`. For `q ≥ 9` this removes the reset condition on the blocks with `b = 1` and
  `b = 5`; blocks with `q = 8` and `b ∈ {1, 5}` are not covered.
* **New: the ray `q = 7, b ≥ 7` (`pumped_seven`, `singleton_pumped_seven`).** A six-cell eastern
  envelope excludes every single repeating clock `0^7 10 1^b 011` with `b ≥ 7`.
* **Smaller certificates for known statements (`no_mixture_eight`, `pumped_large`,
  `pumped_eight`).** `no_mixture_eight` (mixtures, `q ≥ 9, b ≥ 2`, width `8`) and `pumped_large`
  (single clocks, `q ≥ 9, b ≥ 2`, width `6`) are special cases of `no_mixture`; `pumped_eight`
  (single clocks, `q = 8, b ≥ 6`, width `6`) follows from `not_eventually_mid10Run_leftFinite` with
  `no_phase`.
-/

set_option Elab.async false

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ShortRunMixtures

open Rule30Realization (evol seed evol_seed)
open Rule30StripCertificates (fullSet)
open Rule30FiniteStrips (EventuallyWord)
open Rule30FastImage (fimage)
open Rule30ShieldDiodeMixtures

/-- A positive repeated word in any phase can be aligned by advancing the
same history to the next phase-zero boundary. -/
theorem no_phase {x : Int → Bool} {j : Int} {w : List Bool} (positive : 0 < w.length)
    (excluded : ¬ EventuallyWord x j w) (T phase : Nat) :
    ¬ ∀ t ≥ T, evol x t j = w.getD ((t - T + phase) % w.length) false := by
  intro tail
  let p := w.length
  let d := p - phase % p
  have complete : (d + phase) % p = 0 := by
    rw [Nat.add_mod]
    have small : phase % p < p := Nat.mod_lt _ positive
    by_cases zero : phase % p = 0
    · simp [d, zero]
    · have fit : d < p := by dsimp [d]; omega
      rw [Nat.mod_eq_of_lt fit, show d + phase % p = p by dsimp [d]; omega, Nat.mod_self]
  apply excluded
  refine ⟨T + d, fun t ht => ?_⟩
  have observed := tail t (by omega)
  have shape : t - T + phase = (t - (T + d)) + (d + phase) := by omega
  rw [shape, Nat.add_mod, complete, Nat.add_zero, Nat.mod_mod] at observed
  exact observed

/-- The parametric short-run block `0^q 10 1^b 011`. -/
def block (q b : Nat) : List Bool :=
  List.replicate q false ++ [true, false] ++ List.replicate b true ++ [false, true, true]

/-- Concatenation of a finite list of `(q, b)` blocks. -/
def word (blocks : List (Nat × Nat)) : List Bool :=
  (blocks.map (fun p => block p.1 p.2)).flatten

/-- Admissibility predicate for `q ≥ 9, b ≥ b₀` periodic mixtures. -/
def Admissible (b₀ : Nat) (blocks : List (Nat × Nat)) : Prop :=
  ∀ p ∈ blocks, 9 ≤ p.1 ∧ b₀ ≤ p.2

/-- Three-stage eastern-strip envelope for one `0^q 10 1^b 011` block. -/
structure Envelope where
  entry : Nat
  whiteTail : Nat
  blackTail : Nat

/-- Four-stage capture and deterministic-mask schedule. -/
structure Schedule where
  first : Envelope
  second : Envelope
  third : Envelope
  stable : Envelope

/-! ## Section 1: Width-9 and width-8 periodic mixture exclusions (`q ≥ 9, b ≥ 1` and `b ≥ 2`) -/

private def afterTen (K : Nat) (layer : Envelope) : Nat :=
  fimageW K [true, false] layer.whiteTail

private def mapOK (K b₀ : Nat) (layer : Envelope) (target : Nat) : Bool :=
  fsub (fimageW K (List.replicate 9 false) layer.entry) layer.whiteTail &&
  fsub (fimage K false layer.whiteTail) layer.whiteTail &&
  fsub (fimageW K (List.replicate b₀ true) (afterTen K layer)) layer.blackTail &&
  fsub (fimage K true layer.blackTail) layer.blackTail &&
  fsub (fimageW K [false, true, true] layer.blackTail) target

private def detOK (K : Nat) (layer : Envelope) : Bool :=
  funiqueW K (List.replicate 9 false) layer.entry && fcol1 K layer.whiteTail &&
  funiqueW K [true, false] layer.whiteTail && funiqueW K [false, true, true] layer.blackTail

private theorem one_maps {K b₀ target : Nat} {layer : Envelope}
    (checked : mapOK K b₀ layer target = true) {q b : Nat} (white : 9 ≤ q) (black : b₀ ≤ b) :
    BlockMaps K layer.entry target (block q b) := by
  simp only [mapOK, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨low, loop0⟩, high⟩, loop1⟩, finish⟩ := checked
  have first := blockMaps_replicate_ge white low loop0
  have middle : BlockMaps K layer.whiteTail (afterTen K layer) [true, false] :=
    blockMaps_of_fsub (fsub_self _)
  have run := blockMaps_replicate_ge black high loop1
  exact blockMaps_append (blockMaps_append (blockMaps_append first middle) run)
    (blockMaps_of_fsub finish)

private theorem one_det {K b₀ : Nat} {layer : Envelope} (wide : 1 ≤ K)
    (maps : mapOK K b₀ layer layer.entry = true) (dets : detOK K layer = true)
    {q b : Nat} (white : 9 ≤ q) (black : b₀ ≤ b) :
    BlockDet K layer.entry layer.entry (block q b) := by
  simp only [mapOK, detOK, Bool.and_eq_true] at maps dets
  obtain ⟨⟨⟨⟨low, loop0⟩, high⟩, loop1⟩, finish⟩ := maps
  obtain ⟨⟨⟨firstDet, tailDet⟩, middleDet⟩, finalDet⟩ := dets
  have first := blockDet_replicate_false_ge wide white low firstDet loop0 tailDet
  have middle : BlockDet K layer.whiteTail (afterTen K layer) [true, false] :=
    blockDet_of_funiqueW wide (fsub_self _) middleDet
  have run := blockDet_replicate_true_ge black high loop1
  exact blockDet_append (blockDet_append (blockDet_append first middle) run)
    (blockDet_of_funiqueW wide finish finalDet)

private theorem stable_period {K b₀ B : Nat}
    (stay : ∀ q b, 9 ≤ q → b₀ ≤ b → BlockMaps K B B (block q b))
    (blocks : List (Nat × Nat)) (adm : Admissible b₀ blocks) :
    BlockMaps K B B (word blocks) := by
  induction blocks with
  | nil =>
    intro x i t r h hr _
    exact ⟨r, by simpa [word] using h, hr⟩
  | cons p ps ih =>
    obtain ⟨q, b⟩ := adm p (by simp)
    exact blockMaps_append (stay p.1 p.2 q b) (ih (fun x hx => adm x (by simp [hx])))

private theorem mapped_period {K b₀ A B : Nat}
    (enter : ∀ q b, 9 ≤ q → b₀ ≤ b → BlockMaps K A B (block q b))
    (stay : ∀ q b, 9 ≤ q → b₀ ≤ b → BlockMaps K B B (block q b))
    (blocks : List (Nat × Nat)) (adm : Admissible b₀ blocks) (nonempty : blocks ≠ []) :
    BlockMaps K A B (word blocks) := by
  cases blocks with
  | nil => exact False.elim (nonempty rfl)
  | cons p ps =>
    obtain ⟨q, b⟩ := adm p (by simp)
    exact blockMaps_append (enter p.1 p.2 q b)
      (stable_period stay ps (fun x hx => adm x (by simp [hx])))

private theorem word_pos {blocks : List (Nat × Nat)} (nonempty : blocks ≠ []) :
    0 < (word blocks).length := by
  cases blocks with
  | nil => contradiction
  | cons p ps => simp [word, block]; omega

private def checks (K b₀ : Nat) (schedule : Schedule) : Bool :=
  (schedule.first.entry == fullSet K) &&
  mapOK K b₀ schedule.first schedule.second.entry &&
  mapOK K b₀ schedule.second schedule.third.entry &&
  mapOK K b₀ schedule.third schedule.stable.entry &&
  fsub schedule.third.entry schedule.second.entry &&
  fsub schedule.stable.entry schedule.third.entry &&
  mapOK K b₀ schedule.stable schedule.stable.entry &&
  detOK K schedule.stable

private theorem excludes_schedule {K b₀ : Nat} {schedule : Schedule} (wide : 1 ≤ K)
    (checked : checks K b₀ schedule = true) {x : Int → Bool} {lo : Int} (edge : x lo = true)
    (vacuum : ∀ i < lo, x i = false) (j : Int) (blocks : List (Nat × Nat))
    (adm : Admissible b₀ blocks) (nonempty : blocks ≠ []) :
    ¬ EventuallyWord x j (word blocks) := by
  simp only [checks, Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨full, first⟩, second⟩, third⟩, subSecond⟩, subThird⟩, stay⟩, det⟩ := checked
  have keepSecond (q b : Nat) (hQ : 9 ≤ q) (hB : b₀ ≤ b) :=
    blockMaps_weaken (fsub_self _) subSecond (one_maps second hQ hB)
  have keepThird (q b : Nat) (hQ : 9 ≤ q) (hB : b₀ ≤ b) :=
    blockMaps_weaken (fsub_self _) subThird (one_maps third hQ hB)
  have enter1 := mapped_period (fun q b => one_maps first (q := q) (b := b)) keepSecond blocks adm nonempty
  have enter2 := mapped_period (fun q b => one_maps second (q := q) (b := b)) keepThird blocks adm nonempty
  have enter3 := mapped_period (fun q b => one_maps third (q := q) (b := b))
    (fun q b => one_maps stay (q := q) (b := b)) blocks adm nonempty
  have capture : BlockMaps K (fullSet K) schedule.stable.entry (List.replicate 3 (word blocks)).flatten := by
    rw [← full]
    simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
      using blockMaps_append enter1 (blockMaps_append enter2 enter3)
  have repeatDet : BlockDet K schedule.stable.entry schedule.stable.entry (word blocks) := by
    apply blockDet_flatten
    intro w hw
    obtain ⟨p, mem, rfl⟩ := List.mem_map.mp hw
    obtain ⟨hq, hb⟩ := adm p mem
    exact one_det wide stay det hq hb
  exact not_eventuallyWord_of_capture_and_det edge vacuum j (word_pos nonempty) capture repeatDet

private def widthNine : Schedule := ⟨
  ⟨fullSet 9,
    0x2868b028a120202820290022a120222ba828a0292020002220290062a028222b0060302a802020292009802221200222a828a0212020102220280062a0282229,
    0xf757c5d75795e547c7d764957795e5d7b557855646856495c7d764956795e5d76695e5d76715c5578556241556856495b557855646856595c7d764956795e5d7⟩,
  ⟨0x63d665d6669465c2c3c764846695a1c625d6a15646816484c3c764946695a5c6629565c66694c5c6814620104681248425d6a05646816484c3c364946695a5c6,
    0x2028a0282020202820280022a020202aa028a0282020002020280022a020202a0020202a002020282008802220200022a028a0202020002020280022a0202028,
    0x4447445746156447c54464154684244504460546468544054546640546040444440544474415444785462414468424050456054646844405c446440546040444⟩,
  ⟨0x228260d2268064c2830664802681a0822012a05246816480824664806280a082228060c22280c4c281062010068120802012a05246816080834264806280a082,
    0x20282028202020282020002020202028202820282020002020280020202020280020202800202028200800202020002020282020202000202028002020202028,
    0x44440444440404444444040444040444044404404004040444440404440404444404044444040444044004044004040404440440400404044444040444040444⟩,
  ⟨0x2202200222802082820020002080a0022002a00202802080820220002080a082220020022200808280022000008020802002a00202802080820220002080a082,
    0x20202020002020202020002000202020202020000020002020200020002020200020202000202020200000200020002020202000002000202020002000202020,
    0x44440444440404444444040444040444044404404004040444440404440404444404044444040444044004044004040404440440400404044444040444040444⟩⟩

private def widthEight : Schedule := ⟨
  ⟨fullSet 8, 0xa868b02aa120302920298022a128222ba868a02b2120102220298062a028222b,
    0xe7d7e5d66695e5c7c7c764156695e5d7a557855646856495c7c764156695e5d7⟩,
  ⟨0x63d765d66690a5c6c3c764946691a5c621d6a15646812484c3c764946291a5c6,
    0xa028a02aa020202820288022a020202aa028a02a2020002220288022a020202a,
    0xc657c4566615e447c64764156685e457a457845646856415c64764156685c457⟩,
  ⟨0x62d264d26690a4c6c2c664906690a4c620d2a05646802480c2c664906290a4c6,
    0x2028202820202028202800202020202820282028202000202028002020202028,
    0x4440044444040444444004044404044404400440400404044440040444040444⟩,
  ⟨0x220020022280a082820020002080a0822000a00202802080820020002080a082,
    0x2020202000202020202000200020202020202000002000202020002000202020,
    0x4440044444040444444004044404044404400440400404044440040444040444⟩⟩

set_option maxRecDepth 25000 in
private theorem nine_checked : checks 9 1 widthNine = true := by decide +kernel

set_option maxRecDepth 25000 in
private theorem eight_checked : checks 8 2 widthEight = true := by decide +kernel

/-- Every nonempty periodic mixture of `0^q 10 1^b 011` with `q ≥ 9, b ≥ 1`
is excluded in every rotation at every column of every left-finite configuration. -/
theorem no_mixture {x : Int → Bool} {lo : Int} (edge : x lo = true) (vacuum : ∀ i < lo, x i = false)
    (j : Int) (blocks : List (Nat × Nat)) (adm : Admissible 1 blocks) (nonempty : blocks ≠ [])
    (T phase : Nat) :
    ¬ ∀ t ≥ T, evol x t j = (word blocks).getD ((t - T + phase) % (word blocks).length) false :=
  no_phase (word_pos nonempty)
    (excludes_schedule (by decide) nine_checked edge vacuum j blocks adm nonempty) T phase

/-- With at least two pumped black ticks (`q ≥ 9, b ≥ 2`), the same mixture exclusion
needs only an eight-cell eastern envelope. This is a special case of `no_mixture`
with a smaller certificate. -/
theorem no_mixture_eight {x : Int → Bool} {lo : Int} (edge : x lo = true) (vacuum : ∀ i < lo, x i = false)
    (j : Int) (blocks : List (Nat × Nat)) (adm : Admissible 2 blocks) (nonempty : blocks ≠ [])
    (T phase : Nat) :
    ¬ ∀ t ≥ T, evol x t j = (word blocks).getD ((t - T + phase) % (word blocks).length) false :=
  no_phase (word_pos nonempty)
    (excludes_schedule (by decide) eight_checked edge vacuum j blocks adm nonempty) T phase

/-- Single-seed center specialization of `no_mixture` (`q ≥ 9, b ≥ 1`). -/
theorem singleton_no_mixture (blocks : List (Nat × Nat)) (adm : Admissible 1 blocks)
    (nonempty : blocks ≠ []) (T phase : Nat) :
    ¬ ∀ t ≥ T, Rule30Prize.center t = (word blocks).getD ((t - T + phase) % (word blocks).length) false := by
  intro tail
  apply no_mixture (x := seed) (lo := 0) (by decide) (fun i hi => by simp [seed, show i ≠ 0 by omega])
    0 blocks adm nonempty T phase
  intro t late
  rw [evol_seed]
  exact tail t late

/-! ## Section 2: Width-6 pumped quadrant `(q ≥ 9, b ≥ 2)` and lower-`q` rays (`q = 8, b ≥ 6` and `q = 7, b ≥ 7`) -/

private def largeSchedule : Schedule := ⟨
  ⟨0xffffffffffffffff, 0xa869b06ba168322b, 0xe7d7e5d76695e5d7⟩,
  ⟨0xe3d7e5d66695e5c6, 0xa028a02aa020202a, 0xe6d7e4576695e457⟩,
  ⟨0xe2d6e4d66690e4c6, 0x2028202820202028, 0x4440044444040444⟩,
  ⟨0xa202a0822280a082, 0x2020202020202020, 0x4440044444040444⟩⟩

private def eightSchedule : Schedule := ⟨
  ⟨0xffffffffffffffff, 0xa869b26ba168322b, 0xc6c7c4474685c447⟩,
  ⟨0xa256e4d66690e4c6, 0x2028202a2020202a, 0x4646444646044446⟩,
  ⟨0xa202a0822280a082, 0x2028202820202028, 0x4440044444040444⟩,
  ⟨0xa202a0822280a082, 0x2028202820202028, 0x4440044444040444⟩⟩

private def sevenSchedule : Schedule := ⟨
  ⟨0xffffffffffffffff, 0xa869b26ba968322b, 0x4647444746054447⟩,
  ⟨0xa216e0962690e086, 0xa028a02aa020202a, 0x4444444444044444⟩,
  ⟨0xa202a0822280a082, 0x2028202a2020202a, 0x4444444444044444⟩,
  ⟨0xa202a0822280a082, 0x2028202a2020202a, 0x4444444444044444⟩⟩

private def mapOK6 (q₀ b₀ : Nat) (pump : Bool) (layer : Envelope) (target : Nat) : Bool :=
  fsub (fimageW 6 (List.replicate q₀ false) layer.entry) layer.whiteTail &&
    (!pump || fsub (fimage 6 false layer.whiteTail) layer.whiteTail) &&
    fsub (fimageW 6 (List.replicate b₀ true) (afterTen 6 layer)) layer.blackTail &&
    fsub (fimage 6 true layer.blackTail) layer.blackTail &&
    fsub (fimageW 6 [false, true, true] layer.blackTail) target

private def detOK6 (q₀ : Nat) (pump : Bool) (layer : Envelope) : Bool :=
  funiqueW 6 (List.replicate q₀ false) layer.entry && (!pump || fcol1 6 layer.whiteTail) &&
    funiqueW 6 [true, false] layer.whiteTail && funiqueW 6 [false, true, true] layer.blackTail

private def WhiteFit (pump : Bool) (q₀ q : Nat) : Prop := if pump then q₀ ≤ q else q = q₀

private theorem one_maps6 {q₀ b₀ q b : Nat} {pump : Bool} {layer : Envelope} {target : Nat}
    (checked : mapOK6 q₀ b₀ pump layer target = true)
    (white : WhiteFit pump q₀ q) (black : b₀ ≤ b) : BlockMaps 6 layer.entry target (block q b) := by
  simp only [mapOK6, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨low, loop0⟩, high⟩, loop1⟩, finish⟩ := checked
  have first : BlockMaps 6 layer.entry layer.whiteTail (List.replicate q false) := by
    cases pump with
    | false =>
      change q = q₀ at white
      subst q
      exact blockMaps_of_fsub low
    | true => exact blockMaps_replicate_ge white low (by simpa using loop0)
  have middle : BlockMaps 6 layer.whiteTail (afterTen 6 layer) [true, false] :=
    blockMaps_of_fsub (fsub_self _)
  exact blockMaps_append (blockMaps_append (blockMaps_append first middle)
    (blockMaps_replicate_ge black high loop1)) (blockMaps_of_fsub finish)

private theorem one_det6 {q₀ b₀ q b : Nat} {pump : Bool} {layer : Envelope}
    (maps : mapOK6 q₀ b₀ pump layer layer.entry = true) (dets : detOK6 q₀ pump layer = true)
    (white : WhiteFit pump q₀ q) (black : b₀ ≤ b) : BlockDet 6 layer.entry layer.entry (block q b) := by
  simp only [mapOK6, detOK6, Bool.and_eq_true] at maps dets
  obtain ⟨⟨⟨⟨low, loop0⟩, high⟩, loop1⟩, finish⟩ := maps
  obtain ⟨⟨⟨firstDet, tailDet⟩, midDet⟩, finalDet⟩ := dets
  have first : BlockDet 6 layer.entry layer.whiteTail (List.replicate q false) := by
    cases pump with
    | false =>
      change q = q₀ at white
      subst q
      exact blockDet_of_funiqueW (by decide) low firstDet
    | true =>
      exact blockDet_replicate_false_ge (by decide) white low firstDet
        (by simpa using loop0) (by simpa using tailDet)
  have middle : BlockDet 6 layer.whiteTail (afterTen 6 layer) [true, false] :=
    blockDet_of_funiqueW (by decide) (fsub_self _) midDet
  exact blockDet_append (blockDet_append (blockDet_append first middle)
    (blockDet_replicate_true_ge black high loop1)) (blockDet_of_funiqueW (by decide) finish finalDet)

private def checks6 (q₀ b₀ : Nat) (pump : Bool) (s : Schedule) : Bool :=
  (s.first.entry == fullSet 6) && mapOK6 q₀ b₀ pump s.first s.second.entry &&
    mapOK6 q₀ b₀ pump s.second s.third.entry && mapOK6 q₀ b₀ pump s.third s.stable.entry &&
    mapOK6 q₀ b₀ pump s.stable s.stable.entry && detOK6 q₀ pump s.stable

private theorem no_schedule6 {q₀ b₀ q b : Nat} {pump : Bool} {s : Schedule}
    (checked : checks6 q₀ b₀ pump s = true) (white : WhiteFit pump q₀ q) (black : b₀ ≤ b)
    {x : Int → Bool} {lo : Int} (edge : x lo = true) (vacuum : ∀ i < lo, x i = false)
    (j : Int) (T phase : Nat) :
    ¬ ∀ t ≥ T, evol x t j = (block q b).getD ((t - T + phase) % (block q b).length) false := by
  simp only [checks6, Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨⟨full, a⟩, c⟩, d⟩, loop⟩, det⟩ := checked
  have capture : BlockMaps 6 (fullSet 6) s.stable.entry (List.replicate 3 (block q b)).flatten := by
    rw [← full]
    simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
      using blockMaps_append (one_maps6 a white black)
        (blockMaps_append (one_maps6 c white black) (one_maps6 d white black))
  have pos : 0 < (block q b).length := by simp [block]; omega
  exact no_phase pos
    (not_eventuallyWord_of_capture_and_det edge vacuum j pos capture (one_det6 loop det white black)) T phase

private theorem large_checked : checks6 9 2 true largeSchedule = true := by decide +kernel
private theorem eight_checked6 : checks6 8 6 false eightSchedule = true := by decide +kernel
private theorem seven_checked6 : checks6 7 7 false sevenSchedule = true := by decide +kernel

/-- Width six excludes the entire `q ≥ 9, b ≥ 2` quadrant of single clocks `0^q 10 1^b 011`.
This is a special case of `no_mixture` with a smaller certificate. -/
theorem pumped_large {x : Int → Bool} {lo : Int} (edge : x lo = true) (vacuum : ∀ i < lo, x i = false)
    (j : Int) (q b : Nat) (white : 9 ≤ q) (black : 2 ≤ b) (T phase : Nat) :
    ¬ ∀ t ≥ T, evol x t j = (block q b).getD ((t - T + phase) % (block q b).length) false :=
  no_schedule6 large_checked white black edge vacuum j T phase

/-- Width six excludes all fixed `q = 8` clocks `0^8 10 1^b 011` with `b ≥ 6`. The statement also
follows from `Rule30ShieldDiodeMixtures.not_eventually_mid10Run_leftFinite` with `no_phase`; the certificate is smaller. -/
theorem pumped_eight {x : Int → Bool} {lo : Int} (edge : x lo = true) (vacuum : ∀ i < lo, x i = false)
    (j : Int) (b : Nat) (black : 6 ≤ b) (T phase : Nat) :
    ¬ ∀ t ≥ T, evol x t j = (block 8 b).getD ((t - T + phase) % (block 8 b).length) false :=
  no_schedule6 eight_checked6 rfl black edge vacuum j T phase

/-- Width six excludes all fixed `q = 7` clocks `0^7 10 1^b 011` with `b ≥ 7`. -/
theorem pumped_seven {x : Int → Bool} {lo : Int} (edge : x lo = true) (vacuum : ∀ i < lo, x i = false)
    (j : Int) (b : Nat) (black : 7 ≤ b) (T phase : Nat) :
    ¬ ∀ t ≥ T, evol x t j = (block 7 b).getD ((t - T + phase) % (block 7 b).length) false :=
  no_schedule6 seven_checked6 rfl black edge vacuum j T phase

/-- Single-seed center specialization of `pumped_seven` (`q = 7, b ≥ 7`). -/
theorem singleton_pumped_seven (b : Nat) (black : 7 ≤ b) (T phase : Nat) :
    ¬ ∀ t ≥ T, Rule30Prize.center t = (block 7 b).getD ((t - T + phase) % (block 7 b).length) false := by
  intro tail
  apply pumped_seven (x := seed) (lo := 0) (by decide) (fun i hi => by simp [seed, show i ≠ 0 by omega])
    0 b black T phase
  intro t late
  rw [evol_seed]
  exact tail t late

end Ruliology.CellularAutomata.Rule30ShortRunMixtures
end
