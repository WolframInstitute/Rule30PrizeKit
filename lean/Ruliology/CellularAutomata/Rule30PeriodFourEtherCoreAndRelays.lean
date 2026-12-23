module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30ZeroBoundary
public import Ruliology.CellularAutomata.Rule30DrivenLeft
public import Ruliology.CellularAutomata.Rule30LeftAntiPeriod
public import Ruliology.CellularAutomata.Rule30EtherThreeSkeleton
public import Ruliology.CellularAutomata.Rule30PeriodFourSkeleton
public import Ruliology.CellularAutomata.Rule30BlackPhaseEscape
public import Ruliology.CellularAutomata.Rule30PeriodThreeDecoderCollisions
public import Ruliology.CellularAutomata.Rule30PeriodThreeBlockObservables
public import Ruliology.CellularAutomata.Rule30XorBoundaryLeftHalf
public import Ruliology.CellularAutomata.Rule30XorBoundaryDefectSlabs
public import Ruliology.CellularAutomata.Rule30XorBoundaryBasinCollapse

/-!
# Period-4 Alternating-Ether Bi-Peeling Invariance, Parametric Multi-Column White-Gate Relays, and All-Branch Cross-Center Laws

1. Involutive Two-Cycle Bi-Peeling Criterion, Empty-Core Collapse, and Alternating State Pairs (`∀ V₀, ∀ E, ∀ S`):
   - `two_cycle_persists_in_bipeel`: any mutually linked pair `E u v ∧ E v u` in `V₀` survives
     every bi-peeling round `t ∈ ℕ`.
   - `unbranched_of_subset_two_cycle`, `exact_period_two_tail_of_subset_two_cycle`: whenever a
     bi-peeled vertex set `biPeel V₀ E t_peel` is contained in `{u₀, v₀}` with `¬ E u₀ u₀` and
     `¬ E v₀ v₀`, `ForwardUnbranched` holds automatically and every infinite path in `(V₀, E)`
     alternates between `u₀` and `v₀` with exact period `2` from `t_peel` onward.
   - `no_infinite_path_of_empty_bipeel`, `all_col_agreement_of_empty_bipeel`: whenever a bi-peeled
     off-diagonal pair set is empty, any two admissible histories agreeing eventually on
     `(c_d, c_{d+1})` merge across all columns `k ≥ 1` without requiring finite support.
   - `altEven`, `altOdd`, `altPair₁`, `altPair₂`, `altEven_xor_altOdd`,
     `alt_shift_step_identities`, `shift_alt_pair_no_self_loop`: alternating `S`-bit state codes
     have bitwise XOR `2^S - 1`, step to each other under `1`-bit shifts, and admit no self-loops
     in `ShiftOffEdge S 1 obsFn` for any `S ≥ 2` and any observation map `obsFn`.

2. All-Depth Alternating-Ether Bi-Peeling Persistence (`∀ d ≥ 6` on `0011^∞`, Sharp `∀ d ≥ 12` vs. `1 ≤ d ≤ 11` on `0001^∞`):
   - `ether_cycle_persists_0011_all_d`: for all `d ≥ 6` and all rounds `t ∈ ℕ`, both ordered
     alternating pairs `(altEven S, altOdd S)` and `(altOdd S, altEven S)` (`S = (d + 3) / 4`)
     persist in `biPeel` on coupled `0011^∞`.
   - `coupled_0001_tail_injective_iff`: for `1 ≤ d ≤ 11`
     (`2 ≤ d ≤ 11` for shift graphs), phase `1` of column `11` decodes the free-bit stream on
     coupled `0001^∞`, forcing eventual all-column agreement without finite support and ruling out
     infinite off-diagonal pair-graph paths.
   - `ether_wall_0001_collision_ge_12`, `ether_cycle_persists_0001_all_d`: `evenWord` and `oddWord`
     satisfy both `colPattern w0001` and `no11`, separate at depth `11`, collide identically on all
     columns `d ≥ 12`, and keep `(altEven S, altOdd S)` and `(altOdd S, altEven S)` (`S = (d + 2) / 4`)
     in `biPeel` at every round `t ∈ ℕ` for all `d ≥ 12`.

3. Parametric Multi-Column Transparent White-Gate Relays (`∀ P ≥ 1, ∀ r ≥ 1, ∀ T`):
   - `eventuallyPeriodic_of_all_phases`: a sequence is eventually periodic iff all `P` arithmetic
     progression phases `m ↦ f (T + P * m + ψ)` (`ψ < P`) are eventually periodic.
   - `white_gate_diagonal_chain`, `parametric_k_stage_eastern_relay`,
     `parametric_k_stage_constant_gate_relay`: along an `r`-step westward-advancing diagonal of
     white gates across columns `r - 1 .. 0`, phase `φ` of eastern column `+r` relays into western
     column `-1` modulo the intermediate left-neighbor parity sum, forcing
     `¬ EventuallyPeriodic (fun m => cell (T + P * m + φ) r)` on the singleton evolution.

4. Period-4 `0111^∞` Local `no11`/`no00` Law, All-Necklace Column Non-Constancy, and Unified Cross-Center Synthesis (`∀ T, ∀ k`):
   - `local_window_0111_no11_pos1`, `eastern_col1_relay_and_no11_0111`: any `4`-tick `0111` center
     window forces `cell t 1 = true → cell (t + 4) 1 = false` (`no11` at column `+1`) and
     `cell t (-1) = false → cell (t + 4) (-1) = true` (`no00` at column `-1`) with zero transient,
     while anti-relaying `m ↦ cell (T + 4 * m) 1` into `cell (T + 4 * m) (-1)`.
   - `bare_0111_constant_wall_ge_3`, `skeleton_0111_no00_no_eventually_const_col`,
     `silent_defect_0111_no00_clears_infinitely_often`: bare `colPattern w0111` (allowing
     `c_1(4m) = false`) admits alternating constant columns `∀ k ≥ 3`, whereas adding the
     eastern-coupled `no00` constraint eliminates all eventually constant columns `∀ k ≥ 1`.
   - `center_period_four_white_phase_col1_aperiodic`,
     `center_least_period_four_eastern_phase_aperiodic`,
     `two_sided_eastern_lock_incompatibility`: unified Period-3 and Period-4 cross-center eastern
     non-periodicity and finite-west-edge lock incompatibility laws.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodFourEtherCoreAndRelays

open Rule30Jen (cell rule EventuallyPeriodic periodic_mul jen cell_left_edge)
open Rule30Prize (center center_not_eventually_period_one)
open Rule30ZeroBoundary (FinSupp leftRow leftRow_fin)
open Rule30Ether (wordAt w0001 w0011 w0111)
open Rule30LeftAntiPeriod (winCount)
open Rule30BlackPhaseEscape (evenWord oddWord)
open Rule30PeriodFourSkeleton (effWord effWord_0001 wordAt_effWord wordAt_effWord_0001 fits colPattern
  fits_0001 fits_0011 wordAt_0001 wordAt_0011 wordAt_0111
  skeleton_0001_explicit skeleton_0011_explicit column_m1_0111
  periodic4_normalize winCount_four_of_wordAt_0111
  col_neg11_of_fits_0001 col_neg12_of_fits_0001 col_neg13_of_fits_0001 col_m1)
open Rule30PeriodThreeDecoderCollisions (pk pk_bit)
open Rule30PeriodThreeBlockObservables (pk_lt_pow2)
open Rule30XorBoundaryLeftHalf (srow srow_congr srow_succ_one srow_succ_ge_two
  srow_inv_two driven_eq_srow_of_black_phase_all cell_eq_srow_center
  srecon shistory_eq_srecon slam srealization srecon_local
  srow_col_not_eventually_periodic xorSilentDefect
  xor_agree_deeper_of_adjacent_agree xor_agree_all_ge_of_adjacent_agree
  xor_silent_defect_black_shield srow_pinned_true_descends_ge_7 J0111 stream0111)
open Rule30XorBoundaryDefectSlabs (J0011 J0001 stream0001 stream0001_fits
  ether_wall_0011_collision_ge_6 slab_two_sided_uniqueness)
open Rule30XorBoundaryBasinCollapse (biPeel ForwardUnbranched bipeel_mem_of_infinite_path
  pairEncode pairEncode_lt pairEncode_inj BlockPairSystem OffDiagSet
  eventuallyPeriodic_shift_iff eventuallyPeriodic_not_iff
  diagonal_invariant_all_col_agreement
  center_period_three_eastern_col2_phase_aperiodic
  eastern_col2_relay_and_gate_0011 eastern_col2_col3_relay_0001)

/-- Eight-bit `(c_d, c_{d+1})` four-tick block observation code via `srecon`. -/
def obsCode4 (J a : Nat → Bool) (d : Nat) : Nat :=
  pk (fun i => if i < 4 then srecon J a d i else srecon J a (d + 1) (i - 4)) 8

theorem obsCode4_lt_256 (J a : Nat → Bool) (d : Nat) : obsCode4 J a d < 256 :=
  pk_lt_pow2 _ 8

theorem obsCode4_eq_iff {J a₁ a₂ : Nat → Bool} {d : Nat} :
    obsCode4 J a₁ d = obsCode4 J a₂ d ↔
      ∀ i : Nat, i < 4 →
        srecon J a₁ d i = srecon J a₂ d i ∧
        srecon J a₁ (d + 1) i = srecon J a₂ (d + 1) i := by
  constructor
  · intro heq i hi
    have b0 := congrArg (fun z => z.testBit i) heq
    have b1 := congrArg (fun z => z.testBit (i + 4)) heq
    unfold obsCode4 at b0 b1
    rw [pk_bit, pk_bit] at b0 b1
    simp only [show i < 8 by omega, hi, decide_true, Bool.true_and, ↓reduceIte] at b0
    simp only [show i + 4 < 8 by omega, show ¬ (i + 4 < 4) by omega,
               decide_true, Bool.true_and, ↓reduceIte, show (i + 4) - 4 = i by omega] at b1
    exact ⟨b0, b1⟩
  · intro hall
    apply Nat.eq_of_testBit_eq; intro k
    unfold obsCode4
    rw [pk_bit, pk_bit]
    by_cases hk8 : k < 8
    · simp only [hk8, decide_true, Bool.true_and]
      by_cases hk4 : k < 4
      · simp [hk4, (hall k hk4).1]
      · simp [hk4, (hall (k - 4) (by omega)).2]
    · simp [hk8]

/-- Directed off-diagonal edge predicate for an `r`-bit shift on `S`-bit states (`N = 2^S, A = 2^r`). -/
def ShiftOffEdge (S r : Nat) (obsFn : Nat → Nat) (u v : Nat) : Prop :=
  let N := 2 ^ S
  let A := 2 ^ r
  ∃ w₁ w₂ : Nat,
    w₁ < N * A ∧ w₂ < N * A ∧
    w₁ % N ≠ w₂ % N ∧ w₁ / A ≠ w₂ / A ∧
    obsFn w₁ = obsFn w₂ ∧
    u = pairEncode N (w₁ % N) (w₂ % N) ∧
    v = pairEncode N (w₁ / A) (w₂ / A)

/-- Transition observation function for coupled Period-4 `0011^∞` at depth `d`. -/
def obs0011Coupled (d w : Nat) : Nat :=
  obsCode4 J0011 (stream0111 (fun j => w.testBit j)) d

/-- Transition observation function for coupled Period-4 `0001^∞` at depth `d`. -/
def obs0001Coupled (d w : Nat) : Nat :=
  obsCode4 J0001 (stream0001 (fun j => w.testBit j)) d


private theorem ep_xor_of_ep {f g : Nat → Bool}
    (hf : EventuallyPeriodic f) (hg : EventuallyPeriodic g) :
    EventuallyPeriodic (fun n => xor (f n) (g n)) := by
  obtain ⟨Tf, Pf, hPf, hpf⟩ := hf
  obtain ⟨Tg, Pg, hPg, hpg⟩ := hg
  have hf_mul := periodic_mul hpf
  have hg_mul := periodic_mul hpg
  refine ⟨max Tf Tg, Pf * Pg, Nat.mul_pos hPf hPg, fun n hn => ?_⟩
  dsimp only
  have ef := hf_mul Pg n (by omega)
  have eg := hg_mul Pf n (by omega)
  rw [Nat.mul_comm Pg Pf] at ef
  rw [ef, eg]

private theorem srecon_shift4_zero (a₁ a₂ : Nat → Bool) :
    ∀ k m i : Nat,
      (∀ s : Nat, s < k → a₁ (4 * m + i + s) = a₂ (i + s)) →
      srecon J0001 a₁ k (4 * m + i) = srecon J0001 a₂ k i
  | 0, _, _, _ => rfl
  | 1, _, _, ha => by simpa [srecon] using ha 0 (by decide)
  | 2, _, _, ha => by
    have e0 := ha 0 (by decide); rw [Nat.add_zero, Nat.add_zero] at e0
    have e1 := ha 1 (by decide)
    simp only [srecon, J0001, e1, e0]
  | k + 3, m, i, ha => by
    unfold srecon
    rw [show (4 * m + i) + 1 = 4 * m + (i + 1) by omega,
        srecon_shift4_zero a₁ a₂ (k + 2) m (i + 1) (fun s hs => by
          have := ha (s + 1) (by omega)
          rwa [show 4 * m + i + (s + 1) = 4 * m + (i + 1) + s by omega,
               show i + (s + 1) = (i + 1) + s by omega] at this),
        srecon_shift4_zero a₁ a₂ (k + 2) m i (fun s hs => ha s (by omega)),
        srecon_shift4_zero a₁ a₂ (k + 1) m i (fun s hs => ha s (by omega))]


/-! ### Section 1: Involutive Two-Cycle Bi-Peeling Criterion, Empty-Core Collapse, and Alternating State Pairs -/

/-- Any mutually linked vertex pair in `(V₀, E)` persists across all bi-peeling rounds `t ∈ ℕ`. -/
theorem two_cycle_persists_in_bipeel {V₀ : Nat → Prop} {E : Nat → Nat → Prop} {u v : Nat}
    (hu : V₀ u) (hv : V₀ v) (huv : E u v) (hvu : E v u) :
    ∀ t : Nat, biPeel V₀ E t u ∧ biPeel V₀ E t v
  | 0 => ⟨hu, hv⟩
  | t + 1 =>
    let ⟨ihu, ihv⟩ := two_cycle_persists_in_bipeel hu hv huv hvu t
    ⟨⟨ihu, ⟨v, ihv, hvu⟩, ⟨v, ihv, huv⟩⟩,
     ⟨ihv, ⟨u, ihu, huv⟩, ⟨u, ihu, hvu⟩⟩⟩

/-- If every vertex in `V` lies in `{u₀, v₀}` and neither `u₀` nor `v₀` has a self-loop in `E`, then
`(V, E)` is forward-unbranched. -/
theorem unbranched_of_subset_two_cycle {V : Nat → Prop} {E : Nat → Nat → Prop} {u₀ v₀ : Nat}
    (hsub : ∀ z : Nat, V z → z = u₀ ∨ z = v₀)
    (hno_u : ¬ E u₀ u₀) (hno_v : ¬ E v₀ v₀) :
    ForwardUnbranched V E := by
  intro v w₁ w₂ hv hw₁ hw₂ he₁ he₂
  rcases hsub v hv with rfl | rfl
  · rcases hsub w₁ hw₁ with rfl | rfl
    · exact False.elim (hno_u he₁)
    · rcases hsub w₂ hw₂ with rfl | rfl
      · exact False.elim (hno_u he₂)
      · rfl
  · rcases hsub w₁ hw₁ with rfl | rfl
    · rcases hsub w₂ hw₂ with rfl | rfl
      · rfl
      · exact False.elim (hno_v he₂)
    · exact False.elim (hno_v he₁)

/-- If `biPeel V₀ E t_peel ⊆ {u₀, v₀}` with `¬ E u₀ u₀` and `¬ E v₀ v₀`, every infinite path `π` in
`(V₀, E)` alternates strictly between `u₀` and `v₀` with exact period `2` from `t_peel` onward. -/
theorem exact_period_two_tail_of_subset_two_cycle {V₀ : Nat → Prop} {E : Nat → Nat → Prop}
    {t_peel u₀ v₀ : Nat}
    (hsub : ∀ z : Nat, biPeel V₀ E t_peel z → z = u₀ ∨ z = v₀)
    (hno_u : ¬ E u₀ u₀) (hno_v : ¬ E v₀ v₀)
    (π : Nat → Nat) (hV : ∀ m : Nat, V₀ (π m)) (hE : ∀ m : Nat, E (π m) (π (m + 1))) :
    ∀ m : Nat, t_peel ≤ m →
      (π m = u₀ ∨ π m = v₀) ∧ π (m + 1) ≠ π m ∧ π (m + 2) = π m := by
  intro m hm
  have hm0 := hsub (π m) (bipeel_mem_of_infinite_path V₀ E π hV hE t_peel m hm)
  have hm1 := hsub (π (m + 1)) (bipeel_mem_of_infinite_path V₀ E π hV hE t_peel (m + 1) (by omega))
  have hm2 := hsub (π (m + 2)) (bipeel_mem_of_infinite_path V₀ E π hV hE t_peel (m + 2) (by omega))
  have he0 := hE m
  have he1 := hE (m + 1)
  rcases hm0 with h0 | h0
  · rcases hm1 with h1 | h1
    · rw [h0, h1] at he0; exact False.elim (hno_u he0)
    · rcases hm2 with h2 | h2
      · refine ⟨Or.inl h0, ?_, by rw [h2, h0]⟩
        rw [h0, h1]; intro heq; rw [h0, h1, heq] at he0; exact hno_u he0
      · rw [h1, h2] at he1; exact False.elim (hno_v he1)
  · rcases hm1 with h1 | h1
    · rcases hm2 with h2 | h2
      · rw [h1, h2] at he1; exact False.elim (hno_u he1)
      · refine ⟨Or.inr h0, ?_, by rw [h2, h0]⟩
        rw [h0, h1]; intro heq; rw [h0, h1, heq] at he0; exact hno_v he0
    · rw [h0, h1] at he0; exact False.elim (hno_v he0)

/-- An empty bi-peeled round excludes all infinite directed paths in `(V₀, E)`. -/
theorem no_infinite_path_of_empty_bipeel {V₀ : Nat → Prop} {E : Nat → Nat → Prop} {t_peel : Nat}
    (hempty : ∀ z : Nat, ¬ biPeel V₀ E t_peel z) :
    ¬ ∃ π : Nat → Nat, (∀ m : Nat, V₀ (π m)) ∧ (∀ m : Nat, E (π m) (π (m + 1))) := by
  rintro ⟨π, hV, hE⟩
  exact hempty (π t_peel) (bipeel_mem_of_infinite_path V₀ E π hV hE t_peel t_peel (Nat.le_refl _))

/-- When `biPeel (OffDiagSet N) S.E_off t_peel` is empty, any two admissible histories `L₁, L₂` (even
without finite support) agreeing eventually on `(c_d, c_{d+1})` agree eventually on every column `k ≥ 1`. -/
theorem all_col_agreement_of_empty_bipeel {J : Nat → Bool} {P d N t_peel : Nat}
    (S : BlockPairSystem J P d N)
    (hempty : ∀ z : Nat, ¬ biPeel (OffDiagSet N) S.E_off t_peel z)
    {L₁ L₂ : Nat → Bool} (hA₁ : S.Admissible L₁) (hA₂ : S.Admissible L₂)
    (hobs : ∃ T₀ : Nat, ∀ t : Nat, T₀ ≤ t →
      srow J L₁ t d = srow J L₂ t d ∧ srow J L₁ t (d + 1) = srow J L₂ t (d + 1)) :
    ∃ T_merge : Nat, ∀ t : Nat, T_merge ≤ t → ∀ k : Nat, 1 ≤ k →
      srow J L₁ t k = srow J L₂ t k := by
  obtain ⟨T₀, hT₀⟩ := hobs
  have hPpos : 0 < P := S.hP
  let m₀ := T₀ / P + 1
  have hm₀ : T₀ ≤ P * m₀ := by
    dsimp [m₀]
    rw [Nat.mul_add, Nat.mul_one]
    have hdiv := Nat.div_add_mod T₀ P
    have hrem : T₀ % P < P := Nat.mod_lt T₀ hPpos
    omega
  by_cases hhit : ∃ j : Nat, S.stateAt L₁ (m₀ + j) = S.stateAt L₂ (m₀ + j)
  · obtain ⟨j, hj⟩ := hhit
    have hcol := (diagonal_invariant_all_col_agreement S hA₁ hA₂ (m₀ + j) hj
      (fun t ht => hT₀ t (by
        have : P * m₀ ≤ P * (m₀ + j) := Nat.mul_le_mul_left P (Nat.le_add_right m₀ j)
        omega))).2
    refine ⟨P * (m₀ + j + S.readLag), fun t ht k hk => ?_⟩
    have := hcol (t - P * (m₀ + j + S.readLag)) k hk
    rwa [show P * (m₀ + j + S.readLag) + (t - P * (m₀ + j + S.readLag)) = t by omega] at this
  · have hne : ∀ j : Nat, S.stateAt L₁ (m₀ + j) ≠ S.stateAt L₂ (m₀ + j) :=
      fun j he => hhit ⟨j, he⟩
    let π : Nat → Nat := fun j => pairEncode N (S.stateAt L₁ (m₀ + j)) (S.stateAt L₂ (m₀ + j))
    have hV : ∀ j : Nat, OffDiagSet N (π j) := fun j =>
      ⟨S.stateAt L₁ (m₀ + j), S.stateAt L₂ (m₀ + j),
       S.state_lt L₁ hA₁ _, S.state_lt L₂ hA₂ _, hne j, rfl⟩
    have hE : ∀ j : Nat, S.E_off (π j) (π (j + 1)) := fun j => by
      dsimp [π]
      rw [show m₀ + (j + 1) = (m₀ + j) + 1 by omega]
      exact S.off_edge L₁ L₂ (m₀ + j) hA₁ hA₂ (hne j)
        (by simpa [Nat.add_assoc] using hne (j + 1))
        (fun i _ => hT₀ (P * (m₀ + j) + i) (by
          have : P * m₀ ≤ P * (m₀ + j) := Nat.mul_le_mul_left P (Nat.le_add_right m₀ j)
          omega))
    exact False.elim (no_infinite_path_of_empty_bipeel hempty ⟨π, hV, hE⟩)

/-- Alternating even-index `S`-bit integer `0b...0101` (`bit i = [i < S ∧ i % 2 = 0]`). -/
def altEven (S : Nat) : Nat := pk evenWord S

/-- Alternating odd-index `S`-bit integer `0b...1010` (`bit i = [i < S ∧ i % 2 = 1]`). -/
def altOdd (S : Nat) : Nat := pk oddWord S

/-- Ordered pair encoding of `(altEven S, altOdd S)` in `[0, 2^S)^2`. -/
def altPair₁ (S : Nat) : Nat := pairEncode (2 ^ S) (altEven S) (altOdd S)

/-- Ordered pair encoding of `(altOdd S, altEven S)` in `[0, 2^S)^2`. -/
def altPair₂ (S : Nat) : Nat := pairEncode (2 ^ S) (altOdd S) (altEven S)

theorem altEven_lt (S : Nat) : altEven S < 2 ^ S := pk_lt_pow2 evenWord S

theorem altOdd_lt (S : Nat) : altOdd S < 2 ^ S := pk_lt_pow2 oddWord S

theorem altEven_ne_altOdd {S : Nat} (hS : 1 ≤ S) : altEven S ≠ altOdd S := by
  intro heq
  have hb := congrArg (fun z => z.testBit 0) heq
  unfold altEven altOdd evenWord oddWord at hb
  rw [pk_bit, pk_bit] at hb
  simp [show 0 < S by omega] at hb

private theorem two_pow_sub_one_testBit :
    ∀ S i : Nat, (2 ^ S - 1).testBit i = decide (i < S)
  | 0, i => by simp
  | S + 1, i => by
    have hdecomp : 2 ^ (S + 1) - 1 = 2 * (2 ^ S - 1) + 1 := by
      rw [Nat.pow_succ]
      have := Nat.two_pow_pos S
      omega
    cases i with
    | zero =>
      rw [hdecomp, Nat.testBit_zero]
      simp [show (2 * (2 ^ S - 1) + 1) % 2 = 1 by omega]
    | succ i =>
      rw [hdecomp, Nat.testBit_succ, show (2 * (2 ^ S - 1) + 1) / 2 = 2 ^ S - 1 by omega,
          two_pow_sub_one_testBit S i]
      by_cases hi : i < S <;> simp [hi, show (i + 1 < S + 1) ↔ (i < S) by omega]

/-- Complementary bitwise XOR law `altEven S ^^^ altOdd S = 2^S - 1`. -/
theorem altEven_xor_altOdd (S : Nat) : (altEven S ^^^ altOdd S) = 2 ^ S - 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, two_pow_sub_one_testBit]
  unfold altEven altOdd evenWord oddWord
  rw [pk_bit, pk_bit]
  by_cases hi : i < S
  · rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with h | h <;> simp [hi, h]
  · simp [hi]

/-- Exact `1`-bit shift identities swapping `altEven` and `altOdd`. -/
theorem alt_shift_step_identities (S : Nat) :
    altEven (S + 1) % (2 ^ S) = altEven S ∧
    altEven (S + 1) / 2 = altOdd S ∧
    altOdd (S + 1) % (2 ^ S) = altOdd S ∧
    altOdd (S + 1) / 2 = altEven S := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro i
    unfold altEven
    rw [Nat.testBit_mod_two_pow, pk_bit, pk_bit]
    by_cases hi : i < S
    · simp [hi, show i < S + 1 by omega]
    · simp [hi]
  · apply Nat.eq_of_testBit_eq; intro i
    show (altEven (S + 1) >>> 1).testBit i = (altOdd S).testBit i
    unfold altEven altOdd evenWord oddWord
    rw [Nat.testBit_shiftRight, pk_bit, pk_bit, Nat.add_comm 1 i]
    by_cases hi : i < S
    · have hmod : ((i + 1) % 2 = 0) ↔ (i % 2 = 1) := by omega
      simp [hi, show i + 1 < S + 1 by omega, hmod]
    · simp [hi, show ¬ (i + 1 < S + 1) by omega]
  · apply Nat.eq_of_testBit_eq; intro i
    unfold altOdd
    rw [Nat.testBit_mod_two_pow, pk_bit, pk_bit]
    by_cases hi : i < S
    · simp [hi, show i < S + 1 by omega]
    · simp [hi]
  · apply Nat.eq_of_testBit_eq; intro i
    show (altOdd (S + 1) >>> 1).testBit i = (altEven S).testBit i
    unfold altOdd altEven oddWord evenWord
    rw [Nat.testBit_shiftRight, pk_bit, pk_bit, Nat.add_comm 1 i]
    by_cases hi : i < S
    · have hmod : ((i + 1) % 2 = 1) ↔ (i % 2 = 0) := by omega
      simp [hi, show i + 1 < S + 1 by omega, hmod]
    · simp [hi, show ¬ (i + 1 < S + 1) by omega]

/-- For any `S ≥ 2` and any observation map `obsFn`, `altPair₁ S` and `altPair₂ S` are distinct and
have no self-loops in `ShiftOffEdge S 1 obsFn`. -/
theorem shift_alt_pair_no_self_loop {S : Nat} (hS : 2 ≤ S) (obsFn : Nat → Nat) :
    altPair₁ S ≠ altPair₂ S ∧
    ¬ ShiftOffEdge S 1 obsFn (altPair₁ S) (altPair₁ S) ∧
    ¬ ShiftOffEdge S 1 obsFn (altPair₂ S) (altPair₂ S) := by
  have hN : 0 < 2 ^ S := Nat.two_pow_pos S
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    obtain ⟨h1, _⟩ := pairEncode_inj (altOdd_lt S) (altEven_lt S) heq
    exact altEven_ne_altOdd (by omega) h1
  · rintro ⟨w₁, w₂, hw1, hw2, _, _, _, hsrc, hdst⟩
    have hny : w₂ / 2 < 2 ^ S := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2 hw2
    obtain ⟨hx_mod, _⟩ := pairEncode_inj (altOdd_lt S) (Nat.mod_lt _ hN) hsrc
    obtain ⟨hx_div, _⟩ := pairEncode_inj (altOdd_lt S) hny hdst
    have hb_mod := congrArg (fun z => z.testBit 1) hx_mod
    have hb_div := congrArg (fun z => z.testBit 0) hx_div
    rw [Nat.testBit_mod_two_pow] at hb_mod
    have hd0 : (w₁ / 2 ^ 1).testBit 0 = w₁.testBit 1 := by
      show (w₁ >>> 1).testBit 0 = w₁.testBit 1
      rw [Nat.testBit_shiftRight]
    rw [hd0] at hb_div
    unfold altEven evenWord at hb_mod hb_div
    rw [pk_bit] at hb_mod hb_div
    simp only [show 1 < S by omega, show 0 < S by omega, decide_true, Bool.true_and] at hb_mod hb_div
    rw [← hb_mod] at hb_div
    revert hb_div; decide
  · rintro ⟨w₁, w₂, _, hw2, _, _, _, hsrc, hdst⟩
    have hny : w₂ / 2 < 2 ^ S := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2 hw2
    obtain ⟨hx_mod, _⟩ := pairEncode_inj (altEven_lt S) (Nat.mod_lt _ hN) hsrc
    obtain ⟨hx_div, _⟩ := pairEncode_inj (altEven_lt S) hny hdst
    have hb_mod := congrArg (fun z => z.testBit 1) hx_mod
    have hb_div := congrArg (fun z => z.testBit 0) hx_div
    rw [Nat.testBit_mod_two_pow] at hb_mod
    have hd0 : (w₁ / 2 ^ 1).testBit 0 = w₁.testBit 1 := by
      show (w₁ >>> 1).testBit 0 = w₁.testBit 1
      rw [Nat.testBit_shiftRight]
    rw [hd0] at hb_div
    unfold altOdd oddWord at hb_mod hb_div
    rw [pk_bit] at hb_mod hb_div
    simp only [show 1 < S by omega, show 0 < S by omega, decide_true, Bool.true_and] at hb_mod hb_div
    rw [← hb_mod] at hb_div
    revert hb_div; decide


/-! ### Section 2: All-Depth Alternating-Ether Bi-Peeling Persistence (`0011^∞` `d ≥ 6`, `0001^∞` `d ≥ 12` vs. `d ≤ 11`) -/

/-- On coupled `0011^∞`, both alternating state pairs survive every round `t` of bi-peeling for all `d ≥ 6`. -/
theorem ether_cycle_persists_0011_all_d (d : Nat) (hd : 6 ≤ d) (t : Nat) :
    let S := (d + 3) / 4
    altPair₁ S ≠ altPair₂ S ∧
    ShiftOffEdge S 1 (obs0011Coupled d) (altPair₁ S) (altPair₂ S) ∧
    ShiftOffEdge S 1 (obs0011Coupled d) (altPair₂ S) (altPair₁ S) ∧
    biPeel (OffDiagSet (2 ^ S)) (ShiftOffEdge S 1 (obs0011Coupled d)) t (altPair₁ S) ∧
    biPeel (OffDiagSet (2 ^ S)) (ShiftOffEdge S 1 (obs0011Coupled d)) t (altPair₂ S) := by
  intro S
  have hS2 : 2 ≤ S := by dsimp [S]; omega
  have hne_alt : altEven S ≠ altOdd S := altEven_ne_altOdd (by omega)
  have hne_pair : altPair₁ S ≠ altPair₂ S := (shift_alt_pair_no_self_loop hS2 (obs0011Coupled d)).1
  obtain ⟨em, ed, om, od⟩ := alt_shift_step_identities S
  have hwE_lt : altEven (S + 1) < 2 ^ S * 2 ^ 1 := by
    rw [← Nat.pow_add]; exact altEven_lt (S + 1)
  have hwO_lt : altOdd (S + 1) < 2 ^ S * 2 ^ 1 := by
    rw [← Nat.pow_add]; exact altOdd_lt (S + 1)
  have hobs_eq : obs0011Coupled d (altEven (S + 1)) = obs0011Coupled d (altOdd (S + 1)) := by
    unfold obs0011Coupled
    rw [obsCode4_eq_iff]
    obtain ⟨_, _, _, hcol⟩ := ether_wall_0011_collision_ge_6
    let L₁ := slam J0011 (stream0111 evenWord)
    let L₂ := slam J0011 (stream0111 oddWord)
    have hlocE : ∀ k i : Nat, k ≤ d + 1 → i < 4 →
        srecon J0011 (stream0111 (fun j => (altEven (S + 1)).testBit j)) k i =
        srow J0011 L₁ i k := by
      intro k i hk hi
      rw [shistory_eq_srecon J0011 L₁ k i, funext (srealization J0011 (stream0111 evenWord)).1]
      refine srecon_local k i (fun s hs => ?_) (fun _ _ => rfl)
      unfold stream0111 altEven
      by_cases h0 : (i + s) % 4 = 0
      · have hq : (i + s) / 4 < S + 1 := by dsimp [S]; omega
        simp [h0, pk_bit, hq]
      · simp [h0]
    have hlocO : ∀ k i : Nat, k ≤ d + 1 → i < 4 →
        srecon J0011 (stream0111 (fun j => (altOdd (S + 1)).testBit j)) k i =
        srow J0011 L₂ i k := by
      intro k i hk hi
      rw [shistory_eq_srecon J0011 L₂ k i, funext (srealization J0011 (stream0111 oddWord)).1]
      refine srecon_local k i (fun s hs => ?_) (fun _ _ => rfl)
      unfold stream0111 altOdd
      by_cases h0 : (i + s) % 4 = 0
      · have hq : (i + s) / 4 < S + 1 := by dsimp [S]; omega
        simp [h0, pk_bit, hq]
      · simp [h0]
    intro i hi
    rw [hlocE d i (by omega) hi, hlocO d i (by omega) hi,
        hlocE (d + 1) i (Nat.le_refl _) hi, hlocO (d + 1) i (Nat.le_refl _) hi]
    exact ⟨hcol d hd i, hcol (d + 1) (by omega) i⟩
  have he12 : ShiftOffEdge S 1 (obs0011Coupled d) (altPair₁ S) (altPair₂ S) :=
    ⟨altEven (S + 1), altOdd (S + 1), hwE_lt, hwO_lt,
     by rw [em, om]; exact hne_alt,
     by rw [show 2 ^ 1 = 2 from rfl, ed, od]; exact hne_alt.symm,
     hobs_eq,
     by unfold altPair₁; rw [em, om],
     by unfold altPair₂; rw [show 2 ^ 1 = 2 from rfl, ed, od]⟩
  have he21 : ShiftOffEdge S 1 (obs0011Coupled d) (altPair₂ S) (altPair₁ S) :=
    ⟨altOdd (S + 1), altEven (S + 1), hwO_lt, hwE_lt,
     by rw [om, em]; exact hne_alt.symm,
     by rw [show 2 ^ 1 = 2 from rfl, od, ed]; exact hne_alt,
     hobs_eq.symm,
     by unfold altPair₂; rw [om, em],
     by unfold altPair₁; rw [show 2 ^ 1 = 2 from rfl, od, ed]⟩
  have hv1 : OffDiagSet (2 ^ S) (altPair₁ S) :=
    ⟨altEven S, altOdd S, altEven_lt S, altOdd_lt S, hne_alt, rfl⟩
  have hv2 : OffDiagSet (2 ^ S) (altPair₂ S) :=
    ⟨altOdd S, altEven S, altOdd_lt S, altEven_lt S, hne_alt.symm, rfl⟩
  have hp := two_cycle_persists_in_bipeel hv1 hv2 he12 he21 t
  exact ⟨hne_pair, he12, he21, hp.1, hp.2⟩

private def westInitOf (L : Nat → Bool) : Int → Bool :=
  fun p => if p < 0 then L (-p).toNat else false

private theorem driven_0001_eq_srow (L : Nat → Bool) (t k : Nat) (hk : 1 ≤ k) :
    Rule30DrivenLeft.L (fun u => wordAt (effWord w0001) u) (westInitOf L) t (-(k : Int)) =
      srow J0001 L t k := by
  have heq := driven_eq_srow_of_black_phase_all (fun u => wordAt (effWord w0001) u) (westInitOf L)
    (fun u hu => by rw [wordAt_effWord_0001 u] at hu; cases hu) t k hk
  rw [heq]
  refine srow_congr (fun u => ?_) (fun j hj => ?_) t k
  · rw [wordAt_effWord_0001 u]; rfl
  · simp only [show j ≠ 0 by omega, ↓reduceIte, westInitOf, show -(j : Int) < 0 by omega]
    congr 1; omega

private theorem coupled_0001_tail_injective_le_11 {L₁ L₂ : Nat → Bool} {d : Nat}
    (hd1 : 1 ≤ d) (hd11 : d ≤ 11)
    (hskel₁ : ∃ T₁ : Nat, ∀ t : Nat, T₁ ≤ t →
      fits (colPattern w0001) (t % 4) (srow J0001 L₁ t 1) = true)
    (hskel₂ : ∃ T₂ : Nat, ∀ t : Nat, T₂ ≤ t →
      fits (colPattern w0001) (t % 4) (srow J0001 L₂ t 1) = true)
    (hobs : ∃ T₀ : Nat, ∀ t : Nat, T₀ ≤ t →
      srow J0001 L₁ t d = srow J0001 L₂ t d ∧ srow J0001 L₁ t (d + 1) = srow J0001 L₂ t (d + 1)) :
    ∃ T_merge : Nat, ∀ t : Nat, T_merge ≤ t → ∀ k : Nat, 1 ≤ k →
      srow J0001 L₁ t k = srow J0001 L₂ t k := by
  obtain ⟨T₁, hT₁⟩ := hskel₁
  obtain ⟨T₂, hT₂⟩ := hskel₂
  obtain ⟨T₀, hT₀⟩ := hobs
  let K := 4 * (max T₀ (max T₁ T₂) + 1)
  have hf₁ : ∀ k : Nat, K ≤ k →
      fits (colPattern w0001) (k % 4)
        (Rule30DrivenLeft.L (fun u => wordAt (effWord w0001) u) (westInitOf L₁) k (-1)) = true := by
    intro k hk
    rw [show (-1 : Int) = -((1 : Nat) : Int) from rfl, driven_0001_eq_srow L₁ k 1 (Nat.le_refl 1)]
    exact hT₁ k (by dsimp [K] at hk; omega)
  have hf₂ : ∀ k : Nat, K ≤ k →
      fits (colPattern w0001) (k % 4)
        (Rule30DrivenLeft.L (fun u => wordAt (effWord w0001) u) (westInitOf L₂) k (-1)) = true := by
    intro k hk
    rw [show (-1 : Int) = -((1 : Nat) : Int) from rfl, driven_0001_eq_srow L₂ k 1 (Nat.le_refl 1)]
    exact hT₂ k (by dsimp [K] at hk; omega)
  have hag11 : ∀ t : Nat, K ≤ t → srow J0001 L₁ t 11 = srow J0001 L₂ t 11 := by
    intro t ht
    have h := xor_agree_deeper_of_adjacent_agree J0001 L₁ L₂ t (12 - d) d
      (fun i _ => hT₀ (t + i) (by dsimp [K] at ht; omega)) (11 - d) 0 (by omega)
    rw [Nat.add_zero, show d + (11 - d) = 11 by omega] at h
    exact h.1
  have hc1_eq : ∀ t : Nat, K + 8 ≤ t → srow J0001 L₁ t 1 = srow J0001 L₂ t 1 := by
    intro t ht
    have fs1 := hT₁ t (by dsimp [K] at ht; omega)
    have fs2 := hT₂ t (by dsimp [K] at ht; omega)
    rw [fits_0001] at fs1 fs2
    rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with e | e | e | e
    · simp only [e, ↓reduceIte, beq_iff_eq] at fs1 fs2; rw [fs1, fs2]
    · let m := t / 4 - 2
      have hmK : K ≤ 4 * m := by dsimp [m, K] at ht ⊢; omega
      have d1 := (col_neg11_of_fits_0001 hf₁ hmK).2.1
      have d2 := (col_neg11_of_fits_0001 hf₂ hmK).2.1
      rw [show (-11 : Int) = -((11 : Nat) : Int) from rfl,
          show (-1 : Int) = -((1 : Nat) : Int) from rfl,
          driven_0001_eq_srow L₁ (4 * m + 1) 11 (by decide),
          driven_0001_eq_srow L₁ (4 * (m + 2) + 1) 1 (by decide)] at d1
      rw [show (-11 : Int) = -((11 : Nat) : Int) from rfl,
          show (-1 : Int) = -((1 : Nat) : Int) from rfl,
          driven_0001_eq_srow L₂ (4 * m + 1) 11 (by decide),
          driven_0001_eq_srow L₂ (4 * (m + 2) + 1) 1 (by decide)] at d2
      rw [hag11 (4 * m + 1) (by omega), d2] at d1
      have heq_m : srow J0001 L₁ (4 * (m + 2) + 1) 1 = srow J0001 L₂ (4 * (m + 2) + 1) 1 := by
        revert d1
        cases srow J0001 L₁ (4 * (m + 2) + 1) 1 <;> cases srow J0001 L₂ (4 * (m + 2) + 1) 1 <;> decide
      rwa [show 4 * (m + 2) + 1 = t by dsimp [m]; omega] at heq_m
    · simp only [e, show (2 : Nat) ≠ 0 by decide, ↓reduceIte, beq_iff_eq] at fs1 fs2
      rw [fs1, fs2]
    · simp only [e, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte,
                 beq_iff_eq] at fs1 fs2
      rw [fs1, fs2]
  refine ⟨K + 8 + d, fun t ht k hk => ?_⟩
  have h := slab_two_sided_uniqueness J0001 L₁ L₂ d (K + 8) hd1
    (fun u => hT₀ (K + 8 + u) (by dsimp [K]; omega))
    (fun i _ => hc1_eq (K + 8 + i) (by omega))
    (t - (K + 8)) k hk
  rwa [show K + 8 + (t - (K + 8)) = t by omega] at h

private theorem no_infinite_off_diag_path_0001_le_11 (d : Nat) (hd2 : 2 ≤ d) (hd11 : d ≤ 11) :
    let S := (d + 2) / 4
    ¬ ∃ π : Nat → Nat,
      (∀ m : Nat, OffDiagSet (2 ^ S) (π m)) ∧
      (∀ m : Nat, ShiftOffEdge S 1 (obs0001Coupled d) (π m) (π (m + 1))) := by
  intro S
  rintro ⟨π, hV, hE⟩
  have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hNpos : 0 < 2 ^ S := Nat.two_pow_pos S
  let x : Nat → Nat := fun m => π m / (2 ^ S)
  let y : Nat → Nat := fun m => π m % (2 ^ S)
  have hxy_spec : ∀ m : Nat,
      x m < 2 ^ S ∧ y m < 2 ^ S ∧ x m ≠ y m ∧ π m = pairEncode (2 ^ S) (x m) (y m) := by
    intro m
    obtain ⟨x', y', hx', hy', hne', heq⟩ := hV m
    have hym : π m % (2 ^ S) = y' := by
      rw [heq]; unfold pairEncode
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hy']
    have hxm : π m / (2 ^ S) = x' := by
      rw [heq]; unfold pairEncode
      rw [Nat.mul_comm x' (2 ^ S), Nat.add_comm, Nat.add_mul_div_left y' x' hNpos,
          Nat.div_eq_of_lt hy', Nat.zero_add]
    dsimp [x, y]; rw [hxm, hym]; exact ⟨hx', hy', hne', heq⟩
  let u₁ : Nat → Bool := fun m => (x m).testBit 0
  let u₂ : Nat → Bool := fun m => (y m).testBit 0
  have hstep_bits : ∀ m j : Nat, j + 1 < S →
      (x m).testBit (j + 1) = (x (m + 1)).testBit j ∧
      (y m).testBit (j + 1) = (y (m + 1)).testBit j := by
    intro m j hj
    obtain ⟨w₁, w₂, hw1, hw2, _, _, _, hsrc, hdst⟩ := hE m
    have hnx2 : w₂ / 2 < 2 ^ S := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2 hw2
    obtain ⟨hxm, hym⟩ := pairEncode_inj (hxy_spec m).2.1 (Nat.mod_lt _ hNpos)
      ((hxy_spec m).2.2.2.symm.trans hsrc)
    obtain ⟨hxm1, hym1⟩ := pairEncode_inj (hxy_spec (m + 1)).2.1 hnx2
      ((hxy_spec (m + 1)).2.2.2.symm.trans hdst)
    have bx : (x m).testBit (j + 1) = (x (m + 1)).testBit j := by
      rw [hxm, hxm1, Nat.testBit_mod_two_pow]
      show _ = (w₁ >>> 1).testBit j
      rw [Nat.testBit_shiftRight, Nat.add_comm 1 j]
      simp [show j + 1 < S by omega]
    have by_ : (y m).testBit (j + 1) = (y (m + 1)).testBit j := by
      rw [hym, hym1, Nat.testBit_mod_two_pow]
      show _ = (w₂ >>> 1).testBit j
      rw [Nat.testBit_shiftRight, Nat.add_comm 1 j]
      simp [show j + 1 < S by omega]
    exact ⟨bx, by_⟩
  have hbit_shift : ∀ j m : Nat, j < S →
      (x m).testBit j = u₁ (m + j) ∧ (y m).testBit j = u₂ (m + j) := by
    intro j
    induction j with
    | zero => intro m _; simp [u₁, u₂]
    | succ j ih =>
      intro m hj
      obtain ⟨sx, sy⟩ := hstep_bits m j hj
      obtain ⟨ihx, ihy⟩ := ih (m + 1) (by omega)
      rw [sx, sy, ihx, ihy, show m + 1 + j = m + (j + 1) by omega]
      exact ⟨rfl, rfl⟩
  let L₁ := slam J0001 (stream0001 u₁)
  let L₂ := slam J0001 (stream0001 u₂)
  have hf1 : ∀ t : Nat, fits (colPattern w0001) (t % 4) (srow J0001 L₁ t 1) = true := by
    intro t
    rw [(srealization J0001 (stream0001 u₁)).1 t]
    exact stream0001_fits u₁ t
  have hf2 : ∀ t : Nat, fits (colPattern w0001) (t % 4) (srow J0001 L₂ t 1) = true := by
    intro t
    rw [(srealization J0001 (stream0001 u₂)).1 t]
    exact stream0001_fits u₂ t
  have hobs_all : ∀ t : Nat,
      srow J0001 L₁ t d = srow J0001 L₂ t d ∧
      srow J0001 L₁ t (d + 1) = srow J0001 L₂ t (d + 1) := by
    intro t
    let m := t / 4
    let i := t % 4
    have ht_eq : t = 4 * m + i := by dsimp [m, i]; omega
    have hi : i < 4 := Nat.mod_lt t (by decide)
    obtain ⟨w₁, w₂, hw1, hw2, _, _, hobs_w, hsrc, hdst⟩ := hE m
    have hnx2 : w₂ / 2 < 2 ^ S := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2 hw2
    obtain ⟨hxm, hym⟩ := pairEncode_inj (hxy_spec m).2.1 (Nat.mod_lt _ hNpos)
      ((hxy_spec m).2.2.2.symm.trans hsrc)
    obtain ⟨hxm1, hym1⟩ := pairEncode_inj (hxy_spec (m + 1)).2.1 hnx2
      ((hxy_spec (m + 1)).2.2.2.symm.trans hdst)
    have hw1_bits : ∀ q : Nat, q < S + 1 → w₁.testBit q = u₁ (m + q) := by
      intro q hq
      by_cases hqS : q < S
      · have := congrArg (fun z => z.testBit q) hxm
        rw [Nat.testBit_mod_two_pow] at this
        simp only [hqS, decide_true, Bool.true_and] at this
        rw [← this]; exact (hbit_shift q m hqS).1
      · have hqe : q = S := by omega
        subst hqe
        have := congrArg (fun z => z.testBit (S - 1)) hxm1
        have hsh : (w₁ / 2 ^ 1).testBit (S - 1) = w₁.testBit S := by
          show (w₁ >>> 1).testBit (S - 1) = w₁.testBit S
          rw [Nat.testBit_shiftRight, show 1 + (S - 1) = S by omega]
        rw [← hsh, ← this, (hbit_shift (S - 1) (m + 1) (by omega)).1]
        congr 1; omega
    have hw2_bits : ∀ q : Nat, q < S + 1 → w₂.testBit q = u₂ (m + q) := by
      intro q hq
      by_cases hqS : q < S
      · have hmod2 : (w₂ % 2 ^ S).testBit q = w₂.testBit q := by
          rw [Nat.testBit_mod_two_pow]; simp [hqS]
        have := congrArg (fun z => z.testBit q) hym
        rw [hmod2] at this
        rw [← this]; exact (hbit_shift q m hqS).2
      · have hqe : q = S := by omega
        subst hqe
        have := congrArg (fun z => z.testBit (S - 1)) hym1
        have hsh : (w₂ / 2 ^ 1).testBit (S - 1) = w₂.testBit S := by
          show (w₂ >>> 1).testBit (S - 1) = w₂.testBit S
          rw [Nat.testBit_shiftRight, show 1 + (S - 1) = S by omega]
        rw [← hsh, ← this, (hbit_shift (S - 1) (m + 1) (by omega)).2]
        congr 1; omega
    have heval : ∀ (u : Nat → Bool) (w : Nat),
        (∀ q : Nat, q < S + 1 → w.testBit q = u (m + q)) →
        ∀ k : Nat, k ≤ d + 1 →
          srecon J0001 (stream0001 u) k (4 * m + i) =
          srecon J0001 (stream0001 (fun q => w.testBit q)) k i := by
      intro u w hwb k hk
      refine srecon_shift4_zero (stream0001 u) (stream0001 (fun q => w.testBit q)) k m i (fun s hs => ?_)
      unfold stream0001
      by_cases h1 : (i + s) % 4 = 1
      · have h1' : (4 * m + i + s) % 4 = 1 := by omega
        have hq : (i + s) / 4 < S + 1 := by dsimp [S]; omega
        have hdiv : (4 * m + i + s) / 4 = m + (i + s) / 4 := by omega
        simp [h1, h1', hdiv, hwb ((i + s) / 4) hq]
      · have h1' : (4 * m + i + s) % 4 ≠ 1 := by omega
        have h3 : ((4 * m + i + s) % 4 = 3) ↔ ((i + s) % 4 = 3) := by omega
        simp [h1, h1', h3]
    unfold obs0001Coupled at hobs_w
    have hob := obsCode4_eq_iff.1 hobs_w i hi
    rw [ht_eq,
        shistory_eq_srecon J0001 L₁ d (4 * m + i),
        shistory_eq_srecon J0001 L₂ d (4 * m + i),
        shistory_eq_srecon J0001 L₁ (d + 1) (4 * m + i),
        shistory_eq_srecon J0001 L₂ (d + 1) (4 * m + i),
        funext (srealization J0001 (stream0001 u₁)).1,
        funext (srealization J0001 (stream0001 u₂)).1,
        heval u₁ w₁ hw1_bits d (by omega),
        heval u₂ w₂ hw2_bits d (by omega),
        heval u₁ w₁ hw1_bits (d + 1) (Nat.le_refl _),
        heval u₂ w₂ hw2_bits (d + 1) (Nat.le_refl _)]
    exact hob
  obtain ⟨Tm, hTm⟩ := coupled_0001_tail_injective_le_11 (by omega) hd11 ⟨0, fun t _ => hf1 t⟩
    ⟨0, fun t _ => hf2 t⟩ ⟨0, fun t _ => hobs_all t⟩
  let m_eq := Tm / 4 + 1
  have hx_eq_y : x m_eq = y m_eq := by
    apply Nat.eq_of_testBit_eq; intro j
    by_cases hj : j < S
    · rw [(hbit_shift j m_eq hj).1, (hbit_shift j m_eq hj).2]
      have hc := hTm (4 * (m_eq + j) + 1) (by dsimp [m_eq]; omega) 1 (Nat.le_refl 1)
      rw [(srealization J0001 (stream0001 u₁)).1, (srealization J0001 (stream0001 u₂)).1] at hc
      unfold stream0001 at hc
      simpa [show (4 * (m_eq + j) + 1) % 4 = 1 by omega,
             show (4 * (m_eq + j) + 1) / 4 = m_eq + j by omega] using hc
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hxy_spec m_eq).1
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hxy_spec m_eq).2.1
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))]
  exact (hxy_spec m_eq).2.2.1 hx_eq_y

/-- `L₁ = slam J0001 (stream0001 evenWord)` and `L₂ = slam J0001 (stream0001 oddWord)` satisfy both
`colPattern w0001` and `no11`, differ at depth `1` and depth `11`, and collide identically on
every column `d ≥ 12`. -/
theorem ether_wall_0001_collision_ge_12 :
    let L₁ := slam J0001 (stream0001 evenWord)
    let L₂ := slam J0001 (stream0001 oddWord)
    (∀ t : Nat, fits (colPattern w0001) (t % 4) (srow J0001 L₁ t 1) = true) ∧
    (∀ t : Nat, fits (colPattern w0001) (t % 4) (srow J0001 L₂ t 1) = true) ∧
    (∀ m : Nat,
      !(srow J0001 L₁ (4 * m + 1) 1 && srow J0001 L₁ (4 * (m + 1) + 1) 1) = true ∧
      !(srow J0001 L₂ (4 * m + 1) 1 && srow J0001 L₂ (4 * (m + 1) + 1) 1) = true) ∧
    srow J0001 L₁ 1 1 ≠ srow J0001 L₂ 1 1 ∧
    srow J0001 L₁ 1 11 ≠ srow J0001 L₂ 1 11 ∧
    (∀ d : Nat, 12 ≤ d → ∀ t : Nat, srow J0001 L₁ t d = srow J0001 L₂ t d) := by
  dsimp only
  let L₁ := slam J0001 (stream0001 evenWord)
  let L₂ := slam J0001 (stream0001 oddWord)
  have hc₁ : ∀ t : Nat, srow J0001 L₁ t 1 = stream0001 evenWord t := (srealization J0001 _).1
  have hc₂ : ∀ t : Nat, srow J0001 L₂ t 1 = stream0001 oddWord t := (srealization J0001 _).1
  have hf₁ : ∀ t : Nat, fits (colPattern w0001) (t % 4) (srow J0001 L₁ t 1) = true := by
    intro t; rw [hc₁]; exact stream0001_fits evenWord t
  have hf₂ : ∀ t : Nat, fits (colPattern w0001) (t % 4) (srow J0001 L₂ t 1) = true := by
    intro t; rw [hc₂]; exact stream0001_fits oddWord t
  have hfL₁ : ∀ k : Nat, 0 ≤ k →
      fits (colPattern w0001) (k % 4)
        (Rule30DrivenLeft.L (fun u => wordAt (effWord w0001) u) (westInitOf L₁) k (-1)) = true := by
    intro k _
    rw [show (-1 : Int) = -((1 : Nat) : Int) from rfl, driven_0001_eq_srow L₁ k 1 (Nat.le_refl 1)]
    exact hf₁ k
  have hfL₂ : ∀ k : Nat, 0 ≤ k →
      fits (colPattern w0001) (k % 4)
        (Rule30DrivenLeft.L (fun u => wordAt (effWord w0001) u) (westInitOf L₂) k (-1)) = true := by
    intro k _
    rw [show (-1 : Int) = -((1 : Nat) : Int) from rfl, driven_0001_eq_srow L₂ k 1 (Nat.le_refl 1)]
    exact hf₂ k
  have hval₁ : ∀ q : Nat,
      Rule30DrivenLeft.L (fun u => wordAt (effWord w0001) u) (westInitOf L₁) (4 * q + 1) (-1) =
        evenWord q := by
    intro q
    rw [show (-1 : Int) = -((1 : Nat) : Int) from rfl,
        driven_0001_eq_srow L₁ (4 * q + 1) 1 (Nat.le_refl 1), hc₁]
    unfold stream0001
    simp [show (4 * q + 1) % 4 = 1 by omega, show (4 * q + 1) / 4 = q by omega]
  have hval₂ : ∀ q : Nat,
      Rule30DrivenLeft.L (fun u => wordAt (effWord w0001) u) (westInitOf L₂) (4 * q + 1) (-1) =
        oddWord q := by
    intro q
    rw [show (-1 : Int) = -((1 : Nat) : Int) from rfl,
        driven_0001_eq_srow L₂ (4 * q + 1) 1 (Nat.le_refl 1), hc₂]
    unfold stream0001
    simp [show (4 * q + 1) % 4 = 1 by omega, show (4 * q + 1) / 4 = q by omega]
  have hno11 : ∀ m : Nat,
      !(srow J0001 L₁ (4 * m + 1) 1 && srow J0001 L₁ (4 * (m + 1) + 1) 1) = true ∧
      !(srow J0001 L₂ (4 * m + 1) 1 && srow J0001 L₂ (4 * (m + 1) + 1) 1) = true := by
    intro m
    rw [hc₁, hc₁, hc₂, hc₂]
    unfold stream0001 evenWord oddWord
    rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with hm | hm <;>
      (have hm1 : (m + 1) % 2 = 1 - m % 2 := by omega
       simp [show (4 * m + 1) % 4 = 1 by omega, show (4 * (m + 1) + 1) % 4 = 1 by omega,
             show (4 * m + 1) / 4 = m by omega, show (4 * (m + 1) + 1) / 4 = m + 1 by omega,
             hm, hm1])
  have hne1 : srow J0001 L₁ 1 1 ≠ srow J0001 L₂ 1 1 := by
    rw [hc₁, hc₂]; decide
  have hne11 : srow J0001 L₁ 1 11 ≠ srow J0001 L₂ 1 11 := by
    have c1 := (col_neg11_of_fits_0001 hfL₁ (m := 0) (Nat.le_refl 0)).2.1
    have c2 := (col_neg11_of_fits_0001 hfL₂ (m := 0) (Nat.le_refl 0)).2.1
    rw [hval₁ 2, show (-11 : Int) = -((11 : Nat) : Int) from rfl,
        driven_0001_eq_srow L₁ 1 11 (by decide)] at c1
    rw [hval₂ 2, show (-11 : Int) = -((11 : Nat) : Int) from rfl,
        driven_0001_eq_srow L₂ 1 11 (by decide)] at c2
    rw [c1, c2]; decide
  have hpair_sym : ∀ q : Nat,
      (evenWord (q + 1) || evenWord q) = (oddWord (q + 1) || oddWord q) ∧
      (evenWord (q + 1) && evenWord q) = (oddWord (q + 1) && oddWord q) ∧
      xor (evenWord (q + 1)) (evenWord q) = xor (oddWord (q + 1)) (oddWord q) ∧
      (!evenWord (q + 1) && !evenWord q) = (!oddWord (q + 1) && !oddWord q) := by
    intro q
    unfold evenWord oddWord
    rcases (by omega : q % 2 = 0 ∨ q % 2 = 1) with hq | hq
    · have hq1 : (q + 1) % 2 = 1 := by omega
      rw [hq, hq1]; decide
    · have hq1 : (q + 1) % 2 = 0 := by omega
      rw [hq, hq1]; decide
  have hag12_13 : ∀ t : Nat,
      srow J0001 L₁ t 12 = srow J0001 L₂ t 12 ∧
      srow J0001 L₁ t 13 = srow J0001 L₂ t 13 := by
    intro t
    let m := t / 4
    have c12_1 := col_neg12_of_fits_0001 hfL₁ (m := m) (Nat.zero_le _)
    have c12_2 := col_neg12_of_fits_0001 hfL₂ (m := m) (Nat.zero_le _)
    have c13_1 := col_neg13_of_fits_0001 hfL₁ (m := m) (Nat.zero_le _)
    have c13_2 := col_neg13_of_fits_0001 hfL₂ (m := m) (Nat.zero_le _)
    simp only [hval₁, hval₂,
      show (-12 : Int) = -((12 : Nat) : Int) from rfl,
      show (-13 : Int) = -((13 : Nat) : Int) from rfl,
      driven_0001_eq_srow L₁ _ 12 (by decide), driven_0001_eq_srow L₂ _ 12 (by decide),
      driven_0001_eq_srow L₁ _ 13 (by decide), driven_0001_eq_srow L₂ _ 13 (by decide)] at c12_1 c12_2 c13_1 c13_2
    have s1 := hpair_sym (m + 1)
    have s2 := hpair_sym (m + 2)
    rw [show m + 1 + 1 = m + 2 by omega] at s1
    rw [show m + 2 + 1 = m + 3 by omega] at s2
    rcases (by omega : t = 4 * m ∨ t = 4 * m + 1 ∨ t = 4 * m + 2 ∨ t = 4 * m + 3) with
      ht | ht | ht | ht
    · rw [ht]; exact ⟨by rw [c12_1.1, c12_2.1, s1.1], by rw [c13_1.1, c13_2.1]⟩
    · rw [ht]; exact ⟨by rw [c12_1.2.1, c12_2.2.1], by rw [c13_1.2.1, c13_2.2.1, s2.2.2.1]⟩
    · rw [ht]; exact ⟨by rw [c12_1.2.2.1, c12_2.2.2.1, s2.2.2.1], by rw [c13_1.2.2.1, c13_2.2.2.1, s2.2.1]⟩
    · rw [ht]; exact ⟨by rw [c12_1.2.2.2, c12_2.2.2.2, s2.1], by rw [c13_1.2.2.2, c13_2.2.2.2, s2.2.2.2]⟩
  exact ⟨hf₁, hf₂, hno11, hne1, hne11,
    fun d hd t => xor_agree_all_ge_of_adjacent_agree J0001 L₁ L₂ 12 hag12_13 d hd t⟩

/-- On coupled Period-4 `0001^∞`, eventual agreement of columns `(d, d + 1)` (`1 ≤ d`) between any
two histories eventually fitting `colPattern w0001` forces eventual agreement on all columns `k ≥ 1`
if and only if `d ≤ 11`. -/
theorem coupled_0001_tail_injective_iff {d : Nat} (hd : 1 ≤ d) :
    (∀ L₁ L₂ : Nat → Bool,
      (∃ T₁ : Nat, ∀ t : Nat, T₁ ≤ t →
        fits (colPattern w0001) (t % 4) (srow J0001 L₁ t 1) = true) →
      (∃ T₂ : Nat, ∀ t : Nat, T₂ ≤ t →
        fits (colPattern w0001) (t % 4) (srow J0001 L₂ t 1) = true) →
      (∃ T₀ : Nat, ∀ t : Nat, T₀ ≤ t →
        srow J0001 L₁ t d = srow J0001 L₂ t d ∧
        srow J0001 L₁ t (d + 1) = srow J0001 L₂ t (d + 1)) →
      ∃ T_merge : Nat, ∀ t : Nat, T_merge ≤ t → ∀ k : Nat, 1 ≤ k →
        srow J0001 L₁ t k = srow J0001 L₂ t k) ↔ d ≤ 11 := by
  constructor
  · intro hinj
    refine Classical.byContradiction fun hgt => ?_
    obtain ⟨hf₁, hf₂, _, _, _, hcol⟩ := ether_wall_0001_collision_ge_12
    obtain ⟨Tm, hTm⟩ := hinj (slam J0001 (stream0001 evenWord)) (slam J0001 (stream0001 oddWord))
      ⟨0, fun t _ => hf₁ t⟩ ⟨0, fun t _ => hf₂ t⟩
      ⟨0, fun t _ => ⟨hcol d (by omega) t, hcol (d + 1) (by omega) t⟩⟩
    have heq := hTm (4 * Tm + 1) (by omega) 1 (Nat.le_refl 1)
    rw [(srealization J0001 (stream0001 evenWord)).1,
        (srealization J0001 (stream0001 oddWord)).1] at heq
    unfold stream0001 evenWord oddWord at heq
    simp only [show (4 * Tm + 1) % 4 = 1 by omega, ↓reduceIte,
               show (4 * Tm + 1) / 4 = Tm by omega] at heq
    rcases (by omega : Tm % 2 = 0 ∨ Tm % 2 = 1) with h | h <;> simp [h] at heq
  · intro hd11 L₁ L₂ hS₁ hS₂ hobs
    exact coupled_0001_tail_injective_le_11 hd hd11 hS₁ hS₂ hobs

/-- On coupled `0001^∞`, both alternating state pairs survive every round `t` of bi-peeling for all `d ≥ 12`. -/
theorem ether_cycle_persists_0001_all_d (d : Nat) (hd : 12 ≤ d) (t : Nat) :
    let S := (d + 2) / 4
    altPair₁ S ≠ altPair₂ S ∧
    ShiftOffEdge S 1 (obs0001Coupled d) (altPair₁ S) (altPair₂ S) ∧
    ShiftOffEdge S 1 (obs0001Coupled d) (altPair₂ S) (altPair₁ S) ∧
    biPeel (OffDiagSet (2 ^ S)) (ShiftOffEdge S 1 (obs0001Coupled d)) t (altPair₁ S) ∧
    biPeel (OffDiagSet (2 ^ S)) (ShiftOffEdge S 1 (obs0001Coupled d)) t (altPair₂ S) := by
  intro S
  have hS2 : 2 ≤ S := by dsimp [S]; omega
  have hne_alt : altEven S ≠ altOdd S := altEven_ne_altOdd (by omega)
  have hne_pair : altPair₁ S ≠ altPair₂ S := (shift_alt_pair_no_self_loop hS2 (obs0001Coupled d)).1
  obtain ⟨em, ed, om, od⟩ := alt_shift_step_identities S
  have hwE_lt : altEven (S + 1) < 2 ^ S * 2 ^ 1 := by
    rw [← Nat.pow_add]; exact altEven_lt (S + 1)
  have hwO_lt : altOdd (S + 1) < 2 ^ S * 2 ^ 1 := by
    rw [← Nat.pow_add]; exact altOdd_lt (S + 1)
  have hobs_eq : obs0001Coupled d (altEven (S + 1)) = obs0001Coupled d (altOdd (S + 1)) := by
    unfold obs0001Coupled
    rw [obsCode4_eq_iff]
    obtain ⟨_, _, _, _, _, hcol⟩ := ether_wall_0001_collision_ge_12
    let L₁ := slam J0001 (stream0001 evenWord)
    let L₂ := slam J0001 (stream0001 oddWord)
    have hlocE : ∀ k i : Nat, k ≤ d + 1 → i < 4 →
        srecon J0001 (stream0001 (fun j => (altEven (S + 1)).testBit j)) k i =
        srow J0001 L₁ i k := by
      intro k i hk hi
      rw [shistory_eq_srecon J0001 L₁ k i, funext (srealization J0001 (stream0001 evenWord)).1]
      refine srecon_local k i (fun s hs => ?_) (fun _ _ => rfl)
      unfold stream0001 altEven
      by_cases h1 : (i + s) % 4 = 1
      · have hq : (i + s) / 4 < S + 1 := by dsimp [S]; omega
        simp [h1, pk_bit, hq]
      · simp [h1]
    have hlocO : ∀ k i : Nat, k ≤ d + 1 → i < 4 →
        srecon J0001 (stream0001 (fun j => (altOdd (S + 1)).testBit j)) k i =
        srow J0001 L₂ i k := by
      intro k i hk hi
      rw [shistory_eq_srecon J0001 L₂ k i, funext (srealization J0001 (stream0001 oddWord)).1]
      refine srecon_local k i (fun s hs => ?_) (fun _ _ => rfl)
      unfold stream0001 altOdd
      by_cases h1 : (i + s) % 4 = 1
      · have hq : (i + s) / 4 < S + 1 := by dsimp [S]; omega
        simp [h1, pk_bit, hq]
      · simp [h1]
    intro i hi
    rw [hlocE d i (by omega) hi, hlocO d i (by omega) hi,
        hlocE (d + 1) i (Nat.le_refl _) hi, hlocO (d + 1) i (Nat.le_refl _) hi]
    exact ⟨hcol d hd i, hcol (d + 1) (by omega) i⟩
  have he12 : ShiftOffEdge S 1 (obs0001Coupled d) (altPair₁ S) (altPair₂ S) :=
    ⟨altEven (S + 1), altOdd (S + 1), hwE_lt, hwO_lt,
     by rw [em, om]; exact hne_alt,
     by rw [show 2 ^ 1 = 2 from rfl, ed, od]; exact hne_alt.symm,
     hobs_eq,
     by unfold altPair₁; rw [em, om],
     by unfold altPair₂; rw [show 2 ^ 1 = 2 from rfl, ed, od]⟩
  have he21 : ShiftOffEdge S 1 (obs0001Coupled d) (altPair₂ S) (altPair₁ S) :=
    ⟨altOdd (S + 1), altEven (S + 1), hwO_lt, hwE_lt,
     by rw [om, em]; exact hne_alt.symm,
     by rw [show 2 ^ 1 = 2 from rfl, od, ed]; exact hne_alt,
     hobs_eq.symm,
     by unfold altPair₂; rw [om, em],
     by unfold altPair₁; rw [show 2 ^ 1 = 2 from rfl, od, ed]⟩
  have hv1 : OffDiagSet (2 ^ S) (altPair₁ S) :=
    ⟨altEven S, altOdd S, altEven_lt S, altOdd_lt S, hne_alt, rfl⟩
  have hv2 : OffDiagSet (2 ^ S) (altPair₂ S) :=
    ⟨altOdd S, altEven S, altOdd_lt S, altEven_lt S, hne_alt.symm, rfl⟩
  have hp := two_cycle_persists_in_bipeel hv1 hv2 he12 he21 t
  exact ⟨hne_pair, he12, he21, hp.1, hp.2⟩


/-! ### Section 3: Parametric Multi-Column Transparent White-Gate Relays (`∀ P ≥ 1, ∀ r ≥ 1`) -/

private theorem common_phase_period (f : Nat → Bool) (T P : Nat) :
    ∀ k : Nat, (∀ ψ : Nat, ψ < k → EventuallyPeriodic (fun m => f (T + P * m + ψ))) →
      ∃ Tm Q : Nat, 0 < Q ∧ ∀ ψ : Nat, ψ < k → ∀ m : Nat, Tm ≤ m →
        f (T + P * (m + Q) + ψ) = f (T + P * m + ψ)
  | 0, _ => ⟨0, 1, by decide, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1, h => by
    obtain ⟨Tm₁, Q₁, hQ₁, h₁⟩ := common_phase_period f T P k (fun ψ hψ => h ψ (by omega))
    obtain ⟨Tm₂, Q₂, hQ₂, h₂⟩ := h k (by omega)
    refine ⟨max Tm₁ Tm₂, Q₁ * Q₂, Nat.mul_pos hQ₁ hQ₂, fun ψ hψ m hm => ?_⟩
    by_cases hlt : ψ < k
    · have hmul := periodic_mul (f := fun n => f (T + P * n + ψ)) (h₁ ψ hlt) Q₂ m (by omega)
      rw [Nat.mul_comm Q₂ Q₁] at hmul
      exact hmul
    · have hψe : ψ = k := by omega
      subst hψe
      exact periodic_mul (f := fun n => f (T + P * n + ψ)) h₂ Q₁ m (by omega)

/-- A Boolean sequence `f` is eventually periodic if and only if every modulo-`P` phase subsequence
`m ↦ f (T + P * m + ψ)` (`ψ < P`) is eventually periodic. -/
theorem eventuallyPeriodic_of_all_phases (f : Nat → Bool) (T P : Nat) (hP : 0 < P) :
    EventuallyPeriodic f ↔
      ∀ ψ : Nat, ψ < P → EventuallyPeriodic (fun m => f (T + P * m + ψ)) := by
  constructor
  · rintro ⟨Tf, Q, hQ, hf⟩ ψ _
    have hmul := periodic_mul hf P
    refine ⟨Tf, Q, hQ, fun m hm => ?_⟩
    have hPm : m ≤ P * m := by
      simpa using Nat.mul_le_mul_right m (show 1 ≤ P by omega)
    dsimp only
    rw [show T + P * (m + Q) + ψ = (T + P * m + ψ) + P * Q by
      rw [Nat.mul_add]; omega]
    exact hmul (T + P * m + ψ) (by omega)
  · intro hph
    obtain ⟨Tm, Q, hQ, hall⟩ := common_phase_period f T P P hph
    refine ⟨T + P * Tm, P * Q, Nat.mul_pos hP hQ, fun t ht => ?_⟩
    let u := t - T
    let m := u / P
    let ψ := u % P
    have hψ : ψ < P := Nat.mod_lt u hP
    have hm : Tm ≤ m := by
      dsimp [m, u]
      have hdiv := Nat.div_add_mod (t - T) P
      have hrem : (t - T) % P < P := Nat.mod_lt (t - T) hP
      have hmul : P * Tm ≤ P * ((t - T) / P) + (t - T) % P := by omega
      by_cases hlt : (t - T) / P < Tm
      · have : P * ((t - T) / P + 1) ≤ P * Tm := Nat.mul_le_mul_left P (by omega)
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
      · omega
    have ht_eq : t = T + P * m + ψ := by
      dsimp [m, ψ, u]
      have := Nat.div_add_mod (t - T) P
      omega
    have htQ_eq : t + P * Q = T + P * (m + Q) + ψ := by
      rw [Nat.mul_add]; omega
    rw [htQ_eq, ht_eq]
    exact hall ψ hψ m hm

/-- Accumulated XOR of left-neighbor inputs along a `k`-step westward-advancing diagonal. -/
def diagLeftXor (t : Nat) (p : Int) : Nat → Bool
  | 0 => false
  | k + 1 => xor (cell t (p + (k : Int) - 1)) (diagLeftXor (t + 1) p k)

/-- Whenever the `k` intermediate diagonal gates `cell (t + j) (p + k - 1 - j)` (`0 ≤ j < k`) are
white, `cell (t + k) p` equals `xor (diagLeftXor t p k) (cell t (p + k))`. -/
theorem white_gate_diagonal_chain (t : Nat) (p : Int) :
    ∀ k : Nat, (∀ j : Nat, j < k → cell (t + j) (p + ((k - 1 - j : Nat) : Int)) = false) →
      cell (t + k) p = xor (diagLeftXor t p k) (cell t (p + (k : Int)))
  | 0, _ => by simp [diagLeftXor]
  | k + 1, hgates => by
    have hg0 : cell t (p + (k : Int)) = false := by
      have := hgates 0 (by omega)
      simpa [show (k + 1 - 1 - 0 : Nat) = k by omega] using this
    have hstep : cell (t + 1) (p + (k : Int)) =
        xor (cell t (p + (k : Int) - 1)) (cell t (p + ((k + 1 : Nat) : Int))) := by
      show rule (cell t (p + (k : Int) - 1)) (cell t (p + (k : Int))) (cell t (p + (k : Int) + 1)) = _
      rw [hg0, show p + (k : Int) + 1 = p + ((k + 1 : Nat) : Int) by omega]
      cases cell t (p + (k : Int) - 1) <;> cases cell t (p + ((k + 1 : Nat) : Int)) <;> rfl
    have ih := white_gate_diagonal_chain (t + 1) p k (fun j hj => by
      have := hgates (j + 1) (by omega)
      rwa [show t + (j + 1) = (t + 1) + j by omega,
           show (k + 1 - 1 - (j + 1) : Nat) = k - 1 - j by omega] at this)
    rw [show t + (k + 1) = (t + 1) + k by omega, ih, hstep]
    conv => rhs; unfold diagLeftXor
    cases diagLeftXor (t + 1) p k <;>
      cases cell t (p + (k : Int) - 1) <;>
      cases cell t (p + ((k + 1 : Nat) : Int)) <;> rfl

private theorem diagLeftXor_ep (T P φ : Nat) :
    ∀ k : Nat,
      (∀ j : Nat, j < k →
        EventuallyPeriodic (fun m => cell (T + P * m + φ + j) (1 + ((k - 1 - j : Nat) : Int) - 1))) →
      EventuallyPeriodic (fun m => diagLeftXor (T + P * m + φ) 1 k)
  | 0, _ => ⟨0, 1, by decide, fun _ _ => rfl⟩
  | k + 1, hleft => by
    have h0 : EventuallyPeriodic (fun m => cell (T + P * m + φ) (1 + (k : Int) - 1)) := by
      have := hleft 0 (by omega)
      simpa [show (k + 1 - 1 - 0 : Nat) = k by omega] using this
    have ih := diagLeftXor_ep T P (φ + 1) k (fun j hj => by
      have hfn :
          (fun m => cell (T + P * m + (φ + 1) + j) (1 + ((k - 1 - j : Nat) : Int) - 1)) =
          (fun m => cell (T + P * m + φ + (j + 1)) (1 + (((k + 1) - 1 - (j + 1) : Nat) : Int) - 1)) := by
        funext m
        have ha : T + P * m + (φ + 1) + j = T + P * m + φ + (j + 1) := by omega
        have hb : (1 : Int) + ((k - 1 - j : Nat) : Int) - 1 =
            1 + (((k + 1) - 1 - (j + 1) : Nat) : Int) - 1 := by omega
        rw [ha, hb]
      rw [hfn]
      exact hleft (j + 1) (by omega))
    have ih' : EventuallyPeriodic (fun m => diagLeftXor (T + P * m + φ + 1) 1 k) := by
      have hfn2 :
          (fun m => diagLeftXor (T + P * m + φ + 1) 1 k) =
          (fun m => diagLeftXor (T + P * m + (φ + 1)) 1 k) := by
        funext m
        have ha2 : T + P * m + φ + 1 = T + P * m + (φ + 1) := by omega
        rw [ha2]
      rw [hfn2]; exact ih
    exact ep_xor_of_ep h0 ih'

private theorem center_periodic_col_neg1_not_ep (T P : Nat) (hP : 0 < P)
    (hc : ∀ t : Nat, T ≤ t → center (t + P) = center t) :
    ¬ EventuallyPeriodic (fun t => cell t (-1)) := by
  intro hep
  let T₁ := T + P
  have hT₁_pos : 1 ≤ T₁ := by dsimp [T₁]; omega
  have hep_shift : EventuallyPeriodic (fun u => cell (T₁ + u) (-1)) := by
    have heq : (fun u => cell (T₁ + u) (-1)) = (fun u => cell (u + T₁) (-1)) := by
      funext u; rw [Nat.add_comm]
    rw [heq]
    exact (eventuallyPeriodic_shift_iff T₁).2 hep
  let Jc : Nat → Bool := fun u => center (T₁ + u) && center (T₁ + u + 1)
  have hJc : EventuallyPeriodic Jc := by
    refine ⟨0, P, hP, fun u _ => ?_⟩
    dsimp only [Jc]
    rw [show T₁ + (u + P) = (T₁ + u) + P by omega,
        show (T₁ + u) + P + 1 = (T₁ + u + 1) + P by omega,
        hc (T₁ + u) (by dsimp [T₁]; omega),
        hc (T₁ + u + 1) (by dsimp [T₁]; omega)]
  have hsrow_ep : EventuallyPeriodic (fun u => srow Jc (leftRow T₁) u 1) := by
    have heq : (fun u => srow Jc (leftRow T₁) u 1) = (fun u => cell (T₁ + u) (-1)) := by
      funext u; exact (cell_eq_srow_center T₁ u 1 (Nat.le_refl 1)).symm
    rwa [heq]
  have hedge : leftRow T₁ T₁ = true := by
    show cell T₁ (-(T₁ : Int)) = true
    exact cell_left_edge T₁
  exact srow_col_not_eventually_periodic hT₁_pos hedge (leftRow_fin T₁) hJc 1 (Nat.le_refl 1) hsrow_ep

/-- If `center` has period `P` from `T`, the `r` diagonal gates from `(T + P * m + φ, r - 1)` down to
`(T + P * m + φ + (r - 1), 0)` are eventually white with eventually periodic left-neighbor
subsequences, and the `P - 1` complementary modulo-`P` phases of `cell · (-1)` are eventually
periodic, then `m ↦ cell (T + P * m + φ) r` at eastern column `+r` cannot be eventually periodic. -/
theorem parametric_k_stage_eastern_relay (T P φ r : Nat) (hP : 1 ≤ P) (hr : 1 ≤ r)
    (hc : ∀ t : Nat, T ≤ t → center (t + P) = center t)
    (hgates : ∃ M₀ : Nat, ∀ m : Nat, M₀ ≤ m →
      (∀ j : Nat, j < r - 1 →
        cell (T + P * m + φ + j) (((r - 1 - j : Nat) : Int)) = false) ∧
      center (T + P * m + φ + (r - 1)) = false)
    (hleft_ep : ∀ j : Nat, j < r - 1 →
      EventuallyPeriodic (fun m => cell (T + P * m + φ + j) (((r - 2 - j : Nat) : Int))))
    (hother : ∀ ψ : Nat, ψ < P → ψ ≠ (φ + (r - 1)) % P →
      EventuallyPeriodic (fun m => cell (T + P * m + ψ) (-1))) :
    (∃ M₀ : Nat, ∀ m : Nat, M₀ ≤ m →
      cell (T + P * m + φ + (r - 1)) (-1) =
        xor (xor (center (T + P * m + φ + r)) (diagLeftXor (T + P * m + φ) 1 (r - 1)))
            (cell (T + P * m + φ) (r : Int))) ∧
    ¬ EventuallyPeriodic (fun m => cell (T + P * m + φ) (r : Int)) := by
  obtain ⟨M₀, hM₀⟩ := hgates
  have hrel : ∀ m : Nat, M₀ ≤ m →
      cell (T + P * m + φ + (r - 1)) (-1) =
        xor (xor (center (T + P * m + φ + r)) (diagLeftXor (T + P * m + φ) 1 (r - 1)))
            (cell (T + P * m + φ) (r : Int)) := by
    intro m hm
    obtain ⟨hge, hc0⟩ := hM₀ m hm
    have hch := white_gate_diagonal_chain (T + P * m + φ) 1 (r - 1) (fun j hj => by
      have := hge j hj
      rwa [show (1 : Int) + ((r - 1 - 1 - j : Nat) : Int) = ((r - 1 - j : Nat) : Int) by omega])
    rw [show 1 + ((r - 1 : Nat) : Int) = (r : Int) by omega] at hch
    have hm1 := col_m1 (T + P * m + φ + (r - 1))
    have hc0' : cell (T + P * m + φ + (r - 1)) 0 = false := hc0
    have hc1_next : cell (T + P * m + φ + (r - 1) + 1) 0 = center (T + P * m + φ + r) := by
      show cell (T + P * m + φ + (r - 1) + 1) 0 = cell (T + P * m + φ + r) 0
      congr 1; omega
    rw [hm1, hc0', Bool.false_or, hc1_next, hch]
    cases center (T + P * m + φ + r) <;>
      cases diagLeftXor (T + P * m + φ) 1 (r - 1) <;>
      cases cell (T + P * m + φ) (r : Int) <;> rfl
  refine ⟨⟨M₀, hrel⟩, fun hep_r => ?_⟩
  have hdiag_ep : EventuallyPeriodic (fun m => diagLeftXor (T + P * m + φ) 1 (r - 1)) :=
    diagLeftXor_ep T P φ (r - 1) (fun j hj => by
      have := hleft_ep j hj
      simpa [show (1 : Int) + ((r - 1 - 1 - j : Nat) : Int) - 1 = ((r - 2 - j : Nat) : Int) by omega]
        using this)
  have hc_next_ep : EventuallyPeriodic (fun m => center (T + P * m + φ + r)) := by
    refine ⟨0, 1, by decide, fun m _ => ?_⟩
    dsimp only
    rw [show T + P * (m + 1) + φ + r = (T + P * m + φ + r) + P by
      rw [Nat.mul_add, Nat.mul_one]; omega]
    exact hc (T + P * m + φ + r) (by omega)
  have hpar_ep := ep_xor_of_ep hc_next_ep hdiag_ep
  have hcomb_ep := ep_xor_of_ep hpar_ep hep_r
  obtain ⟨Tc, Qc, hQc, hpc⟩ := hcomb_ep
  let ψ₀ := (φ + (r - 1)) % P
  let q₀ := (φ + (r - 1)) / P
  have hψ₀_shift : EventuallyPeriodic (fun m => cell (T + P * (m + q₀) + ψ₀) (-1)) := by
    refine ⟨max M₀ Tc, Qc, hQc, fun m hm => ?_⟩
    dsimp only
    have e1 : T + P * (m + Qc + q₀) + ψ₀ = T + P * (m + Qc) + φ + (r - 1) := by
      dsimp [q₀, ψ₀]
      have := Nat.div_add_mod (φ + (r - 1)) P
      rw [Nat.mul_add]; omega
    have e2 : T + P * (m + q₀) + ψ₀ = T + P * m + φ + (r - 1) := by
      dsimp [q₀, ψ₀]
      have := Nat.div_add_mod (φ + (r - 1)) P
      rw [Nat.mul_add]; omega
    rw [e1, e2, hrel (m + Qc) (by omega), hrel m (by omega)]
    exact hpc m (by omega)
  have hψ₀_ep : EventuallyPeriodic (fun m => cell (T + P * m + ψ₀) (-1)) :=
    (eventuallyPeriodic_shift_iff (f := fun n => cell (T + P * n + ψ₀) (-1)) q₀).1 hψ₀_shift
  have hall_ep : EventuallyPeriodic (fun t => cell t (-1)) :=
    (eventuallyPeriodic_of_all_phases (fun t => cell t (-1)) T P (by omega)).2 (fun ψ hψ => by
      by_cases he : ψ = ψ₀
      · subst he; exact hψ₀_ep
      · exact hother ψ hψ he)
  exact center_periodic_col_neg1_not_ep T P (by omega) hc hall_ep

/-- When the intermediate left-neighbor inputs along the `r`-step diagonal are eventually constant in
`m`, eastern column `+r` at phase `φ` relays into western column `-1` with a fixed Boolean polarity `pol`. -/
theorem parametric_k_stage_constant_gate_relay (T P φ r : Nat) (hP : 1 ≤ P) (hr : 1 ≤ r)
    (hc : ∀ t : Nat, T ≤ t → center (t + P) = center t)
    (hgates : ∃ M₀ : Nat, ∀ m : Nat, M₀ ≤ m →
      (∀ j : Nat, j < r - 1 →
        cell (T + P * m + φ + j) (((r - 1 - j : Nat) : Int)) = false ∧
        cell (T + P * m + φ + j) (((r - 2 - j : Nat) : Int)) =
          cell (T + P * M₀ + φ + j) (((r - 2 - j : Nat) : Int))) ∧
      center (T + P * m + φ + (r - 1)) = false)
    (hother : ∀ ψ : Nat, ψ < P → ψ ≠ (φ + (r - 1)) % P →
      EventuallyPeriodic (fun m => cell (T + P * m + ψ) (-1))) :
    (∃ (M₀ : Nat) (pol : Bool), ∀ m : Nat, M₀ ≤ m →
      cell (T + P * m + φ + (r - 1)) (-1) = xor pol (cell (T + P * m + φ) (r : Int))) ∧
    ¬ EventuallyPeriodic (fun m => cell (T + P * m + φ) (r : Int)) := by
  obtain ⟨M₀, hM₀⟩ := hgates
  have hdiag_const : ∀ k : Nat, k ≤ r - 1 → ∀ m : Nat, M₀ ≤ m →
      diagLeftXor (T + P * m + (φ + (r - 1 - k))) 1 k =
        diagLeftXor (T + P * M₀ + (φ + (r - 1 - k))) 1 k := by
    intro k
    induction k with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro hk m hm
      unfold diagLeftXor
      have hj : r - 1 - (k + 1) < r - 1 := by omega
      have hleft_eq := ((hM₀ m hm).1 (r - 1 - (k + 1)) hj).2
      have harg1 : T + P * m + (φ + (r - 1 - (k + 1))) = T + P * m + φ + (r - 1 - (k + 1)) := by omega
      have harg2 : T + P * M₀ + (φ + (r - 1 - (k + 1))) = T + P * M₀ + φ + (r - 1 - (k + 1)) := by omega
      have hcol : (1 : Int) + (k : Int) - 1 = ((r - 2 - (r - 1 - (k + 1)) : Nat) : Int) := by omega
      rw [harg1, harg2, hcol, hleft_eq]
      have hnext1 : T + P * m + φ + (r - 1 - (k + 1)) + 1 = T + P * m + (φ + (r - 1 - k)) := by omega
      have hnext2 : T + P * M₀ + φ + (r - 1 - (k + 1)) + 1 = T + P * M₀ + (φ + (r - 1 - k)) := by omega
      rw [hnext1, hnext2, ih (by omega) m hm]
  have hc_const : ∀ m : Nat, center (T + P * m + φ + r) = center (T + φ + r) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show T + P * (m + 1) + φ + r = (T + P * m + φ + r) + P by
        rw [Nat.mul_add, Nat.mul_one]; omega,
        hc (T + P * m + φ + r) (by omega), ih]
  have hmain := parametric_k_stage_eastern_relay T P φ r hP hr hc
    ⟨M₀, fun m hm => ⟨fun j hj => ((hM₀ m hm).1 j hj).1, (hM₀ m hm).2⟩⟩
    (fun j hj => ⟨M₀, 1, by decide, fun m hm => by
      dsimp only
      rw [((hM₀ (m + 1) (by omega)).1 j hj).2, ((hM₀ m hm).1 j hj).2]⟩)
    hother
  obtain ⟨M₁, hrel₁⟩ := hmain.1
  let M₂ := max M₀ M₁
  let pol := xor (center (T + φ + r)) (diagLeftXor (T + P * M₀ + φ) 1 (r - 1))
  refine ⟨⟨M₂, pol, fun m hm => ?_⟩, hmain.2⟩
  rw [hrel₁ m (by dsimp [M₂] at hm; omega), hc_const m]
  have hd := hdiag_const (r - 1) (Nat.le_refl _) m (by dsimp [M₂] at hm; omega)
  simp only [Nat.sub_self, Nat.add_zero] at hd
  rw [hd]


/-! ### Section 4: Period-4 `0111^∞` Local `no11`/`no00` Law, All-Necklace Column Non-Constancy, and Unified Cross-Center Synthesis -/

/-- At any tick `t`, if `cell t 0 = false` and `cell (t + 1) 0 = cell (t + 2) 0 = cell (t + 3) 0 = true`,
then `cell t 1 = true` forces `cell (t + 4) 1 = false` regardless of all cells outside `[t, t + 3]`. -/
theorem local_window_0111_no11_pos1 (t : Nat)
    (h0 : cell t 0 = false) (h1 : cell (t + 1) 0 = true)
    (h2 : cell (t + 2) 0 = true) (h3 : cell (t + 3) 0 = true)
    (hc1 : cell t 1 = true) :
    cell (t + 4) 1 = false := by
  have step1 : cell (t + 1) 1 = true := by
    show rule (cell t 0) (cell t 1) (cell t 2) = true
    rw [h0, hc1]; rfl
  have step2 : cell (t + 2) 1 = false := by
    show rule (cell (t + 1) 0) (cell (t + 1) 1) (cell (t + 1) 2) = false
    rw [h1, step1]; rfl
  cases hb : cell (t + 2) 2
  · have step3 : cell (t + 3) 1 = true := by
      show rule (cell (t + 2) 0) (cell (t + 2) 1) (cell (t + 2) 2) = true
      rw [h2, step2, hb]; rfl
    show rule (cell (t + 3) 0) (cell (t + 3) 1) (cell (t + 3) 2) = false
    rw [h3, step3]; rfl
  · have step3_1 : cell (t + 3) 1 = false := by
      show rule (cell (t + 2) 0) (cell (t + 2) 1) (cell (t + 2) 2) = false
      rw [h2, step2, hb]; rfl
    have step3_2 : cell (t + 3) 2 = true := by
      show rule (cell (t + 2) 1) (cell (t + 2) 2) (cell (t + 2) 3) = true
      rw [step2, hb]; rfl
    show rule (cell (t + 3) 0) (cell (t + 3) 1) (cell (t + 3) 2) = false
    rw [h3, step3_1, step3_2]; rfl

/-- Under `0111^∞` from `T`, column `+1` on white ticks is non-eventually-periodic with no adjacent black pairs after the first block, and column `-1` has no adjacent white pairs. -/
theorem eastern_col1_relay_and_no11_0111 (T : Nat)
    (h : ∀ t : Nat, T ≤ t → cell t 0 = wordAt w0111 (t - T)) :
    (∀ m : Nat, cell (T + 4 * m) (-1) = !cell (T + 4 * m) 1) ∧
    (∀ m : Nat, cell (T + 4 * m) 1 = true → cell (T + 4 * (m + 1)) 1 = false) ∧
    (∀ m : Nat, cell (T + 4 * m) (-1) = false → cell (T + 4 * (m + 1)) (-1) = true) ∧
    (∀ m : Nat, 1 ≤ m →
      ¬ (cell (T + 4 * m) 1 = true ∧ cell (T + 4 * m) 2 = true ∧ cell (T + 4 * m) 3 = false)) ∧
    ¬ EventuallyPeriodic (fun m => cell (T + 4 * m) 1) := by
  have hexp : ∀ t : Nat, T ≤ t → cell t 0 = decide (1 ≤ (t - T) % 4) := by
    intro t ht; rw [h t ht, wordAt_0111]
  have hm1_all := column_m1_0111 T hexp
  have hanti : ∀ m : Nat, cell (T + 4 * m) (-1) = !cell (T + 4 * m) 1 := fun m =>
    (hm1_all (T + 4 * m) (by omega)).1 (by omega)
  have hno11 : ∀ m : Nat, cell (T + 4 * m) 1 = true → cell (T + 4 * (m + 1)) 1 = false := by
    intro m hc1
    have e := local_window_0111_no11_pos1 (T + 4 * m)
      (by rw [hexp (T + 4 * m) (by omega)]; simp)
      (by rw [hexp (T + 4 * m + 1) (by omega)]; simp [show (T + 4 * m + 1 - T) % 4 = 1 by omega])
      (by rw [hexp (T + 4 * m + 2) (by omega)]; simp [show (T + 4 * m + 2 - T) % 4 = 2 by omega])
      (by rw [hexp (T + 4 * m + 3) (by omega)]; simp [show (T + 4 * m + 3 - T) % 4 = 3 by omega])
      hc1
    rwa [show (T + 4 * m) + 4 = T + 4 * (m + 1) by omega] at e
  have hno00 : ∀ m : Nat, cell (T + 4 * m) (-1) = false → cell (T + 4 * (m + 1)) (-1) = true := by
    intro m hm0
    rw [hanti m] at hm0
    have hc1 : cell (T + 4 * m) 1 = true := by
      revert hm0; cases cell (T + 4 * m) 1 <;> decide
    rw [hanti (m + 1), hno11 m hc1]; rfl
  have hforb110 : ∀ m : Nat, 1 ≤ m →
      ¬ (cell (T + 4 * m) 1 = true ∧ cell (T + 4 * m) 2 = true ∧ cell (T + 4 * m) 3 = false) := by
    intro m hm ⟨e1, e2, e3⟩
    let τ := T + 4 * (m - 1) + 3
    have hτ : τ + 1 = T + 4 * m := by dsimp [τ]; omega
    have hc0_τ : cell τ 0 = true := by
      rw [hexp τ (by dsimp [τ]; omega)]
      simp [show (τ - T) % 4 = 3 by dsimp [τ]; omega]
    rw [← hτ] at e1 e2 e3
    change rule (cell τ 0) (cell τ 1) (cell τ 2) = true at e1
    change rule (cell τ 1) (cell τ 2) (cell τ 3) = true at e2
    change rule (cell τ 2) (cell τ 3) (cell τ 4) = false at e3
    rw [hc0_τ] at e1
    revert e1 e2 e3
    cases cell τ 1 <;> cases cell τ 2 <;> cases cell τ 3 <;> cases cell τ 4 <;> decide
  have hc_per : ∀ t : Nat, T ≤ t → center (t + 4) = center t := by
    intro t ht
    show cell (t + 4) 0 = cell t 0
    rw [hexp (t + 4) (by omega), hexp t ht, show (t + 4 - T) % 4 = (t - T) % 4 by omega]
  have hnot_ep : ¬ EventuallyPeriodic (fun m => cell (T + 4 * m) 1) := by
    refine (parametric_k_stage_constant_gate_relay T 4 0 1 (by decide) (by decide) hc_per
      ⟨0, fun m _ => ⟨fun _ hj => by omega, ?_⟩⟩ ?_).2
    · show cell (T + 4 * m + 0 + 0) 0 = false
      simp only [Nat.add_zero]
      rw [hexp (T + 4 * m) (by omega)]
      simp
    · intro ψ hψ hne
      have hne0 : ψ ≠ 0 := by simpa using hne
      rcases (by omega : ψ = 1 ∨ ψ = 2 ∨ ψ = 3) with rfl | rfl | rfl
      · exact ⟨0, 1, by decide, fun m _ => by
          dsimp only
          rw [(hm1_all (T + 4 * (m + 1) + 1) (by omega)).2.1 (by omega),
              (hm1_all (T + 4 * m + 1) (by omega)).2.1 (by omega)]⟩
      · exact ⟨0, 1, by decide, fun m _ => by
          dsimp only
          rw [(hm1_all (T + 4 * (m + 1) + 2) (by omega)).2.2.1 (by omega),
              (hm1_all (T + 4 * m + 2) (by omega)).2.2.1 (by omega)]⟩
      · exact ⟨0, 1, by decide, fun m _ => by
          dsimp only
          rw [(hm1_all (T + 4 * (m + 1) + 3) (by omega)).2.2.2 (by omega),
              (hm1_all (T + 4 * m + 3) (by omega)).2.2.2 (by omega)]⟩
  exact ⟨hanti, hno11, hno00, hforb110, hnot_ep⟩

private def valid0111No00 (ph : Nat) (prevZero : Bool) (mask : Nat) : Bool :=
  if ph = 0 then !(prevZero && !mask.testBit 0)
  else if ph = 1 then !mask.testBit 0
  else if ph = 2 then !mask.testBit 0
  else mask.testBit 0

private def pinStep0111 (k : Nat) (b : Bool) (ph mask : Nat) : Nat :=
  pk (fun i =>
    if i = 0 then
      xor (if k = 2 then b else mask.testBit 1)
          (xor (mask.testBit 0) (decide (ph = 1 || ph = 2)))
    else
      xor (if i + 2 = k then b else mask.testBit (i + 1))
          (mask.testBit i || mask.testBit (i - 1))) (k - 1)

private def survives0111No00 (k : Nat) (b : Bool) : Nat → Nat → Bool → Nat → Bool
  | 0, _, _, _ => true
  | n + 1, ph, prevZero, mask =>
      valid0111No00 ph prevZero mask &&
        survives0111No00 k b n ((ph + 1) % 4)
          (if ph = 0 then !mask.testBit 0 else prevZero)
          (pinStep0111 k b ph mask)

private theorem pinned0111No00_dies_le_6 :
    ∀ k : Fin 5, ∀ m : Fin 32,
      survives0111No00 (k.val + 2) true 12 0 false (m.val % 2 ^ (k.val + 1)) = false := by
  decide +kernel

private def encRow0111 (L : Nat → Bool) (t w : Nat) : Nat :=
  pk (fun i => srow J0111 L t (i + 1)) w

private theorem encRow0111_step_pinned (L : Nat → Bool) (k t : Nat) (b : Bool)
    (hk2 : 2 ≤ k) (hpin : srow J0111 L t k = b) :
    pinStep0111 k b (t % 4) (encRow0111 L t (k - 1)) = encRow0111 L (t + 1) (k - 1) := by
  apply Nat.eq_of_testBit_eq; intro i
  unfold pinStep0111
  conv => lhs; rw [pk_bit]
  conv => rhs; unfold encRow0111; rw [pk_bit]
  by_cases hi : i < k - 1
  · simp only [hi, decide_true, Bool.true_and]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte, encRow0111, pk_bit, show 0 < k - 1 by omega, decide_true, Bool.true_and]
      rw [srow_succ_one]
      have hJ : J0111 t = decide (t % 4 = 1 || t % 4 = 2) := by
        unfold J0111
        rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with e | e | e | e <;>
          simp [e]
      rw [hJ]
      by_cases hk_eq2 : k = 2
      · subst hk_eq2; simp [hpin]
      · simp [hk_eq2, show 1 < k - 1 by omega]
    · simp only [hi0, ↓reduceIte, encRow0111, pk_bit, hi, show i - 1 < k - 1 by omega,
                 decide_true, Bool.true_and, show (i - 1) + 1 = i by omega]
      rw [srow_succ_ge_two J0111 L t (i + 1) (by omega), show (i + 1) - 1 = i by omega]
      by_cases hitop : i + 2 = k
      · rw [show i + 1 + 1 = k by omega]; simp [hpin]
      · simp [hitop, show i + 1 < k - 1 by omega]
  · simp [hi]

private theorem survives0111No00_of_pinned (L : Nat → Bool) (k : Nat) (hk2 : 2 ≤ k) :
    ∀ n t : Nat, ∀ prevZero : Bool,
      4 ≤ t →
      (prevZero = true → (t - (t % 4)) ≥ 4 ∧ srow J0111 L (t - (t % 4) - 4) 1 = false ∧ t % 4 = 0 ∨
                         t % 4 ≠ 0 ∧ srow J0111 L (t - (t % 4)) 1 = false) →
      (∀ j : Nat, j < n →
        srow J0111 L (t + j) k = true ∧
        fits (colPattern w0111) ((t + j) % 4) (srow J0111 L (t + j) 1) = true ∧
        ((t + j) % 4 = 0 → srow J0111 L (t + j - 4) 1 = false → srow J0111 L (t + j) 1 = true)) →
      survives0111No00 k true n (t % 4) prevZero (encRow0111 L t (k - 1)) = true
  | 0, _, _, _, _, _ => rfl
  | n + 1, t, prevZero, ht4, hpz, h => by
    unfold survives0111No00
    obtain ⟨hp0, hf0, hno0⟩ := h 0 (by omega)
    rw [Nat.add_zero] at hp0 hf0 hno0
    have hv : valid0111No00 (t % 4) prevZero (encRow0111 L t (k - 1)) = true := by
      unfold valid0111No00 encRow0111
      rw [pk_bit]
      simp only [show 0 < k - 1 by omega, decide_true, Bool.true_and, Nat.zero_add]
      rw [fits_0011 w0111 (Or.inr rfl)] at hf0
      rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with e | e | e | e
      · simp only [e, ↓reduceIte]
        cases hpv : prevZero
        · rfl
        · rcases hpz hpv with ⟨_, hprev, _⟩ | ⟨hne, _⟩
          · rw [e, Nat.sub_zero] at hprev
            have hc1_true := hno0 e hprev
            simp [hc1_true]
          · exact absurd e hne
      · simp only [e, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, beq_iff_eq] at hf0 ⊢
        simp [hf0]
      · simp only [e, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
                   ↓reduceIte, beq_iff_eq] at hf0 ⊢
        simp [hf0]
      · simp only [e, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
                   show (3 : Nat) ≠ 2 by decide, ↓reduceIte, beq_iff_eq] at hf0 ⊢
        exact hf0
    rw [hv, Bool.true_and, encRow0111_step_pinned L k t true hk2 hp0,
        show (t % 4 + 1) % 4 = (t + 1) % 4 by omega]
    refine survives0111No00_of_pinned L k hk2 n (t + 1)
      (if t % 4 = 0 then !(encRow0111 L t (k - 1)).testBit 0 else prevZero)
      (by omega) ?_ (fun j hj => by
        rw [show (t + 1) + j = t + (j + 1) by omega]
        exact h (j + 1) (by omega))
    intro hnext_pz
    rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with e | e | e | e
    · simp only [e, ↓reduceIte, encRow0111, pk_bit, show 0 < k - 1 by omega,
                 decide_true, Bool.true_and, Nat.zero_add, Bool.not_eq_true'] at hnext_pz
      right
      refine ⟨by omega, ?_⟩
      rwa [show (t + 1) - ((t + 1) % 4) = t by omega]
    · simp only [e, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hnext_pz
      rcases hpz hnext_pz with ⟨_, _, h0⟩ | ⟨_, hprev⟩
      · omega
      · right; refine ⟨by omega, ?_⟩
        rwa [show (t + 1) - ((t + 1) % 4) = t - (t % 4) by omega]
    · simp only [e, show (2 : Nat) ≠ 0 by decide, ↓reduceIte] at hnext_pz
      rcases hpz hnext_pz with ⟨_, _, h0⟩ | ⟨_, hprev⟩
      · omega
      · right; refine ⟨by omega, ?_⟩
        rwa [show (t + 1) - ((t + 1) % 4) = t - (t % 4) by omega]
    · simp only [e, show (3 : Nat) ≠ 0 by decide, ↓reduceIte] at hnext_pz
      rcases hpz hnext_pz with ⟨_, _, h0⟩ | ⟨_, hprev⟩
      · omega
      · left
        refine ⟨by omega, ?_, by omega⟩
        rwa [show (t + 1) - ((t + 1) % 4) - 4 = t - (t % 4) by omega]

private theorem no_const_col_0111_no00_le (L : Nat → Bool)
    (hskel : ∃ T₀ : Nat, ∀ t : Nat, T₀ ≤ t →
      fits (colPattern w0111) (t % 4) (srow J0111 L t 1) = true)
    (hno00 : ∃ T₁ : Nat, ∀ m : Nat, T₁ ≤ 4 * m →
      srow J0111 L (4 * m) 1 = false → srow J0111 L (4 * (m + 1)) 1 = true) :
    ∀ K k : Nat, 1 ≤ k → k ≤ K →
      ¬ (∃ T : Nat, ∃ b : Bool, ∀ t : Nat, T ≤ t → srow J0111 L t k = b) := by
  intro K
  induction K with
  | zero => intro k hk1 hk0; omega
  | succ K ih =>
    intro k hk1 hkK
    by_cases hlt : k ≤ K
    · exact ih k hk1 hlt
    · have hke : k = K + 1 := by omega
      subst hke
      rintro ⟨T, b, hT⟩
      obtain ⟨T₀, hT₀⟩ := hskel
      obtain ⟨T₁, hT₁⟩ := hno00
      rcases K with _ | m
      · let t₁ := 4 * (max T T₀ + 1) + 2
        have f1 := hT₀ t₁ (by dsimp [t₁]; omega)
        have f2 := hT₀ (t₁ + 1) (by dsimp [t₁]; omega)
        rw [show t₁ % 4 = 2 by dsimp [t₁]; omega, fits_0011 w0111 (Or.inr rfl)] at f1
        rw [show (t₁ + 1) % 4 = 3 by dsimp [t₁]; omega, fits_0011 w0111 (Or.inr rfl)] at f2
        have v1 : srow J0111 L t₁ 1 = false := by simpa using f1
        have v2 : srow J0111 L (t₁ + 1) 1 = true := by simpa using f2
        have e1 := hT t₁ (by dsimp [t₁]; omega)
        have e2 := hT (t₁ + 1) (by dsimp [t₁]; omega)
        rw [v1] at e1; rw [v2, ← e1] at e2; cases e2
      · cases b with
        | false =>
          rcases m with _ | r
          · let t₁ := 4 * (max T T₀ + 1) + 3
            have f3 := hT₀ t₁ (by dsimp [t₁]; omega)
            have f5 := hT₀ (t₁ + 2) (by dsimp [t₁]; omega)
            rw [show t₁ % 4 = 3 by dsimp [t₁]; omega, fits_0011 w0111 (Or.inr rfl)] at f3
            rw [show (t₁ + 2) % 4 = 1 by dsimp [t₁]; omega, fits_0011 w0111 (Or.inr rfl)] at f5
            have v3 : srow J0111 L t₁ 1 = true := by simpa using f3
            have v5 : srow J0111 L (t₁ + 2) 1 = false := by simpa using f5
            have c2_3 := hT t₁ (by dsimp [t₁]; omega)
            have c2_4 := hT (t₁ + 1) (by dsimp [t₁]; omega)
            rw [srow_inv_two J0111 L t₁, v3,
                show J0111 t₁ = false by unfold J0111; simp [show t₁ % 4 = 3 by dsimp [t₁]; omega]] at c2_3
            rw [srow_inv_two J0111 L (t₁ + 1), show (t₁ + 1) + 1 = t₁ + 2 by omega, v5,
                show J0111 (t₁ + 1) = false by unfold J0111; simp [show (t₁ + 1) % 4 = 0 by dsimp [t₁]; omega]] at c2_4
            revert c2_3 c2_4
            cases srow J0111 L (t₁ + 1) 1 <;> decide
          · have hmono : ∀ t : Nat, T ≤ t → srow J0111 L t (r + 2) = true →
                ∀ n : Nat, srow J0111 L (t + n) (r + 2) = true := by
              intro t ht h1 n
              induction n with
              | zero => rwa [Nat.add_zero]
              | succ n ihn =>
                rw [show t + (n + 1) = (t + n) + 1 by omega,
                    srow_succ_ge_two J0111 L (t + n) (r + 2) (by omega),
                    hT (t + n) (by omega), ihn, Bool.true_or]
                rfl
            by_cases hex : ∃ t : Nat, T ≤ t ∧ srow J0111 L t (r + 2) = true
            · obtain ⟨T₂, hT₂, ht2⟩ := hex
              exact ih (r + 2) (by omega) (by omega) ⟨T₂, true, fun t ht => by
                have := hmono T₂ hT₂ ht2 (t - T₂)
                rwa [show T₂ + (t - T₂) = t by omega] at this⟩
            · exact ih (r + 2) (by omega) (by omega) ⟨T, false, fun t ht => by
                cases hs : srow J0111 L t (r + 2)
                · rfl
                · exact absurd ⟨t, ht, hs⟩ hex⟩
        | true =>
          by_cases hle6 : m + 2 ≤ 6
          · let t₁ := 4 * (max T (max T₀ T₁) + 2)
            have hsurv := survives0111No00_of_pinned L (m + 2) (by omega) 12 t₁ false
              (by dsimp [t₁]; omega) (fun h => by cases h)
              (fun j _ => ⟨hT (t₁ + j) (by dsimp [t₁]; omega),
                hT₀ (t₁ + j) (by dsimp [t₁]; omega),
                fun hmod hprev => by
                  let q := (t₁ + j) / 4 - 1
                  have he1 : t₁ + j - 4 = 4 * q := by dsimp [q, t₁] at hmod ⊢; omega
                  have he2 : t₁ + j = 4 * (q + 1) := by dsimp [q, t₁] at hmod ⊢; omega
                  rw [he1] at hprev
                  rw [he2]
                  exact hT₁ q (by dsimp [q, t₁] at hmod ⊢; omega) hprev⟩)
            rw [show t₁ % 4 = 0 by dsimp [t₁]; omega] at hsurv
            have hlt_enc : encRow0111 L t₁ (m + 1) < 2 ^ (m + 1) := pk_lt_pow2 _ (m + 1)
            have h32 : encRow0111 L t₁ (m + 1) < 32 := by
              have : 2 ^ (m + 1) ≤ 32 := by
                rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with
                  rfl | rfl | rfl | rfl | rfl <;> decide
              omega
            have hdie := pinned0111No00_dies_le_6 ⟨m, by omega⟩ ⟨encRow0111 L t₁ (m + 1), h32⟩
            dsimp only at hdie
            rw [Nat.mod_eq_of_lt hlt_enc, show m + 1 = (m + 2) - 1 by omega] at hdie
            rw [hsurv] at hdie; cases hdie
          · have h7 : 7 ≤ m + 2 := by omega
            have hdesc := srow_pinned_true_descends_ge_7 J0111 L (m + 2) T h7 hT
            exact ih m (by omega) (by omega) ⟨T + 9, true, hdesc⟩

private def stream0111AllZero (t : Nat) : Bool := decide (t % 4 = 3)

private theorem srecon_0111_allZero_ge_3 :
    ∀ m : Nat,
      (∀ t : Nat, srecon J0111 stream0111AllZero (2 * m + 3) t = true) ∧
      (∀ t : Nat, srecon J0111 stream0111AllZero (2 * m + 4) t = false)
  | 0 => by
    have h3 : ∀ u : Nat, srecon J0111 stream0111AllZero 3 u = true := by
      intro u
      show xor (srecon J0111 stream0111AllZero 2 (u + 1))
               (srecon J0111 stream0111AllZero 2 u || srecon J0111 stream0111AllZero 1 u) = true
      simp only [srecon, stream0111AllZero, J0111]
      rcases (by omega : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3) with e | e | e | e <;>
        (have e1 : (u + 1) % 4 = (u % 4 + 1) % 4 := by omega
         have e2 : (u + 1 + 1) % 4 = (u % 4 + 2) % 4 := by omega
         rw [e2, e1, e]; decide)
    refine ⟨h3, fun t => ?_⟩
    show xor (srecon J0111 stream0111AllZero 3 (t + 1))
             (srecon J0111 stream0111AllZero 3 t || srecon J0111 stream0111AllZero 2 t) = false
    rw [h3 (t + 1), h3 t, Bool.true_or]; rfl
  | m + 1 => by
    obtain ⟨ihOdd, ihEven⟩ := srecon_0111_allZero_ge_3 m
    have hOdd : ∀ t : Nat, srecon J0111 stream0111AllZero (2 * (m + 1) + 3) t = true := by
      intro t
      have heq : 2 * (m + 1) + 3 = (2 * m + 2) + 3 := by omega
      rw [heq]
      show xor (srecon J0111 stream0111AllZero (2 * m + 4) (t + 1))
               (srecon J0111 stream0111AllZero (2 * m + 4) t ||
                srecon J0111 stream0111AllZero (2 * m + 3) t) = true
      rw [ihEven (t + 1), ihEven t, ihOdd t]; rfl
    have hEven : ∀ t : Nat, srecon J0111 stream0111AllZero (2 * (m + 1) + 4) t = false := by
      intro t
      have heq : 2 * (m + 1) + 4 = (2 * m + 3) + 3 := by omega
      rw [heq]
      show xor (srecon J0111 stream0111AllZero (2 * (m + 1) + 3) (t + 1))
               (srecon J0111 stream0111AllZero (2 * (m + 1) + 3) t ||
                srecon J0111 stream0111AllZero (2 * m + 4) t) = false
      rw [hOdd (t + 1), hOdd t, Bool.true_or]; rfl
    exact ⟨hOdd, hEven⟩

/-- The all-zero free-bit history `L = slam J0111 (fun t => decide (t % 4 = 3))` satisfies
`colPattern w0111` at every tick `t ∈ ℕ` (while violating `no00` via `c_1(4m) = false`), and
produces identically constant columns `srow J0111 L t k = decide (k % 2 = 1)` for all `k ≥ 3`. -/
theorem bare_0111_constant_wall_ge_3 :
    let L := slam J0111 (fun t => decide (t % 4 = 3))
    (∀ t : Nat, fits (colPattern w0111) (t % 4) (srow J0111 L t 1) = true) ∧
    (∀ m : Nat, srow J0111 L (4 * m) 1 = false) ∧
    (∀ t : Nat, srow J0111 L t 2 = decide (t % 2 = 1)) ∧
    (∀ k : Nat, 3 ≤ k → ∀ t : Nat, srow J0111 L t k = decide (k % 2 = 1)) := by
  dsimp only
  let L := slam J0111 stream0111AllZero
  have hL : slam J0111 (fun t => decide (t % 4 = 3)) = L := rfl
  rw [hL]
  have hc1 : ∀ t : Nat, srow J0111 L t 1 = stream0111AllZero t := (srealization J0111 _).1
  refine ⟨fun t => ?_, fun m => ?_, fun t => ?_, fun k hk t => ?_⟩
  · rw [hc1 t, fits_0011 w0111 (Or.inr rfl)]
    unfold stream0111AllZero
    rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with e | e | e | e <;>
      simp [e]
  · rw [hc1 (4 * m)]
    unfold stream0111AllZero
    simp [show (4 * m) % 4 = 0 by omega]
  · rw [shistory_eq_srecon J0111 L 2 t, funext hc1]
    simp only [srecon, stream0111AllZero, J0111]
    rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with e | e | e | e <;>
      (have e1 : (t + 1) % 4 = (t % 4 + 1) % 4 := by omega
       have ep : t % 2 = (t % 4) % 2 := by omega
       rw [e1, ep, e]; decide)
  · rw [shistory_eq_srecon J0111 L k t, funext hc1]
    let m := (k - 3) / 2
    rcases (by omega : k = 2 * m + 3 ∨ k = 2 * m + 4) with hke | hke
    · rw [hke, (srecon_0111_allZero_ge_3 m).1 t]
      simp [show (2 * m + 3) % 2 = 1 by omega]
    · rw [hke, (srecon_0111_allZero_ge_3 m).2 t]
      simp [show (2 * m + 4) % 2 = 0 by omega]

/-- Imposing the eastern-coupled `no00` law `c_1(4m) = false → c_1(4(m + 1)) = true` eliminates the
bare `0111^∞` constant-column wall and forbids all eventually constant columns `∀ k ≥ 1`. -/
theorem skeleton_0111_no00_no_eventually_const_col (L : Nat → Bool)
    (hskel : ∃ T₀ : Nat, ∀ t : Nat, T₀ ≤ t →
      fits (colPattern w0111) (t % 4) (srow J0111 L t 1) = true)
    (hno00 : ∃ T₁ : Nat, ∀ m : Nat, T₁ ≤ 4 * m →
      srow J0111 L (4 * m) 1 = false → srow J0111 L (4 * (m + 1)) 1 = true) :
    ∀ k : Nat, 1 ≤ k →
      ¬ (∃ T : Nat, ∃ b : Bool, ∀ t : Nat, T ≤ t → srow J0111 L t k = b) :=
  fun k hk => no_const_col_0111_no00_le L hskel hno00 k k hk (Nat.le_refl k)

/-- On `0111^∞` with no adjacent white boundary pairs, any difference at column `r ≥ 1` silent on `(c_{r+1}, c_{r+2})` equals `false` infinitely often. -/
theorem silent_defect_0111_no00_clears_infinitely_often (L₁ L₂ : Nat → Bool) (r : Nat) (hr : 1 ≤ r)
    (hskel : ∃ T₀ : Nat, ∀ t : Nat, T₀ ≤ t →
      fits (colPattern w0111) (t % 4) (srow J0111 L₁ t 1) = true)
    (hno00 : ∃ T₁ : Nat, ∀ m : Nat, T₁ ≤ 4 * m →
      srow J0111 L₁ (4 * m) 1 = false → srow J0111 L₁ (4 * (m + 1)) 1 = true)
    (h1 : ∀ t : Nat, srow J0111 L₁ t (r + 1) = srow J0111 L₂ t (r + 1))
    (h2 : ∀ t : Nat, srow J0111 L₁ t (r + 2) = srow J0111 L₂ t (r + 2)) :
    ∀ N : Nat, ∃ t : Nat, N ≤ t ∧ xorSilentDefect J0111 L₁ L₂ r t = false := by
  intro N
  refine Classical.byContradiction fun hno => ?_
  have hall_on : ∀ t : Nat, N ≤ t → xorSilentDefect J0111 L₁ L₂ r t = true := by
    intro t ht
    cases hsd : xorSilentDefect J0111 L₁ L₂ r t
    · exact absurd ⟨t, ht, hsd⟩ hno
    · rfl
  exact skeleton_0111_no00_no_eventually_const_col L₁ hskel hno00 (r + 1) (by omega)
    ⟨N, true, fun t ht => xor_silent_defect_black_shield J0111 L₁ L₂ r hr h1 h2 t (hall_on t ht)⟩

private theorem shift_phase_not_ep {T T' P φ' : Nat} {col : Int} (_hP : 0 < P) (hTT' : T ≤ T')
    (hnot : ¬ EventuallyPeriodic (fun m => cell (T' + P * m + φ') col)) :
    let φ := (T' + φ' - T) % P
    ¬ EventuallyPeriodic (fun m => cell (T + P * m + φ) col) := by
  intro φ hep
  let q := (T' + φ' - T) / P
  let g : Nat → Bool := fun n => cell (T + P * n + φ) col
  have hrew : (fun m => cell (T' + P * m + φ') col) = (fun m => g (m + q)) := by
    funext m
    dsimp [g, φ, q]
    rw [Nat.mul_add]
    have hdiv := Nat.div_add_mod (T' + φ' - T) P
    congr 1; omega
  rw [hrew, eventuallyPeriodic_shift_iff q] at hnot
  exact hnot hep

/-- Whenever `center` has period `4` from `T` onward (covering Period 1, Period 2, and all three
primitive Period-4 words `0001`, `0011`, `0111`), there exists a white phase `φ < 4`
(`∀ m, center (T + 4 * m + φ) = false`) such that `m ↦ cell (T + 4 * m + φ) 1` is not eventually periodic. -/
theorem center_period_four_white_phase_col1_aperiodic (T : Nat)
    (hper : ∀ t : Nat, T ≤ t → center (t + 4) = center t) :
    ∃ φ : Nat, φ < 4 ∧
      (∀ m : Nat, center (T + 4 * m + φ) = false) ∧
      ¬ EventuallyPeriodic (fun m => cell (T + 4 * m + φ) 1) := by
  have hper_mul : ∀ m r : Nat, center (T + 4 * m + r) = center (T + r) := by
    intro m
    induction m with
    | zero => intro r; simp
    | succ m ih =>
      intro r
      rw [show T + 4 * (m + 1) + r = (T + 4 * m + r) + 4 by omega,
          hper (T + 4 * m + r) (by omega), ih r]
  rcases periodic4_normalize (c := center) hper with hper2 | ⟨w, T', hw, hTT', _, htail⟩
  · have hne01 : center T ≠ center (T + 1) := by
      intro heq
      have hp1 : ∀ t : Nat, T ≤ t → center (t + 1) = center t := by
        intro t ht
        have hm : ∀ k : Nat, center (T + 2 * k) = center T ∧
                              center (T + 2 * k + 1) = center (T + 1) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            refine ⟨?_, ?_⟩
            · rw [show T + 2 * (k + 1) = (T + 2 * k) + 2 by omega,
                  hper2 (T + 2 * k) (by omega), ih.1]
            · rw [show T + 2 * (k + 1) + 1 = (T + 2 * k + 1) + 2 by omega,
                  hper2 (T + 2 * k + 1) (by omega), ih.2]
        have hval : ∀ u : Nat, T ≤ u → center u = center T := by
          intro u hu
          let k := (u - T) / 2
          rcases (by omega : u = T + 2 * k ∨ u = T + 2 * k + 1) with hu_eq | hu_eq
          · rw [hu_eq]; exact (hm k).1
          · rw [hu_eq, (hm k).2, heq]
        rw [hval (t + 1) (by omega), hval t ht]
      exact center_not_eventually_period_one ⟨T, hp1⟩
    have hex_w : ∃ φ₀ : Nat, φ₀ < 2 ∧ center (T + φ₀) = false ∧ center (T + φ₀ + 1) = true := by
      cases hc0 : center T <;> cases hc1 : center (T + 1)
      · exact absurd (hc0.trans hc1.symm) hne01
      · exact ⟨0, by decide, by simpa using hc0, by simpa using hc1⟩
      · refine ⟨1, by decide, hc1, ?_⟩
        rw [show T + 1 + 1 = T + 2 by omega, hper2 T (Nat.le_refl T), hc0]
      · exact absurd (hc0.trans hc1.symm) hne01
    obtain ⟨φ₀, hφ₀2, hcw, hcb⟩ := hex_w
    have h2_mul : ∀ k r : Nat, center (T + 2 * k + r) = center (T + r) := by
      intro k
      induction k with
      | zero => intro r; simp
      | succ k ih =>
        intro r
        rw [show T + 2 * (k + 1) + r = (T + 2 * k + r) + 2 by omega,
            hper2 (T + 2 * k + r) (by omega), ih r]
    have hnot2 : ¬ EventuallyPeriodic (fun k => cell (T + 2 * k + φ₀) 1) := by
      refine (parametric_k_stage_constant_gate_relay T 2 φ₀ 1 (by decide) (by decide) hper2
        ⟨0, fun k _ => ⟨fun _ hj => by omega, ?_⟩⟩ ?_).2
      · simp only [Nat.sub_self, Nat.add_zero]
        rw [h2_mul k φ₀, hcw]
      · intro ψ hψ hne
        have hψe : ψ = 1 - φ₀ := by dsimp at hne; omega
        subst hψe
        refine ⟨0, 1, by decide, fun k _ => ?_⟩
        dsimp only
        have hblk : ∀ n : Nat, cell (T + 2 * n + (1 - φ₀)) (-1) = true := by
          intro n
          have hm := col_m1 (T + 2 * n + (1 - φ₀))
          have hc_cur : cell (T + 2 * n + (1 - φ₀)) 0 = true := by
            show center (T + 2 * n + (1 - φ₀)) = true
            rw [h2_mul n (1 - φ₀)]
            rcases (by omega : φ₀ = 0 ∨ φ₀ = 1) with rfl | rfl
            · exact hcb
            · have h2 := hper2 T (Nat.le_refl T)
              simp only [Nat.sub_self, Nat.add_zero]
              rw [← h2]; simpa using hcb
          have hc_nxt : cell (T + 2 * n + (1 - φ₀) + 1) 0 = false := by
            show center (T + 2 * n + (1 - φ₀) + 1) = false
            rcases (by omega : φ₀ = 0 ∨ φ₀ = 1) with rfl | rfl
            · rw [show T + 2 * n + 1 + 1 = T + 2 * (n + 1) + 0 by omega, h2_mul (n + 1) 0]
              simpa using hcw
            · rw [show T + 2 * n + 0 + 1 = T + 2 * n + 1 by omega, h2_mul n 1]
              exact hcw
          rw [hm, hc_cur, Bool.true_or, hc_nxt]; rfl
        rw [hblk (k + 1), hblk k]
    by_cases hep_first : EventuallyPeriodic (fun m => cell (T + 4 * m + φ₀) 1)
    · refine ⟨φ₀ + 2, by omega, fun m => ?_, fun hep_second => ?_⟩
      · rw [show T + 4 * m + (φ₀ + 2) = T + 2 * (2 * m + 1) + φ₀ by omega,
            h2_mul (2 * m + 1) φ₀, hcw]
      · refine hnot2 ((eventuallyPeriodic_of_all_phases
            (fun k => cell (T + 2 * k + φ₀) 1) 0 2 (by decide)).2 (fun r hr => ?_))
        rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
        · simpa [show ∀ m, T + 2 * (2 * m) + φ₀ = T + 4 * m + φ₀ by intro m; omega] using hep_first
        · simpa [show ∀ m, T + 2 * (2 * m + 1) + φ₀ = T + 4 * m + (φ₀ + 2) by intro m; omega]
            using hep_second
    · refine ⟨φ₀, by omega, fun m => ?_, hep_first⟩
      rw [show T + 4 * m + φ₀ = T + 2 * (2 * m) + φ₀ by omega, h2_mul (2 * m) φ₀, hcw]
  · have htail0 : ∀ t : Nat, T' ≤ t → cell t 0 = wordAt w (t - T') := htail
    rcases hw with rfl | rfl | rfl
    · have hexp : ∀ t : Nat, T' ≤ t → cell t 0 = decide ((t - T') % 4 = 3) := by
        intro t ht; rw [htail0 t ht, wordAt_0001]
      obtain ⟨T'', _, hskel⟩ := skeleton_0001_explicit T' hexp
      have hnot' : ¬ EventuallyPeriodic (fun m => cell (T' + 4 * m + 1) 1) := by
        refine (parametric_k_stage_constant_gate_relay T' 4 1 1 (by decide) (by decide)
          (fun t ht => hper t (by omega))
          ⟨(T'' - T') + 1, fun m _ => ⟨fun _ hj => by omega, ?_⟩⟩ ?_).2
        · show cell (T' + 4 * m + 1 + 0) 0 = false
          simp only [Nat.add_zero]
          rw [hexp (T' + 4 * m + 1) (by omega)]
          simp [show (T' + 4 * m + 1 - T') % 4 = 1 by omega]
        · intro ψ hψ hne
          have hne1 : ψ ≠ 1 := by simpa using hne
          let M₀ := (T'' - T') + 1
          rcases (by omega : ψ = 0 ∨ ψ = 2 ∨ ψ = 3) with rfl | rfl | rfl
          · exact ⟨M₀, 1, by decide, fun m hm => by
              dsimp only
              rw [((hskel (T' + 4 * (m + 1) + 0) (by dsimp [M₀] at hm; omega)).1 (by omega)).2.2,
                  ((hskel (T' + 4 * m + 0) (by dsimp [M₀] at hm; omega)).1 (by omega)).2.2]⟩
          · exact ⟨M₀, 1, by decide, fun m hm => by
              dsimp only
              rw [((hskel (T' + 4 * (m + 1) + 2) (by dsimp [M₀] at hm; omega)).2.2.1 (by omega)).2,
                  ((hskel (T' + 4 * m + 2) (by dsimp [M₀] at hm; omega)).2.2.1 (by omega)).2]⟩
          · exact ⟨M₀, 1, by decide, fun m hm => by
              dsimp only
              rw [((hskel (T' + 4 * (m + 1) + 3) (by dsimp [M₀] at hm; omega)).2.2.2 (by omega)).2.2,
                  ((hskel (T' + 4 * m + 3) (by dsimp [M₀] at hm; omega)).2.2.2 (by omega)).2.2]⟩
      let φ := (T' + 1 - T) % 4
      refine ⟨φ, Nat.mod_lt _ (by decide), fun m => ?_, shift_phase_not_ep (by decide) hTT' hnot'⟩
      rw [hper_mul m φ]
      let q := (T' + 1 - T) / 4
      have hsh : center (T + φ) = center (T + 4 * q + φ) := (hper_mul q φ).symm
      rw [hsh, show T + 4 * q + φ = T' + 1 by
        dsimp [q, φ]; have := Nat.div_add_mod (T' + 1 - T) 4; omega]
      show cell (T' + 1) 0 = false
      rw [hexp (T' + 1) (by omega)]
      simp
    · have hexp : ∀ t : Nat, T' ≤ t → cell t 0 = decide (2 ≤ (t - T') % 4) := by
        intro t ht; rw [htail0 t ht, wordAt_0011]
      obtain ⟨T'', _, hskel⟩ := skeleton_0011_explicit T' hexp
      have hnot' : ¬ EventuallyPeriodic (fun m => cell (T' + 4 * m + 0) 1) := by
        refine (parametric_k_stage_constant_gate_relay T' 4 0 1 (by decide) (by decide)
          (fun t ht => hper t (by omega))
          ⟨(T'' - T') + 1, fun m _ => ⟨fun _ hj => by omega, ?_⟩⟩ ?_).2
        · show cell (T' + 4 * m + 0 + 0) 0 = false
          simp only [Nat.add_zero]
          rw [hexp (T' + 4 * m) (by omega)]
          simp
        · intro ψ hψ hne
          have hne0 : ψ ≠ 0 := by simpa using hne
          let M₀ := (T'' - T') + 1
          rcases (by omega : ψ = 1 ∨ ψ = 2 ∨ ψ = 3) with rfl | rfl | rfl
          · exact ⟨M₀, 1, by decide, fun m hm => by
              dsimp only
              rw [((hskel (T' + 4 * (m + 1) + 1) (by dsimp [M₀] at hm; omega)).2.1 (by omega)).2,
                  ((hskel (T' + 4 * m + 1) (by dsimp [M₀] at hm; omega)).2.1 (by omega)).2]⟩
          · exact ⟨M₀, 1, by decide, fun m hm => by
              dsimp only
              rw [((hskel (T' + 4 * (m + 1) + 2) (by dsimp [M₀] at hm; omega)).2.2.1 (by omega)).2,
                  ((hskel (T' + 4 * m + 2) (by dsimp [M₀] at hm; omega)).2.2.1 (by omega)).2]⟩
          · exact ⟨M₀, 1, by decide, fun m hm => by
              dsimp only
              rw [((hskel (T' + 4 * (m + 1) + 3) (by dsimp [M₀] at hm; omega)).2.2.2 (by omega)).2,
                  ((hskel (T' + 4 * m + 3) (by dsimp [M₀] at hm; omega)).2.2.2 (by omega)).2]⟩
      let φ := (T' + 0 - T) % 4
      refine ⟨φ, Nat.mod_lt _ (by decide), fun m => ?_, shift_phase_not_ep (by decide) hTT' hnot'⟩
      rw [hper_mul m φ]
      let q := (T' + 0 - T) / 4
      rw [← hper_mul q φ, show T + 4 * q + φ = T' by
        dsimp [q, φ]; have := Nat.div_add_mod (T' + 0 - T) 4; omega]
      show cell T' 0 = false
      rw [hexp T' (Nat.le_refl T')]
      simp
    · have h0111 := eastern_col1_relay_and_no11_0111 T' htail0
      have hnot' : ¬ EventuallyPeriodic (fun m => cell (T' + 4 * m + 0) 1) := by
        simpa using h0111.2.2.2.2
      let φ := (T' + 0 - T) % 4
      refine ⟨φ, Nat.mod_lt _ (by decide), fun m => ?_, shift_phase_not_ep (by decide) hTT' hnot'⟩
      rw [hper_mul m φ]
      let q := (T' + 0 - T) / 4
      rw [← hper_mul q φ, show T + 4 * q + φ = T' by
        dsimp [q, φ]; have := Nat.div_add_mod (T' + 0 - T) 4; omega]
      show cell T' 0 = false
      rw [htail0 T' (Nat.le_refl T'), show T' - T' = 0 by omega]; rfl

/-- Whenever `center` has least period `4` from `T` (`∀ t ≥ T, center (t + 4) = center t` and
`¬ ∀ t ≥ T, center (t + 2) = center t`), one of the three primitive eastern relay regimes holds:
- (`0001`): non-eventually-periodic `1`-in-`4` phases at both eastern columns `+2` and `+3`;
- (`0011`): non-eventually-periodic `1`-in-`4` phase at non-adjacent eastern column `+2`;
- (`0111`): white-phase eastern column `+1` obeys `no11` from `m ≥ 1` and is non-eventually-periodic. -/
theorem center_least_period_four_eastern_phase_aperiodic (T : Nat)
    (hper4 : ∀ t : Nat, T ≤ t → center (t + 4) = center t)
    (hnot2 : ¬ ∀ t : Nat, T ≤ t → center (t + 2) = center t) :
    (∃ φ₂ φ₃ : Nat, φ₂ < 4 ∧ φ₃ < 4 ∧
      ¬ EventuallyPeriodic (fun m => cell (T + 4 * m + φ₂) 2) ∧
      ¬ EventuallyPeriodic (fun m => cell (T + 4 * m + φ₃) 3)) ∨
    (∃ φ₂ : Nat, φ₂ < 4 ∧
      ¬ EventuallyPeriodic (fun m => cell (T + 4 * m + φ₂) 2)) ∨
    (∃ φ₁ : Nat, φ₁ < 4 ∧
      (∀ m : Nat, center (T + 4 * m + φ₁) = false) ∧
      (∀ m : Nat, 1 ≤ m → cell (T + 4 * m + φ₁) 1 = true → cell (T + 4 * (m + 1) + φ₁) 1 = false) ∧
      ¬ EventuallyPeriodic (fun m => cell (T + 4 * m + φ₁) 1)) := by
  rcases periodic4_normalize (c := center) hper4 with hper2 | ⟨w, T', hw, hTT', hT'3, htail⟩
  · exact False.elim (hnot2 hper2)
  · have htail0 : ∀ t : Nat, T' ≤ t → cell t 0 = wordAt w (t - T') := htail
    rcases hw with rfl | rfl | rfl
    · obtain ⟨_, hc2, hc3⟩ := eastern_col2_col3_relay_0001 T' htail0
      have hc2' : ¬ EventuallyPeriodic (fun m => cell (T' + 4 * m + 0) 2) := by simpa using hc2
      refine Or.inl ⟨(T' + 0 - T) % 4, (T' + 3 - T) % 4,
        Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
        shift_phase_not_ep (by decide) hTT' hc2',
        shift_phase_not_ep (by decide) hTT' hc3⟩
    · obtain ⟨_, _, hc2⟩ := eastern_col2_relay_and_gate_0011 T' htail0
      exact Or.inr (Or.inl ⟨(T' + 3 - T) % 4, Nat.mod_lt _ (by decide),
        shift_phase_not_ep (by decide) hTT' hc2⟩)
    · obtain ⟨_, hno11, _, _, hc1⟩ := eastern_col1_relay_and_no11_0111 T' htail0
      have hc1' : ¬ EventuallyPeriodic (fun m => cell (T' + 4 * m + 0) 1) := by simpa using hc1
      let φ₁ := (T' + 0 - T) % 4
      have hT'_le4 : T' ≤ T + 4 := by omega
      have hper_mul : ∀ m r : Nat, center (T + 4 * m + r) = center (T + r) := by
        intro m
        induction m with
        | zero => intro r; simp
        | succ m ih =>
          intro r
          rw [show T + 4 * (m + 1) + r = (T + 4 * m + r) + 4 by omega,
              hper4 (T + 4 * m + r) (by omega), ih r]
      refine Or.inr (Or.inr ⟨φ₁, Nat.mod_lt _ (by decide), fun m => ?_, fun m hm h1 => ?_,
        shift_phase_not_ep (by decide) hTT' hc1'⟩)
      · rw [hper_mul m φ₁]
        let q := (T' + 0 - T) / 4
        rw [← hper_mul q φ₁, show T + 4 * q + φ₁ = T' by
          dsimp [q, φ₁]; have := Nat.div_add_mod (T' + 0 - T) 4; omega]
        show cell T' 0 = false
        rw [htail0 T' (Nat.le_refl T'), show T' - T' = 0 by omega]; rfl
      · have hq0 : T' - T < 4 := by omega
        have hφ_eq : φ₁ = T' - T := by
          show (T' + 0 - T) % 4 = T' - T
          simp [Nat.mod_eq_of_lt hq0]
        have heq_t1 : T + 4 * (m + 1) + φ₁ = T' + 4 * (m + 1) := by rw [hφ_eq]; omega
        have heq_t0 : T + 4 * m + φ₁ = T' + 4 * m := by rw [hφ_eq]; omega
        rw [heq_t0] at h1
        rw [heq_t1]
        exact hno11 m h1

private theorem winCount_four_periodic_shift {c : Nat → Bool} {T : Nat}
    (hper : ∀ t : Nat, T ≤ t → c (t + 4) = c t) :
    ∀ k : Nat, winCount c (T + k) 4 = winCount c T 4
  | 0 => rfl
  | k + 1 => by
    have step : ∀ u : Nat, T ≤ u → winCount c (u + 1) 4 = winCount c u 4 := by
      intro u hu
      have he : c (u + 4) = c u := hper u hu
      simp only [winCount, Nat.add_zero, Nat.zero_add]
      rw [show u + 1 + 1 = u + 2 by omega,
          show u + 1 + 2 = u + 3 by omega,
          show u + 1 + 3 = u + 4 by omega, he]
      cases c u <;> cases c (u + 1) <;> cases c (u + 2) <;> cases c (u + 3) <;> decide
    rw [show T + (k + 1) = (T + k) + 1 by omega,
        step (T + k) (by omega), winCount_four_periodic_shift hper k]

/-- On the singleton Rule 30 evolution, the outward-moving finite western edge of `leftRow` rules out
eastern column and phase-lock periodicity under both Period-3 and Period-4 centers:
1. If `center` has period `3` from `T`, no eastern column `q ≥ 1` is eventually periodic and the
   three `1`-in-`3` phases of non-adjacent eastern column `+2` cannot all be eventually periodic.
2. If `center` has period `4` from `T`, no eastern column `q ≥ 1` is eventually periodic, the
   white-center phases of eastern column `+1` cannot all be eventually periodic, and whenever
   `center` has least period `4` with at most `2` black ticks per `4`-tick block (`0001` or `0011`),
   the four `1`-in-`4` phases of non-adjacent eastern column `+2` cannot all be eventually periodic. -/
theorem two_sided_eastern_lock_incompatibility (T : Nat) :
    ((∀ t : Nat, T ≤ t → center (t + 3) = center t) →
      (∀ q : Nat, 1 ≤ q → ¬ EventuallyPeriodic (fun t => cell t (q : Int))) ∧
      ¬ (∀ φ : Nat, φ < 3 → EventuallyPeriodic (fun m => cell (T + 3 * m + φ) 2))) ∧
    ((∀ t : Nat, T ≤ t → center (t + 4) = center t) →
      (∀ q : Nat, 1 ≤ q → ¬ EventuallyPeriodic (fun t => cell t (q : Int))) ∧
      ¬ (∀ φ : Nat, φ < 4 → (∀ m : Nat, center (T + 4 * m + φ) = false) →
          EventuallyPeriodic (fun m => cell (T + 4 * m + φ) 1)) ∧
      ((¬ ∀ t : Nat, T ≤ t → center (t + 2) = center t) →
        winCount center T 4 ≤ 2 →
        ¬ (∀ φ : Nat, φ < 4 → EventuallyPeriodic (fun m => cell (T + 4 * m + φ) 2)))) := by
  refine ⟨fun hper3 => ⟨?_, ?_⟩, fun hper4 => ⟨?_, ?_, ?_⟩⟩
  · intro q hq hep_q
    exact jen 0 (q : Int) (by omega) ⟨⟨T, 3, by decide, hper3⟩, hep_q⟩
  · intro hall2
    obtain ⟨φ, hφ, hnot⟩ := center_period_three_eastern_col2_phase_aperiodic T hper3
    exact hnot (hall2 φ hφ)
  · intro q hq hep_q
    exact jen 0 (q : Int) (by omega) ⟨⟨T, 4, by decide, hper4⟩, hep_q⟩
  · intro hall1
    obtain ⟨φ, hφ, hw, hnot⟩ := center_period_four_white_phase_col1_aperiodic T hper4
    exact hnot (hall1 φ hφ hw)
  · intro hnot2 hwin hall2
    rcases periodic4_normalize (c := center) hper4 with hper2 | ⟨w, T', hw, hTT', _, htail⟩
    · exact hnot2 hper2
    · have htail0 : ∀ t : Nat, T' ≤ t → cell t 0 = wordAt w (t - T') := htail
      rcases hw with rfl | rfl | rfl
      · obtain ⟨_, hc2, _⟩ := eastern_col2_col3_relay_0001 T' htail0
        have hc2' : ¬ EventuallyPeriodic (fun m => cell (T' + 4 * m + 0) 2) := by simpa using hc2
        exact shift_phase_not_ep (by decide) hTT' hc2' (hall2 _ (Nat.mod_lt _ (by decide)))
      · obtain ⟨_, _, hc2⟩ := eastern_col2_relay_and_gate_0011 T' htail0
        exact shift_phase_not_ep (by decide) hTT' hc2 (hall2 _ (Nat.mod_lt _ (by decide)))
      · have hw3 := (winCount_four_of_wordAt_0111 (c := center) htail).2
        have hsh := winCount_four_periodic_shift hper4 (T' - T)
        rw [show T + (T' - T) = T' by omega, hw3] at hsh
        omega

end Ruliology.CellularAutomata.Rule30PeriodFourEtherCoreAndRelays
