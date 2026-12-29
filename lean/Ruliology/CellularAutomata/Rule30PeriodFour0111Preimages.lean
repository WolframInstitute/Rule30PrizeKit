module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30ZeroBoundary
public import Ruliology.CellularAutomata.Rule30Ether
public import Ruliology.CellularAutomata.Rule30DrivenPrefix
public import Ruliology.CellularAutomata.Rule30PeriodFourLockTower
public import Ruliology.CellularAutomata.Rule30SingletonTowerAvoidance
public import Ruliology.CellularAutomata.Rule30PeriodFourNearWallFlushing
public import Ruliology.CellularAutomata.Rule30PeriodFourTwoBoundarySandwich
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodFour0111Perturbations

/-!
# Preimages of the aligned period-seven ether under boundary `0111` and wall entry for finite perturbations

Studies driven right halves `drv (wordAt w0111) S` on positive sites `p ≥ 1`:

1. Inverse classification at all positive depths (`IsEtherPreimage0111`):
   - Reading a seven-site output block from right to left induces a map `f` on endpoint pairs
     satisfying `f (f (f q)) = f (f q)`, without assuming spatial periodicity of the input row.
   - `preimage_iff`, `four_functions`, `preimageRow_injective`, `positive_period_iff`: for every
     `n ≥ 1`, a row `S : Nat → Bool` satisfies `drv (wordAt w0111) S n p = ether (2 + p) (2 + n)`
     for all `p ≥ 1` if and only if `S` agrees on `p ≥ 1` with either the `(2, 2)` ether
     (`0100110`) or `stripeNine` (`1001000`), each of least positive spatial period `7` (four
     functions `Nat → Bool` counting the unused value `S 0`).
   - `preimage_never_wall`: no `S` satisfying `IsEtherPreimage0111 n S` enters `AtWall S d t` at
     any rung `d` and tick `t`.

2. All-length finite perturbations of both infinite preimage rows:
   - `short_0111_entry`, `etherPerturbed_0111_ten_bit_enters_all_L`, `ether_prefix_ten`: combines
     the `0 ≤ L ≤ 66` checks of `Rule30Certificates.PeriodFour0111Perturbations` with
     `Rule30PeriodFourTwoBoundarySandwich.etherPerturbed_ten_bit_heals_ge_67` to remove the
     `L ≥ 67` hypothesis for `w0111`, proving wall entry by tick `484` for every prefix length
     `L : Nat` and ten-bit outer suffix followed by zeros. `ten_bit_time_attained` shows first
     entry at tick `484` for `L = 52`, `mask = 601`, and `short_needs_eleven` shows rung `11` is
     required at `L = 65`, `mask = 588`.
   - `stripeNine_nine_bits`: every prefix of `stripeNine` of length `L : Nat` followed by at most
     nine arbitrary bits and zeros enters an aligned wall at tick `436` (by bit-plane verification
     on `L < 56` and seven-column induction for `L ≥ 56`). `stripe_nine_time_attained` shows first
     entry at tick `436` for `rowOfNat 2094217` (`L = 12`, suffix `511`), whereas
     `ten_outer_bits_exceed_488` shows `rowOfNat 78857` (`L = 7`, ten-bit suffix `616`) has black
     column `1` at tick `592` (`sample _ 148 = true`) and does not enter by tick `488`.
   - `preimage_outer_enters_all_L`, `preimage_outer_samples`: unified wall-entry (`t ≤ 484`) and
     white-sample (`m ≥ 121`) bounds for any `IsEtherPreimage0111 n S` truncated at `L` with
     `K ≤ 9` (or `K + 2 * n ≤ 10`) free outer bits.

3. Near-wall and two-boundary slab corollaries:
   - `changed_prefix_0111`, `etherSandwich_0111_self_locks_389`: on `w0111`, agreement with the
     `(2, 2)` ether on `9 .. 390` and a difference in `1 .. 8` forces wall entry on rung `d ≤ 1`
     with `widthAt 2 d + t ≤ 397` for any infinite continuation beyond column `390`, lowering the
     two-boundary sandwich slab threshold on `w0111` to `389`.
   - `preimage4_changed_prefix`, `preimage4_sandwich_self_locks`, `singleton_preimage_slab`:
     analogous `394`-column slab theorems for any `4`-step preimage `IsEtherPreimage0111 4 S`,
     together with the conditional consequence for `eastRow T` under a matched `w0111` center tail
     `∀ u, center (T + u) = wordAt w0111 u`.

These results do not classify all non-capturing driven rows; exclusion of `0111` at arbitrary
onset, least period four, and Prize Problem 1 remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodFour0111Preimages

open Rule30Jen (rule)
open Rule30Prize (center)
open Rule30ZeroBoundary.IntegerForm (rowOfNat)
open Rule30StripCertificates (seg)
open Rule30Ether (ether ether_congr aligned aligned_0111_2 wordAt w0111 drv drv_col0 drv_init wallStates)
open Rule30DrivenPrefix (packed packed_sound)
open Rule30PeriodFourLockTower (InEtherWallAt winDrv widthAt frameAt frameAt_ether
  depthAt baseOffset etherRow_congr col1_white_locked_at persists_at no_short_frame_at seg_join seg_take)
open Rule30SingletonTowerAvoidance (eastRow eastRow_finSupp singleton_never_enters_period_four_tower_all_d)
open Rule30PeriodFourNearWallFlushing (laneWin laneWin_getD laneWin_length laneWin_append
  onesMaskP4 onesMaskP4_bit letBoxP4 letBoxP4_eq init7ResPlanesP4 laneWin_init7ResPlanesP4
  etherPerturbed etherPerturbed_finSupp etherPerturbed_mono_K
  winDrv_add_cone winDrv_getD winDrv_length
  stepIterPlanesNat stepIterPlanesNat_sound
  prefixMask prefixMask_lt prefixMask_testBit
  drv_mul4_add nearWall_defect_flushes_all_tails)
open Rule30PeriodFourTwoBoundarySandwich (etherPerturbed_ten_bit_heals_ge_67
  etherSandwich etherSandwich_pure_nearWall_eq_etherPerturbed)
open Rule30Certificates.PeriodFour0111Perturbations

set_option autoImplicit false

/-! ### Section 1: Wall Membership, White-Clock Samples, and Bit-Plane Soundness -/

/-- Membership in the `(2, 2)` ether wall at rung `d` and tick `t` under driver `wordAt w0111`. -/
def AtWall (x : Nat → Bool) (d t : Nat) : Prop :=
  InEtherWallAt 2 2 d (t % 4) (winDrv w0111 (widthAt 2 d) x t)

/-- Wall entry at or before tick `H` at some rung `d`. -/
def EntersBy (x : Nat → Bool) (H : Nat) : Prop :=
  ∃ d t : Nat, t ≤ H ∧ AtWall x d t

/-- Column `1` of the `w0111`-driven evolution at white-clock tick `4 * m`. -/
def sample (x : Nat → Bool) (m : Nat) : Bool :=
  drv (wordAt w0111) x (4 * m) 1

/-- First entry into any `(2, 2)` wall rung occurs at tick `t`. -/
def FirstAt (x : Nat → Bool) (t : Nat) : Prop :=
  (∃ d, AtWall x d t) ∧ ∀ d u, u < t → ¬ AtWall x d u

/-- The first `W` columns of lane `i` (out of `M` lanes per column) encode `drv (wordAt w0111) R t`. -/
def Tracks0111 (M i x : Nat) (R : Nat → Bool) (t W : Nat) : Prop :=
  ∀ n, n ≤ W → laneWin M i x n = winDrv w0111 n R t

theorem wall_zero {x : Nat → Bool} {d t : Nat} (h : AtWall x d t)
    (m : Nat) (hm : t ≤ 4 * m) : sample x m = false := by
  have hw : wordAt w0111 (4 * m) = false := by
    rw [← Nat.zero_add (4 * m), Rule30Ether.wordAt_period]
    rfl
  have e := (col1_white_locked_at aligned_0111_2 d t x h).1 (4 * m) hm hw
  exact e.trans ((ether_congr (j' := 3) (φ' := 2) rfl (by omega)).trans rfl)

theorem zero_of_entry {x : Nat → Bool} {H : Nat} (h : EntersBy x H) :
    ∀ m, H ≤ 4 * m → sample x m = false := by
  obtain ⟨d, t, ht, hw⟩ := h
  exact fun m hm => wall_zero hw m (by omega)

theorem outside_support (a x : Nat → Bool) (W : Nat) (hx : ∀ p, W < p → x p = false)
    (t p : Nat) (hp : W + t < p) : drv a x t p = false := by
  induction t generalizing p with
  | zero => rw [drv_init _ _ _ (by omega), hx _ (by omega)]
  | succ t ih =>
    cases p with
    | zero => omega
    | succ p =>
      rw [drv, ih p (by omega), ih (p + 1) (by omega), ih (p + 2) (by omega)]
      rfl

private theorem rowOfNat_gt {x W : Nat} (hx : x < 2 ^ W) (p : Nat) (hp : W < p) :
    rowOfNat x p = false := by
  cases p with
  | zero => omega
  | succ k =>
    exact Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem packed0111_bit (x t j : Nat) :
    (packed (wordAt w0111) x t).testBit j = drv (wordAt w0111) (rowOfNat x) t (j + 1) :=
  packed_sound (wordAt w0111) (rowOfNat x) x (fun _ => rfl) t j

private theorem sample_rowOfNat (x m : Nat) :
    sample (rowOfNat x) m = (packed (wordAt w0111) x (4 * m)).testBit 0 :=
  (packed0111_bit x (4 * m) 0).symm

private theorem packed_window (x t W : Nat) :
    winDrv w0111 W (rowOfNat x) t = seg (packed (wordAt w0111) x t).testBit W := by
  apply Rule30Ether.seg_congr
  intro i _
  rw [Nat.zero_add, packed0111_bit]

private theorem carry {x : Nat → Bool} {d t T : Nat} (h : AtWall x d t) (ht : t ≤ T) :
    AtWall x d T := by
  have hh := persists_at aligned_0111_2 d t x h (T - t)
  rwa [Nat.add_sub_of_le ht] at hh

theorem no_lower_entry {x : Nat → Bool} {d t : Nat} (h : AtWall x d t)
    (e u : Nat) (he : e < d) : ¬ AtWall x e u := by
  intro h'
  let T := t + u
  obtain ⟨v, _, hv⟩ := carry h (show t ≤ T by unfold T; omega)
  obtain ⟨z, hz, heq⟩ := carry h' (show u ≤ T by unfold T; omega)
  have ht : (winDrv w0111 (widthAt 2 d) x T).take (widthAt 2 e) =
      winDrv w0111 (widthAt 2 e) x T :=
    seg_take _ _ _ (by unfold widthAt; omega)
  apply no_short_frame_at 2 e d (T % 4 + 2) (T % 4 + 2) he v z
    ((winDrv w0111 (widthAt 2 d) x T).drop (widthAt 2 e)) hz
  rw [← hv, ← heq, ← ht, List.take_append_drop]

private theorem wall_bit_zero (x t : Nat) :
    AtWall (rowOfNat x) 0 t ↔
      ((t % 4 + 2) % 4, seg (packed (wordAt w0111) x t).testBit 13) ∈ wallStates := by
  unfold AtWall
  rw [packed_window]
  constructor
  · rintro ⟨v, hv, he⟩
    change seg (packed (wordAt w0111) x t).testBit 13 = v at he
    rwa [he]
  · exact fun h => ⟨_, h, rfl⟩

private theorem first_zero (x t : Nat)
    (h : ((t % 4 + 2) % 4, seg (packed (wordAt w0111) x t).testBit 13) ∈ wallStates)
    (h' : (((t - 1) % 4 + 2) % 4, seg (packed (wordAt w0111) x (t - 1)).testBit 13) ∉ wallStates) :
    FirstAt (rowOfNat x) t := by
  have he := (wall_bit_zero x t).mpr h
  refine ⟨⟨0, he⟩, ?_⟩
  intro d u hu hw
  cases d with
  | zero => exact h' ((wall_bit_zero _ _).mp (carry hw (by omega)))
  | succ d => exact no_lower_entry hw 0 t (by omega) he

private theorem crop_eq {M i : Nat} (hi : i < M) (x W n : Nat) (hn : n ≤ W) :
    laneWin M i (cropPlanes0111 M W x) n = laneWin M i x n := by
  apply List.ext_getElem
  · rw [laneWin_length, laneWin_length]
  · intro j h k
    have hj : j < n := by rw [laneWin_length] at h; exact h
    have a := laneWin_getD M i n (cropPlanes0111 M W x) j hj
    have b := laneWin_getD M i n x j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some] at a
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k, Option.getD_some] at b
    have hlt : M * j + i < M * W := by
      have hmul := Nat.mul_le_mul_left M (show j + 1 ≤ W by omega)
      rw [Nat.mul_succ] at hmul
      omega
    rw [a, b]
    change (x &&& onesMaskP4 (M * W)).testBit _ = _
    rw [Nat.testBit_and, onesMaskP4_bit, decide_eq_true hlt, Bool.and_true]

theorem advance_tracks {M i x t : Nat} {R : Nat → Bool} (hi : i < M) (n W : Nat)
    (h : Tracks0111 M i x R t (W + n)) :
    Tracks0111 M i (advancePlanes0111 M t n W x) R (t + n) W := by
  intro k hk
  unfold advancePlanes0111
  rw [crop_eq hi _ _ _ hk, winDrv_add_cone, ← h _ (by omega)]
  exact (stepIterPlanesNat_sound (wid := 2) (by decide) hi n t x k).symm

private theorem matchesRow_sound {M i : Nat} (hi : i < M) :
    ∀ (v : List Bool) (x : Nat),
      (matchesRow M (onesMaskP4 M) v x).testBit i = true → laneWin M i x v.length = v
  | [], _, _ => rfl
  | b :: v, x, h => by
    unfold matchesRow at h
    change (_ &&& _ : Nat).testBit i = true at h
    rw [Nat.testBit_and, Bool.and_eq_true] at h
    have hb := h.1
    have he : x.testBit i = b := by
      cases b
      · change (x ^^^ onesMaskP4 M).testBit i = true at hb
        rw [Nat.testBit_xor, onesMaskP4_bit, decide_eq_true hi] at hb
        cases e : x.testBit i <;> simp_all
      · exact hb
    rw [List.length_cons, laneWin, he, matchesRow_sound hi v _ h.2]

private theorem walls_sound {M i : Nat} (hi : i < M) (x : Nat) :
    ∀ (vs : List (Nat × List Bool)),
      (walls M (onesMaskP4 M) x vs).testBit i = true →
      ∃ v, (2, v) ∈ vs ∧ laneWin M i x v.length = v
  | [], h => by simp [walls] at h
  | (f, v) :: vs, h => by
    unfold walls at h
    change (_ ||| _ : Nat).testBit i = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · cases hf : Nat.beq f 2
      · rw [hf] at h
        change (0 : Nat).testBit i = true at h
        simp at h
      · rw [hf] at h
        have h2 := Nat.eq_of_beq_eq_true hf
        subst f
        exact ⟨v, List.Mem.head _, matchesRow_sound hi v x h⟩
    · obtain ⟨u, hu, he⟩ := walls_sound hi x vs h
      exact ⟨u, List.Mem.tail _ hu, he⟩

private theorem base_sound {M i x : Nat} (hi : i < M)
    (h : (walls M (onesMaskP4 M) x wallStates).testBit i = true) :
    InEtherWallAt 2 2 0 0 (laneWin M i x (widthAt 2 0)) := by
  obtain ⟨v, hv, he⟩ := walls_sound hi x wallStates h
  have hl : v.length = 13 := Rule30PeriodFourLockTower.wall_length _ hv
  rw [hl] at he
  exact ⟨v, hv, he⟩

private theorem tower_sound {M i : Nat} (hi : i < M) :
    ∀ (D x : Nat), (towerPlanes0111 M (onesMaskP4 M) D x).testBit i = true →
      ∃ d, d ≤ D ∧ InEtherWallAt 2 2 d 0 (laneWin M i x (widthAt 2 d))
  | 0, _, h => ⟨0, by decide, base_sound hi h⟩
  | D + 1, x, h => by
    unfold towerPlanes0111 at h
    change (_ ||| (_ &&& _) : Nat).testBit i = true at h
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true] at h
    rcases h with h | ⟨hb, ht⟩
    · exact ⟨0, by omega, base_sound hi h⟩
    obtain ⟨d, hd, v, hv, hvx⟩ := tower_sound hi D _ ht
    refine ⟨d + 1, by omega, v, hv, ?_⟩
    have hb' : laneWin M i x 7 = Rule30PeriodFourLockTower.brickAt 2 2 :=
      matchesRow_sound hi [false, true, false, false, true, true, false] x hb
    rw [show Nat.mul M 7 = M * 7 from rfl] at hvx
    rw [show widthAt 2 (d + 1) = 7 + widthAt 2 d by unfold widthAt; omega,
        laneWin_append, hb', hvx]
    rfl

private theorem checked {R : Nat → Bool} {M i x t W D : Nat} (hi : i < M)
    (ht : t % 4 = 0) (hw : widthAt 2 D ≤ W) (ha : Tracks0111 M i x R t W)
    (h : Nat.beq (towerPlanes0111 M (onesMaskP4 M) D x) (onesMaskP4 M) = true) :
    ∃ d, d ≤ D ∧ AtWall R d t := by
  have he := Nat.eq_of_beq_eq_true h
  obtain ⟨d, hd, hwall⟩ := tower_sound hi D x (by rw [he, onesMaskP4_bit, decide_eq_true hi])
  refine ⟨d, hd, ?_⟩
  unfold AtWall
  rw [ht, ← ha _ (by unfold widthAt at *; omega)]
  exact hwall

theorem short_sound {base r m : Nat} (hr : r < 7) (hm : m < 1024) (h : shortCheck base = true) :
    ∃ d, d ≤ 11 ∧ AtWall (etherPerturbed 2 2 (base + r) 10 m) d 484 := by
  unfold shortCheck at h
  simp only [letBoxP4_eq] at h
  have hi : 1024 * r + m < 7168 := by omega
  have a : Tracks0111 7168 (1024 * r + m) (init7ResPlanesP4 2 2 base 10)
      (etherPerturbed 2 2 (base + r) 10 m) 0 574 :=
    fun k _ => laneWin_init7ResPlanesP4 w0111 2 2 base 10 k (r := r) (mask := m) hr hm
  have b := advance_tracks hi 240 334 a
  have c := advance_tracks hi 144 190 b
  have e := advance_tracks hi 100 90 c
  exact checked hi (by decide) (by decide) e h

/-! ### Section 2: All-Length Ten-Bit Healing and `389`-Column Sandwiches on `w0111` -/

private theorem short_batch (q : Nat) (h : q < 10) : shortCheck (7 * q) = true := by
  have ha : ∀ i : Fin 10, shortCheck (7 * i.val) = true := by
    intro i
    match i with
    | ⟨0, _⟩ => exact short_0
    | ⟨1, _⟩ => exact short_7
    | ⟨2, _⟩ => exact short_14
    | ⟨3, _⟩ => exact short_21
    | ⟨4, _⟩ => exact short_28
    | ⟨5, _⟩ => exact short_35
    | ⟨6, _⟩ => exact short_42
    | ⟨7, _⟩ => exact short_49
    | ⟨8, _⟩ => exact short_56
    | ⟨9, _⟩ => exact short_63
  exact ha ⟨q, h⟩

theorem short_0111_entry {L K mask : Nat} (hL : L < 67) (hK : K ≤ 10) (hm : mask < 2 ^ K) :
    ∃ d, d ≤ 11 ∧ AtWall (etherPerturbed 2 2 L K mask) d 484 := by
  rw [etherPerturbed_mono_K hK hm]
  have h10 : mask < 1024 := Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hK)
  have hh := short_sound (Nat.mod_lt L (by decide : 0 < 7)) h10 (short_batch (L / 7) (by omega))
  rwa [show 7 * (L / 7) + L % 7 = L by omega] at hh

theorem etherPerturbed_0111_ten_bit_enters_all_L (L : Nat) {K mask : Nat}
    (hK : K ≤ 10) (hm : mask < 2 ^ K) : EntersBy (etherPerturbed 2 2 L K mask) 484 := by
  by_cases hl : L < 67
  · obtain ⟨d, _, hw⟩ := short_0111_entry hl hK hm
    exact ⟨d, 484, by decide, hw⟩
  obtain ⟨d, _, hw⟩ := etherPerturbed_ten_bit_heals_ge_67 (w := w0111) (j0 := 2) (s := 2)
    (L := L) (by decide) (by omega) hK hm
  exact ⟨(L - 67) / 7 + d, 475, by decide, hw⟩

theorem etherPerturbed_0111_samples (L : Nat) {K mask : Nat}
    (hK : K ≤ 10) (hm : mask < 2 ^ K) :
    ∀ m, 121 ≤ m → sample (etherPerturbed 2 2 L K mask) m = false := by
  have hs := zero_of_entry (etherPerturbed_0111_ten_bit_enters_all_L L hK hm)
  exact fun m h => hs m (by omega)

theorem ether_prefix_ten {x : Nat → Bool} {L : Nat}
    (hp : ∀ p, 1 ≤ p → p ≤ L → x p = ether (2 + p) 2)
    (hz : ∀ p, L + 10 < p → x p = false) : EntersBy x 484 := by
  let y := fun i => x (L + i)
  let a := prefixMask y 10
  have hm : a < 2 ^ 10 := prefixMask_lt y 10
  obtain ⟨d, t, ht, hw⟩ := etherPerturbed_0111_ten_bit_enters_all_L L (by decide) hm
  refine ⟨d, t, ht, Rule30PeriodFourLockTower.prefix_transfer_at w0111 2 2 d t _ x ?_ hw⟩
  intro i _
  by_cases hi : i + 1 ≤ L
  · simp [etherPerturbed, hi, hp _ (by omega) hi]
  by_cases he : i + 1 ≤ L + 10
  · have e := prefixMask_testBit y 10 (i + 1 - L - 1) (by omega)
    have ea : a.testBit (i + 1 - L - 1) = x (i + 1) := by
      change _ = x (L + (i + 1 - L - 1 + 1)) at e
      rwa [show L + (i + 1 - L - 1 + 1) = i + 1 by omega] at e
    simp [etherPerturbed, hi, he, show L < i + 1 by omega, ea]
  simp [etherPerturbed, hi, he, hz (i + 1) (by omega)]

theorem etherSandwich_0111_pure_all_L {K L J a b : Nat}
    (hp : ∀ p, 1 ≤ p → p ≤ K → a.testBit (p - 1) = ether (2 + p) 2)
    (hj : J ≤ 10) (hb : b < 2 ^ J) : EntersBy (etherSandwich 2 2 K L J a b) 484 := by
  rw [etherSandwich_pure_nearWall_eq_etherPerturbed hp]
  exact etherPerturbed_0111_ten_bit_enters_all_L _ hj hb

theorem alignment_0111 {j s : Nat} (h : aligned w0111 j s = true) :
    j % 7 = 2 ∧ s % 4 = 2 := by
  have table : ∀ a : Fin 7, ∀ b : Fin 4, aligned w0111 a.val b.val = true →
      a.val = 2 ∧ b.val = 2 := by decide
  apply table ⟨j % 7, by omega⟩ ⟨s % 4, by omega⟩
  apply List.all_eq_true.mpr
  intro n _
  have e : ether (j % 7) (n + s % 4) = ether j (n + s) := ether_congr (by omega) (by omega)
  exact beq_iff_eq.mpr (e.trans (Rule30Ether.aligned_spec h n))

private theorem normalize_entry {j s d t : Nat} {x : Nat → Bool}
    (ha : aligned w0111 j s = true)
    (h : InEtherWallAt j s d (t % 4) (winDrv w0111 (widthAt j d) x t)) :
    widthAt j d = widthAt 2 d ∧ AtWall x d t := by
  obtain ⟨hj, hs⟩ := alignment_0111 ha
  have e : baseOffset j = baseOffset 2 := by unfold baseOffset; rw [hj]
  have w : widthAt j d = widthAt 2 d := by unfold widthAt; rw [e]
  obtain ⟨v, hv, hw⟩ := h
  have hp : (t % 4 + s) % 4 = (t % 4 + 2) % 4 := by omega
  refine ⟨w, v, by rwa [← hp], ?_⟩
  rw [← w, hw, frameAt_ether, frameAt_ether, hp]
  unfold depthAt
  rw [e, etherRow_congr (j0' := 2) (φ' := (t % 4 + 2) % 4) hj rfl]

private theorem step_ether (p s : Nat) :
    ether (2 + (p + 1)) (s + 1) =
      rule (ether (2 + p) s) (ether (2 + (p + 1)) s) (ether (2 + (p + 2)) s) := by
  rw [Rule30Ether.ether_rule]
  congr 1
  exact ether_congr (by omega) rfl

private theorem far_ether {y : Nat → Bool} (hy : ∀ p, 8 < p → y p = ether (2 + p) 2)
    (t p : Nat) (hp : 8 + t < p) : drv (wordAt w0111) y t p = ether (2 + p) (2 + t) := by
  induction t generalizing p with
  | zero => rw [drv_init _ _ _ (by omega), hy p (by omega)]
  | succ t ih =>
    cases p with
    | zero => omega
    | succ p =>
      rw [drv, ih _ (by omega), ih _ (by omega), ih _ (by omega), Nat.add_succ 2 t, step_ether]

private def shieldEdge (t : Nat) : Nat :=
  [390, 390, 390, 389, 388, 387, 387, 386, 386, 385, 385, 385].getD t (397 - t)

private theorem shieldEdge_step (t : Nat) :
    shieldEdge (t + 1) < shieldEdge t ∨
    (shieldEdge (t + 1) = shieldEdge t ∧ 8 + t < shieldEdge t ∧
      ether (2 + shieldEdge t) (2 + t) = true) ∨
    397 ≤ t := by
  by_cases h : t < 12
  · exact (show ∀ i : Fin 12, shieldEdge (i.val + 1) < shieldEdge i.val ∨
      (shieldEdge (i.val + 1) = shieldEdge i.val ∧ 8 + i.val < shieldEdge i.val ∧
        ether (2 + shieldEdge i.val) (2 + i.val) = true) ∨ 397 ≤ i.val by decide) ⟨t, h⟩
  have ee (n : Nat) (hn : 12 ≤ n) : shieldEdge n = 397 - n := by
    unfold shieldEdge
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hn)]
    rfl
  rw [ee _ (by omega), ee _ (by omega)]
  omega

private theorem protected_prefix {x y : Nat → Bool}
    (hxy : ∀ p, 1 ≤ p → p ≤ 390 → x p = y p)
    (hy : ∀ p, 8 < p → y p = ether (2 + p) 2) (t : Nat) (ht : t ≤ 397) :
    ∀ p, p ≤ shieldEdge t → drv (wordAt w0111) x t p = drv (wordAt w0111) y t p := by
  induction t with
  | zero =>
    intro p hp
    cases p with
    | zero => rfl
    | succ p =>
      rw [drv_init _ _ _ (by omega), drv_init _ _ _ (by omega)]
      exact hxy _ (by omega) hp
  | succ t ih =>
    intro p hp
    cases p with
    | zero => rfl
    | succ p =>
      have prev := ih (by omega)
      rcases shieldEdge_step t with h | ⟨h, hlo, hb⟩ | h
      · rw [drv, drv, prev p (by omega), prev (p + 1) (by omega), prev (p + 2) (by omega)]
      · rw [drv, drv, prev p (by omega), prev (p + 1) (by omega)]
        by_cases hle : p + 2 ≤ shieldEdge t
        · rw [prev _ hle]
        have hot : drv (wordAt w0111) y t (p + 1) = true := by
          rw [show p + 1 = shieldEdge t by omega, far_ether hy _ _ hlo, hb]
        simp [rule, hot]
      · omega

theorem changed_prefix_0111 {x : Nat → Bool}
    (hbuf : ∀ p, 9 ≤ p → p ≤ 390 → x p = ether (2 + p) 2)
    (hchange : ∃ p, 1 ≤ p ∧ p ≤ 8 ∧ x p ≠ ether (2 + p) 2) :
    ∃ d t, d ≤ 1 ∧ widthAt 2 d + t ≤ 397 ∧ AtWall x d t := by
  let y := fun p => if p ≤ 8 then x p else ether (2 + p) 2
  have hy : ∀ p, 8 < p → y p = ether (2 + p) 2 := fun p hp => by simp [y, Nat.not_le.mpr hp]
  have hxy : ∀ p, 1 ≤ p → p ≤ 390 → x p = y p := by
    intro p _ hp
    by_cases h : p ≤ 8
    · simp [y, h]
    · rw [hy p (by omega), hbuf p (by omega) hp]
  by_cases heq : prefixMask y 8 = Rule30PeriodFourNearWallFlushing.etherMask 2 2 8
  · obtain ⟨p, hp, h8, hn⟩ := hchange
    exact False.elim (hn ((hxy p hp (by omega)).trans
      ((Rule30PeriodFourNearWallFlushing.prefixMask_eq_etherMask_iff y 2 2 8).1 heq p hp h8)))
  have hm : prefixMask y 8 < 2 ^ 8 := prefixMask_lt y 8
  obtain ⟨j, s, d, t, ha, hd, _, hb, hw⟩ :=
    Rule30PeriodFourNearWallFlushing.checkNearWallFlush2P4_sound
      (by decide) (by decide) (by decide)
      Rule30PeriodFourNearWallFlushing.nearWall_eight_checks_pass.2.2.2.2.2 hm heq
  have hw_id : Rule30PeriodFourNearWallFlushing.wordOfId 2 = w0111 := rfl
  rw [hw_id] at ha hw
  rw [← Rule30PeriodFourNearWallFlushing.winDrv_cone_nearWallModel_of_buffer w0111 2 2 8 389 y
        (fun p hp9 _ => hy p (by omega)) hb] at hw
  obtain ⟨ew, he⟩ := normalize_entry ha hw
  rw [ew] at hb
  change widthAt 2 d + t ≤ 397 at hb
  refine ⟨d, t, hd, hb, ?_⟩
  have heq : winDrv w0111 (widthAt 2 d) x t = winDrv w0111 (widthAt 2 d) y t := by
    by_cases h : t < 12
    · apply Rule30PeriodFourLockTower.winDrv_prefix_congr
      intro i hi
      unfold widthAt baseOffset at hi
      exact hxy _ (by omega) (by omega)
    have e : shieldEdge t = 397 - t := by
      unfold shieldEdge
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
      rfl
    apply Rule30Ether.seg_congr
    intro i hi
    apply protected_prefix hxy hy t (by omega)
    rw [e]; omega
  unfold AtWall
  rw [heq]
  exact he

theorem etherSandwich_0111_self_locks_389 {K L J a b : Nat}
    (hk : K ≤ 8) (hl : 389 ≤ L) (hj : J ≤ 10) (hb : b < 2 ^ J) :
    EntersBy (etherSandwich 2 2 K L J a b) 484 := by
  by_cases hd : ∃ p, 1 ≤ p ∧ p ≤ K ∧ a.testBit (p - 1) ≠ ether (2 + p) 2
  · obtain ⟨p, hp, hk', hne⟩ := hd
    let x := etherSandwich 2 2 K L J a b
    have hbuf : ∀ i, 9 ≤ i → i ≤ 390 → x i = ether (2 + i) 2 := by
      intro i hi he
      simp [x, etherSandwich, show ¬ i ≤ K by omega, show K < i by omega, show i ≤ K + L by omega]
    have eq : x p = a.testBit (p - 1) := by simp [x, etherSandwich, hp, hk']
    obtain ⟨d, t, _, ht, hw⟩ := changed_prefix_0111 hbuf ⟨p, hp, by omega, by rwa [eq]⟩
    exact ⟨d, t, by omega, hw⟩
  apply etherSandwich_0111_pure_all_L _ hj hb
  intro p hp he
  exact Decidable.byContradiction (fun h => hd ⟨p, hp, he, h⟩)

theorem etherSandwich_0111_samples {K L J a b : Nat}
    (hk : K ≤ 8) (hl : 389 ≤ L) (hj : J ≤ 10) (hb : b < 2 ^ J) :
    ∀ m, 121 ≤ m → sample (etherSandwich 2 2 K L J a b) m = false := by
  have hw := etherSandwich_0111_self_locks_389 (a := a) hk hl hj hb
  exact fun m hm => zero_of_entry hw m (by omega)

/-! ### Section 3: Exact Preimage Classification at Every Positive Depth (`∀ n ≥ 1`) -/

/-- The seven-periodic row `1001000` with black cells at sites congruent to `1` or `4` mod `7`. -/
def stripeNine (p : Nat) : Bool :=
  (9 : Nat).testBit ((p + 6) % 7)

theorem stripeNine_step (p : Nat) :
    rule (stripeNine p) (stripeNine (p + 1)) (stripeNine (p + 2)) = ether (2 + (p + 1)) 3 := by
  have tab : ∀ i : Fin 7, rule (stripeNine i.val) (stripeNine (i.val + 1))
      (stripeNine (i.val + 2)) = ether (2 + (i.val + 1)) 3 := by decide
  have h := tab ⟨p % 7, by omega⟩
  have eq (i : Nat) : stripeNine (p % 7 + i) = stripeNine (p + i) := by
    unfold stripeNine
    rw [show (p % 7 + i + 6) % 7 = (p + i + 6) % 7 by omega]
  dsimp only at h
  rw [eq 1, eq 2, show stripeNine (p % 7) = stripeNine p from eq 0] at h
  exact h.trans (ether_congr (by omega) rfl)

/-- At tick `n` all positive sites of `drv (wordAt w0111) S` equal the `(2, 2)` aligned ether. -/
def IsEtherPreimage0111 (n : Nat) (S : Nat → Bool) : Prop :=
  ∀ p : Nat, 1 ≤ p → drv (wordAt w0111) S n p = ether (2 + p) (2 + n)

private def target (t : Nat) (a : Bool) (p : Nat) : Bool :=
  if a then stripeNine p else ether (2 + p) (2 + (t + 1))

private def pull (y : Nat → Bool) : Nat → Nat → Bool × Bool → Bool × Bool
  | _, 0, q => q
  | p, n + 1, q =>
    let b := pull y (p + 1) n q
    (xor (y (p + 1)) (b.1 || b.2), b.1)

private def turn (t : Nat) (a : Bool) := pull (target t a) 0 7

private theorem table :
    ∀ t : Fin 4, ∀ a b c : Bool,
      let f := turn t.val a
      let q := (b, c)
      f (f (f q)) = f (f q) ∧
      (f q = q → b = wordAt w0111 t.val → (a = true → t.val = 3) →
        a = false ∧ (c = ether 3 (2 + t.val) ∨ (t.val = 0 ∧ c = true))) := by
  decide +kernel

private theorem read_pair {x y : Nat → Bool}
    (h : ∀ p, rule (x p) (x (p + 1)) (x (p + 2)) = y (p + 1)) (p n : Nat) :
    (x p, x (p + 1)) = pull y p n (x (p + n), x (p + n + 1)) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [pull, show p + (n + 1) = p + 1 + n by omega, ← ih (p + 1), ← h p]
    simp [rule]

private theorem seven {x : Nat → Bool} {t : Fin 4} {a : Bool}
    (h : ∀ p, rule (x p) (x (p + 1)) (x (p + 2)) = target t.val a (p + 1)) (k : Nat) :
    (x (7 * k), x (7 * k + 1)) = turn t.val a (x (7 * (k + 1)), x (7 * (k + 1) + 1)) := by
  have e (p n : Nat) (q : Bool × Bool) :
      pull (target t.val a) (7 * k + p) n q = pull (target t.val a) p n q := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      have he : target t.val a (7 * k + p + 1) = target t.val a (p + 1) := by
        unfold target stripeNine
        rw [show (7 * k + p + 1 + 6) % 7 = (p + 1 + 6) % 7 by omega,
          ether_congr (j := 2 + (7 * k + p + 1)) (j' := 2 + (p + 1)) (by omega) rfl]
      rw [pull, pull, he, Nat.add_assoc, ih]
  rw [read_pair h (7 * k) 7, Nat.mul_succ]
  exact e 0 7 _

private theorem constant_pairs {x : Nat → Bool} {t : Fin 4} {a : Bool}
    (h : ∀ p, rule (x p) (x (p + 1)) (x (p + 2)) = target t.val a (p + 1)) (k : Nat) :
    (x (7 * k), x (7 * k + 1)) = (x 0, x 1) := by
  let b := fun j => (x (7 * j), x (7 * j + 1))
  let f := turn t.val a
  have step (j : Nat) : b j = f (b (j + 1)) := seven h j
  have eq (q : Bool × Bool) : f (f (f q)) = f (f q) := (table t a q.1 q.2).1
  change b k = b 0
  induction k with
  | zero => rfl
  | succ k ih =>
    refine Eq.trans ?_ ih
    rw [step k, step (k + 1), step (k + 1 + 1), eq]

private theorem determine {x z y : Nat → Bool}
    (hx : ∀ p, rule (x p) (x (p + 1)) (x (p + 2)) = y (p + 1))
    (hz : ∀ p, rule (z p) (z (p + 1)) (z (p + 2)) = y (p + 1))
    (he : ∀ k, (x (7 * k), x (7 * k + 1)) = (z (7 * k), z (7 * k + 1))) : x = z := by
  funext p
  have h := read_pair hx p (6 * p)
  rw [show p + 6 * p = 7 * p by omega, he, show 7 * p = p + 6 * p by omega, ← read_pair hz] at h
  exact congrArg Prod.fst h

private theorem ether_step (t p : Nat) :
    rule (ether (2 + p) (2 + t)) (ether (2 + (p + 1)) (2 + t)) (ether (2 + (p + 2)) (2 + t)) =
      ether (2 + (p + 1)) (2 + (t + 1)) := by
  rw [Nat.add_succ 2 t, Rule30Ether.ether_rule]
  congr 1
  exact ether_congr (by omega) rfl

private theorem boundary (t : Nat) : wordAt w0111 t = ether 2 (2 + t) := by
  rw [Nat.add_comm 2 t]
  exact (Rule30Ether.aligned_spec aligned_0111_2 t).symm

private theorem previous {x : Nat → Bool} {t : Nat} {a : Bool}
    (h0 : x 0 = wordAt w0111 t) (ha : a = true → t % 4 = 3)
    (h : ∀ p, rule (x p) (x (p + 1)) (x (p + 2)) = target t a (p + 1)) :
    a = false ∧ (x = (fun p => ether (2 + p) (2 + t)) ∨ (t % 4 = 0 ∧ x = stripeNine)) := by
  let u : Fin 4 := ⟨t % 4, by omega⟩
  have hu : u.val = t % 4 := rfl
  have hy : target t a = target u.val a := by
    funext p
    unfold target
    rw [ether_congr (φ := 2 + (t + 1)) (φ' := 2 + (u.val + 1)) rfl (by omega)]
  rw [hy] at h
  have b : x 0 = wordAt w0111 u.val := by
    rw [h0, Rule30PeriodFourSkeleton.wordAt_0111, Rule30PeriodFourSkeleton.wordAt_0111, hu,
        Nat.mod_mod]
  have fix : turn u.val a (x 0, x 1) = (x 0, x 1) := by
    have h7 := seven h 0
    rw [constant_pairs h (0 + 1)] at h7
    exact h7.symm
  obtain ⟨rfl, hc⟩ := (table u a (x 0) (x 1)).2 fix b ha
  refine ⟨rfl, ?_⟩
  rcases hc with he | ⟨ht, hs⟩
  · left
    let z := fun p => ether (2 + p) (2 + u.val)
    have hz : ∀ p, rule (z p) (z (p + 1)) (z (p + 2)) = target u.val false (p + 1) :=
      ether_step u.val
    have ex : x = z := by
      apply determine h hz
      intro k
      rw [constant_pairs h k, constant_pairs hz k, b, boundary, he]
    rw [ex]
    funext p
    exact ether_congr rfl (by omega)
  · refine Or.inr ⟨ht, ?_⟩
    have hz : ∀ p, rule (stripeNine p) (stripeNine (p + 1)) (stripeNine (p + 2)) =
        target u.val false (p + 1) := by rw [ht]; exact stripeNine_step
    apply determine h hz
    intro k
    rw [constant_pairs h k, constant_pairs hz k, b, ht, hs]
    rfl

private theorem forward {S : Nat → Bool} {n : Nat} (h : IsEtherPreimage0111 n S) :
    IsEtherPreimage0111 (n + 1) S := by
  have e (p : Nat) : drv (wordAt w0111) S n p = ether (2 + p) (2 + n) := by
    cases p with
    | zero => rw [drv_col0, boundary]
    | succ p => exact h _ (by omega)
  intro p hp
  cases p with
  | zero => omega
  | succ p => rw [drv, e, e, e, ether_step]

theorem stripeNine_preimage : IsEtherPreimage0111 1 stripeNine := by
  have e (p : Nat) : drv (wordAt w0111) stripeNine 0 p = stripeNine p := by
    cases p with
    | zero => rfl
    | succ p => exact drv_init _ _ _ (by omega)
  intro p hp
  cases p with
  | zero => omega
  | succ p => rw [drv, e, e, e]; exact stripeNine_step p

theorem preimage_iff {S : Nat → Bool} {n : Nat} (hn : 1 ≤ n) :
    IsEtherPreimage0111 n S ↔
      (∀ p, 1 ≤ p → S p = ether (2 + p) 2) ∨ (∀ p, 1 ≤ p → S p = stripeNine p) := by
  induction n with
  | zero => omega
  | succ t ih =>
    constructor
    · intro h
      have hstep : ∀ p, rule (drv (wordAt w0111) S t p) (drv (wordAt w0111) S t (p + 1))
          (drv (wordAt w0111) S t (p + 2)) = target t false (p + 1) := fun p => h (p + 1) (by omega)
      rcases (previous (drv_col0 _ _ _) (by simp) hstep).2 with h' | ⟨ht, h'⟩
      · cases t with
        | zero => exact Or.inl fun p hp => (drv_init _ _ _ hp).symm.trans (congrFun h' p)
        | succ t => exact (ih (by omega)).mp (fun p _ => congrFun h' p)
      · cases t with
        | zero => exact Or.inr fun p hp => (drv_init _ _ _ hp).symm.trans (congrFun h' p)
        | succ t =>
          have bad : ∀ p, rule (drv (wordAt w0111) S t p) (drv (wordAt w0111) S t (p + 1))
              (drv (wordAt w0111) S t (p + 2)) = target t true (p + 1) :=
            fun p => congrFun h' (p + 1)
          exact absurd (previous (drv_col0 _ _ _) (fun _ => by omega) bad).1 (by decide)
    · intro h
      cases t with
      | zero =>
        rcases h with h | h
        · exact forward (n := 0) fun p hp => (drv_init _ _ _ hp).trans (h p hp)
        · have eq (p : Nat) : drv (wordAt w0111) S 0 p = drv (wordAt w0111) stripeNine 0 p := by
            cases p with
            | zero => rfl
            | succ p => rw [drv_init _ _ _ (by omega), drv_init _ _ _ (by omega), h _ (by omega)]
          intro p hp
          cases p with
          | zero => omega
          | succ p => rw [drv, eq, eq, eq]; exact stripeNine_preimage _ hp
      | succ t => exact forward ((ih (by omega)).mpr h)

/-- Parameterization of the four functions `Nat → Bool` in `IsEtherPreimage0111 n`: the first bit
is the unused site `0`, and the second bit selects `stripeNine` over the `(2, 2)` ether. -/
def preimageRow (q : Bool × Bool) (p : Nat) : Bool :=
  if p = 0 then q.1 else if q.2 then stripeNine p else ether (2 + p) 2

theorem preimageRow_injective {q r : Bool × Bool} (e : preimageRow q = preimageRow r) :
    q = r := by
  have a : q.1 = r.1 := congrFun e 0
  have b : q.2 = r.2 := by
    have hh (v : Bool × Bool) : preimageRow v 1 = v.2 := by
      rcases v with ⟨i, j⟩
      cases j <;> rfl
    rw [← hh q, ← hh r, e]
  exact Prod.ext a b

theorem four_functions {S : Nat → Bool} {n : Nat} (hn : 0 < n) :
    IsEtherPreimage0111 n S ↔ ∃ q : Bool × Bool, S = preimageRow q := by
  rw [preimage_iff hn]
  constructor
  · rintro (h | h)
    · refine ⟨(S 0, false), ?_⟩
      funext p
      cases p with
      | zero => rfl
      | succ p => exact h _ (by omega)
    · refine ⟨(S 0, true), ?_⟩
      funext p
      cases p with
      | zero => rfl
      | succ p => exact h _ (by omega)
  · rintro ⟨⟨b, a⟩, rfl⟩
    cases a
    · left; intro p hp; simp [preimageRow, show p ≠ 0 by omega]
    · right; intro p hp; simp [preimageRow, show p ≠ 0 by omega]

theorem positive_period_iff {S : Nat → Bool} {n : Nat} (hn : 0 < n)
    (h : IsEtherPreimage0111 n S) (k : Nat) :
    (∀ p, 1 ≤ p → S (p + k) = S p) ↔ k % 7 = 0 := by
  obtain ⟨⟨b, a⟩, rfl⟩ := (four_functions hn).mp h
  have e (p j : Nat) (hp : 1 ≤ p) (hj : j % 7 = k % 7) :
      preimageRow (b, a) (p + j) = preimageRow (b, a) (p + k) := by
    simp only [preimageRow, show p + j ≠ 0 by omega, show p + k ≠ 0 by omega, ite_false, stripeNine]
    rw [show (p + j + 6) % 7 = (p + k + 6) % 7 by omega,
        ether_congr (j := 2 + (p + j)) (j' := 2 + (p + k)) (by omega) rfl]
  constructor
  · intro hk
    have check : ∀ u v : Bool, ∀ r : Fin 7,
        (∀ i : Fin 7, preimageRow (u, v) (i.val + 1 + r.val) = preimageRow (u, v) (i.val + 1)) →
        r.val = 0 := by decide +kernel
    exact check b a ⟨k % 7, by omega⟩ fun i =>
      (e (i.val + 1) _ (by omega) (Nat.mod_mod k 7)).trans (hk _ (by omega))
  · intro hk p hp
    exact (e p 0 hp hk.symm).symm

theorem preimage_never_wall {S : Nat → Bool} {n : Nat}
    (h : IsEtherPreimage0111 n S) (d t : Nat) : ¬ AtWall S d t := by
  intro hw
  have he : IsEtherPreimage0111 (n + t) S := by
    clear hw
    induction t with
    | zero => exact h
    | succ t ih => exact forward ih
  obtain ⟨v, hv, eq⟩ := persists_at aligned_0111_2 d t S hw n
  have hwin : winDrv w0111 (widthAt 2 d) S (t + n) =
      Rule30Ether.etherRow 2 ((2 + (n + t)) % 4) (widthAt 2 d) := by
    apply Rule30Ether.seg_congr
    intro i _
    rw [Nat.zero_add, Nat.add_comm t n, he _ (by omega)]
    exact ether_congr rfl (by omega)
  let tail := seg (fun i => ether (2 + (widthAt 2 d + i + 1)) ((2 + (n + t)) % 4)) 1
  apply no_short_frame_at 2 d (d + 2) (2 + (n + t)) ((t + n) % 4 + 2) (by omega) [] v tail hv
  rw [frameAt_ether, List.append_nil, ← eq, hwin,
      show depthAt 2 (d + 2) = widthAt 2 d + 1 by unfold depthAt widthAt; omega]
  unfold Rule30Ether.etherRow
  rw [seg_join]

/-! ### Section 4: All-Length Perturbations of `stripeNine`, Preimage Sandwiches, and Sharp Bounds -/

theorem preimage_cone {x S c : Nat → Bool} {K N : Nat}
    (h : ∀ p, K < p → p ≤ N → x p = S p) (t p : Nat)
    (hl : K = 0 ∨ K + t < p) (hr : p + t ≤ N) : drv c x t p = drv c S t p := by
  induction t generalizing p with
  | zero =>
    cases p with
    | zero => rfl
    | succ p =>
      rw [drv_init _ _ _ (by omega), drv_init _ _ _ (by omega), h _ (by omega) (by omega)]
  | succ t ih =>
    cases p with
    | zero => rfl
    | succ p =>
      rw [drv, drv, ih p (by omega) (by omega), ih (p + 1) (by omega) (by omega),
          ih (p + 2) (by omega) (by omega)]

private theorem restart {x : Nat → Bool} {H : Nat}
    (h : EntersBy (drv (wordAt w0111) x 4) H) : EntersBy x (4 + H) := by
  obtain ⟨d, t, ht, hw⟩ := h
  refine ⟨d, 4 + t, by omega, ?_⟩
  have e : winDrv w0111 (widthAt 2 d) x (4 + t) =
      winDrv w0111 (widthAt 2 d) (drv (wordAt w0111) x 4) t := by
    apply Rule30Ether.seg_congr
    intro i _
    exact drv_mul4_add w0111 x 1 t _
  unfold AtWall
  rw [e, show (4 + t) % 4 = t % 4 by omega]
  exact hw

private theorem changed_rightmost {x S c : Nat → Bool} {p N : Nat}
    (hp : 1 ≤ p) (hne : x p ≠ S p) (he : ∀ i, p < i → i ≤ N → x i = S i)
    (t : Nat) (ht : p + 2 * t ≤ N) : drv c x t (p + t) ≠ drv c S t (p + t) := by
  induction t with
  | zero => rwa [Nat.add_zero, drv_init _ _ _ hp, drv_init _ _ _ hp]
  | succ t ih =>
    rw [show p + (t + 1) = p + t + 1 by omega, drv, drv,
        preimage_cone he t (p + t + 1) (by omega) (by omega),
        preimage_cone he t (p + t + 2) (by omega) (by omega)]
    have neq : ∀ a b r s : Bool, a ≠ b → rule a r s ≠ rule b r s := by decide
    exact neq _ _ _ _ (ih (by omega))

theorem preimage4_changed_prefix {x S : Nat → Bool} {K L : Nat}
    (hs : IsEtherPreimage0111 4 S) (hk : K ≤ 4) (hl : 394 ≤ L)
    (hb : ∀ p, K < p → p ≤ K + L → x p = S p)
    (hc : ∃ p, 1 ≤ p ∧ p ≤ K ∧ x p ≠ S p) : EntersBy x 388 := by
  have last : ∃ p, 1 ≤ p ∧ p ≤ K ∧ x p ≠ S p ∧ ∀ i, p < i → i ≤ K + L → x i = S i := by
    clear hk hl
    suffices claim : ∀ j, j ≤ K → (∃ p, 1 ≤ p ∧ p ≤ j ∧ x p ≠ S p) →
        (∀ i, j < i → i ≤ K + L → x i = S i) →
        ∃ p, 1 ≤ p ∧ p ≤ K ∧ x p ≠ S p ∧ ∀ i, p < i → i ≤ K + L → x i = S i from
      claim K (by omega) hc hb
    intro j
    induction j with
    | zero => rintro _ ⟨p, hp, hj, _⟩; omega
    | succ j ih =>
      rintro hj ⟨p, hp, hj', hn⟩ e
      by_cases h : x (j + 1) = S (j + 1)
      · have h' : p ≠ j + 1 := by rintro rfl; contradiction
        apply ih (by omega) ⟨p, hp, by omega, hn⟩
        intro i hi hi'
        rcases (by omega : i = j + 1 ∨ j + 1 < i) with rfl | hn'
        · exact h
        · exact e _ hn' hi'
      · exact ⟨j + 1, by omega, hj, h, e⟩
  obtain ⟨p, hp, hle, hne, he⟩ := last
  have hbuf : ∀ i, 9 ≤ i → i ≤ 390 → drv (wordAt w0111) x 4 i = ether (2 + i) 2 := by
    intro i hi hi'
    rw [preimage_cone hb 4 i (by omega) (by omega), hs _ (by omega)]
    exact ether_congr rfl rfl
  have ne : drv (wordAt w0111) x 4 (p + 4) ≠ ether (2 + (p + 4)) 2 := by
    have h := changed_rightmost (c := wordAt w0111) hp hne he 4 (by omega)
    rw [hs _ (by omega), ether_congr (φ := 2 + 4) (φ' := 2) rfl rfl] at h
    exact h
  obtain ⟨d, t, _, ht, hw⟩ := changed_prefix_0111 hbuf ⟨p + 4, by omega, by omega, ne⟩
  unfold widthAt at ht
  exact restart (H := 384) ⟨d, t, by omega, hw⟩

private theorem initial_tracks {x : Nat → Bool} {M i z : Nat}
    (h : ∀ j, z.testBit (M * j + i) = x (j + 1)) (W : Nat) : Tracks0111 M i z x 0 W := by
  intro n _
  apply List.ext_getElem
  · rw [laneWin_length, winDrv_length]
  · intro j hj hk
    have lt : j < n := by rw [laneWin_length] at hj; exact hj
    have a := laneWin_getD M i n z j lt
    have b := winDrv_getD w0111 n x 0 j lt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at a
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at b
    rw [a, b, h, drv_init _ _ _ (by omega)]

private theorem lastSteps_sound {M i : Nat} (hi : i < M) (R : Nat → Bool) (D : Nat) :
    ∀ k t x : Nat, t % 4 = 0 → Tracks0111 M i x R t (widthAt 2 D + 4 * k) →
      lastSteps M D k t x = true →
      (∃ d, d ≤ D ∧ AtWall R d (t + 4 * k)) ∧ ∀ m, t ≤ 4 * m → sample R m = false
  | 0, t, x, ht, a, h => by
    obtain ⟨d, hd, hw⟩ := checked hi (D := D) ht (by omega) a h
    exact ⟨⟨d, hd, hw⟩, fun m hm => wall_zero hw m hm⟩
  | n + 1, t, x, ht, a, h => by
    unfold lastSteps at h
    cases hz : Nat.beq (Nat.land x (onesMaskP4 M)) 0
    · rw [hz] at h; contradiction
    rw [hz] at h
    change letBoxP4 _ _ = true at h
    rw [letBoxP4_eq] at h
    rw [show widthAt 2 D + 4 * (n + 1) = widthAt 2 D + 4 * n + 4 by omega] at a
    obtain ⟨hw, tail⟩ := lastSteps_sound hi R D n (t + 4) _ (by omega)
      (advance_tracks hi 4 (widthAt 2 D + 4 * n) a) h
    rw [show t + 4 * (n + 1) = t + 4 + 4 * n by omega]
    refine ⟨hw, ?_⟩
    intro m hm
    by_cases hl : t + 4 ≤ 4 * m
    · exact tail m hl
    have zero : (x &&& onesMaskP4 M) = 0 := Nat.eq_of_beq_eq_true hz
    have bit := congrArg (fun y : Nat => y.testBit i) zero
    change (x &&& onesMaskP4 M).testBit i = (0 : Nat).testBit i at bit
    rw [Nat.testBit_and, onesMaskP4_bit, decide_eq_true hi, Bool.and_true, Nat.zero_testBit] at bit
    have link := laneWin_getD M i 1 x 0 (by decide)
    rw [a 1 (by omega), winDrv_getD _ _ _ _ _ (by decide), Nat.mul_zero, Nat.zero_add i, bit] at link
    change drv (wordAt w0111) R (4 * m) 1 = false
    rw [show 4 * m = t by omega]
    exact link

private theorem stripe_xor (p : Nat) :
    xor (xor (ether (2 + p) 0) (ether (2 + p) 2)) (ether (5 + p) 3) = stripeNine p := by
  have q : ∀ j : Fin 7,
      xor (xor (ether (2 + j.val) 0) (ether (2 + j.val) 2)) (ether (5 + j.val) 3) =
        stripeNine j.val := by decide
  have e := q ⟨p % 7, by omega⟩
  dsimp only at e
  unfold stripeNine at *
  rw [ether_congr (j := 2 + p) (j' := 2 + p % 7) (φ := 0) (by omega) rfl,
      ether_congr (j := 2 + p) (j' := 2 + p % 7) (φ := 2) (by omega) rfl,
      ether_congr (j := 5 + p) (j' := 5 + p % 7) (φ := 3) (by omega) rfl, e,
      show (p % 7 + 6) % 7 = (p + 6) % 7 by omega]

private theorem stripe_tracks {x : Nat → Bool} {B r : Nat} (hr : r < 7)
    (hp : ∀ p, 1 ≤ p → p ≤ B + r → x p = stripeNine p)
    (hz : ∀ p, B + r + 9 < p → x p = false) (W : Nat) :
    Tracks0111 3584 (512 * r + prefixMask (fun j => x (B + r + j)) 9) (stripeStart B) x 0 W := by
  let y := fun j => x (B + r + j)
  let m := prefixMask y 9
  have hm : m < 512 := prefixMask_lt y 9
  apply initial_tracks
  intro j
  have bit (a s : Nat) : (init7ResPlanesP4 a s B 9).testBit (3584 * j + (512 * r + m)) =
      etherPerturbed a s (B + r) 9 m (j + 1) := by
    have e := laneWin_init7ResPlanesP4 w0111 a s B 9 (j + 1) hr (mask := m) hm
    change laneWin 3584 (512 * r + m) _ _ = _ at e
    rw [← laneWin_getD 3584 (512 * r + m) (j + 1) _ j (by omega), e,
        winDrv_getD _ _ _ _ _ (by omega), drv_init _ _ _ (by omega)]
  change ((_ ^^^ _ ^^^ _) : Nat).testBit (3584 * j + (512 * r + m)) = _
  rw [Nat.testBit_xor, Nat.testBit_xor, bit, bit, bit]
  by_cases le : j + 1 ≤ B + r
  · simpa [etherPerturbed, le, hp _ (by omega) le] using stripe_xor (j + 1)
  by_cases he : j + 1 ≤ B + r + 9
  · have e : m.testBit (j + 1 - (B + r) - 1) = x (j + 1) := by
      have h := prefixMask_testBit y 9 (j + 1 - (B + r) - 1) (by omega)
      change _ = x (B + r + (j + 1 - (B + r) - 1 + 1)) at h
      rwa [show B + r + (j + 1 - (B + r) - 1 + 1) = j + 1 by omega] at h
    simp [etherPerturbed, le, he, show B + r < j + 1 by omega, e]
  simp [etherPerturbed, le, he, hz (j + 1) (by omega)]

private theorem stripe_base {x : Nat → Bool} {L : Nat} (hl : L < 56)
    (hp : ∀ p, 1 ≤ p → p ≤ L → x p = stripeNine p)
    (hz : ∀ p, L + 9 < p → x p = false) :
    (∃ d, AtWall x d 436) ∧ (49 ≤ L → ∀ m, 1 ≤ m → sample x m = false) := by
  have test : stripeTest (7 * (L / 7)) = true := by
    have e : ∀ j : Fin 8, stripeTest (7 * j.val) = true := by
      intro j
      match j with
      | ⟨0, _⟩ => exact stripe_0
      | ⟨1, _⟩ => exact stripe_7
      | ⟨2, _⟩ => exact stripe_14
      | ⟨3, _⟩ => exact stripe_21
      | ⟨4, _⟩ => exact stripe_28
      | ⟨5, _⟩ => exact stripe_35
      | ⟨6, _⟩ => exact stripe_42
      | ⟨7, _⟩ => exact stripe_49
    exact e ⟨L / 7, by omega⟩
  generalize e : 7 * (L / 7) = B at test
  have er : L = B + L % 7 := by omega
  generalize eq : L % 7 = r at er
  have hr : r < 7 := by omega
  rw [er] at hp hz
  have a := stripe_tracks hr hp hz 505
  have hm := prefixMask_lt (fun j => x (B + r + j)) 9
  have hi : 512 * r + prefixMask (fun j => x (B + r + j)) 9 < 3584 := by omega
  unfold stripeTest at test
  simp only [letBoxP4_eq] at test
  by_cases hb : B = 49
  · rw [ite_eq_left hb] at test
    obtain ⟨⟨d, _, hw⟩, hs⟩ := lastSteps_sound hi x 8 108 4 _ (by decide)
      (advance_tracks hi 4 501 a) test
    exact ⟨⟨d, hw⟩, fun _ m h => hs m (by omega)⟩
  · rw [ite_eq_right hb] at test
    have b := advance_tracks hi 224 281 a
    have c := advance_tracks hi 128 153 b
    obtain ⟨⟨d, _, hw⟩, _⟩ := lastSteps_sound hi x 8 0 436 _ (by decide)
      (advance_tracks hi 84 69 c) test
    exact ⟨⟨d, hw⟩, by omega⟩

private theorem extend_seven {x : Nat → Bool}
    (hp : ∀ p, 1 ≤ p → p ≤ 8 → x p = stripeNine p)
    (hs : ∀ m, 1 ≤ m → sample (fun i => x (7 + i)) m = false) (t : Nat) :
    (∀ p, p ≤ 7 → drv (wordAt w0111) x (t + 1) p = ether (2 + p) (2 + (t + 1))) ∧
    (∀ p, drv (wordAt w0111) x (t + 1) (7 + p) =
      drv (wordAt w0111) (fun i => x (7 + i)) (t + 1) p) := by
  let y := fun i => x (7 + i)
  have push (u : Nat)
      (h : ∀ p, drv (wordAt w0111) x u (7 + p) = drv (wordAt w0111) y u p)
      (e : ∀ p, p ≤ 7 → drv (wordAt w0111) x (u + 1) p = ether (2 + p) (2 + (u + 1))) :
      ∀ p, drv (wordAt w0111) x (u + 1) (7 + p) = drv (wordAt w0111) y (u + 1) p := by
    intro p
    cases p with
    | zero =>
      rw [Nat.add_zero, e _ (by decide), drv_col0, boundary]
      exact ether_congr rfl rfl
    | succ p =>
      rw [show 7 + (p + 1) = 7 + p + 1 by omega, drv, drv, h]
      rw [show 7 + p + 1 = 7 + (p + 1) by omega, show 7 + p + 2 = 7 + (p + 2) by omega, h, h]
  induction t with
  | zero =>
    have h (p : Nat) : drv (wordAt w0111) x 0 (7 + p) = drv (wordAt w0111) y 0 p := by
      cases p with
      | zero => rw [drv_init _ _ _ (by decide), hp _ (by decide) (by decide)]; rfl
      | succ p => rw [drv_init _ _ _ (by omega), drv_init _ _ _ (by omega)]
    have e (p : Nat) (hl : p ≤ 7) : drv (wordAt w0111) x 1 p = ether (2 + p) (2 + 1) := by
      have hc := preimage_cone (K := 0) (c := wordAt w0111) hp 1 p (.inl rfl) (by omega)
      cases p with
      | zero => rfl
      | succ p => exact hc.trans (stripeNine_preimage _ (by omega))
    exact ⟨e, push 0 h e⟩
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih
    have e (p : Nat) (hl : p ≤ 7) :
        drv (wordAt w0111) x (t + 1 + 1) p = ether (2 + p) (2 + (t + 1 + 1)) := by
      cases p with
      | zero => rw [drv_col0, boundary]
      | succ p =>
        rw [drv, h1 p (by omega), h1 (p + 1) hl, ← ether_step (t + 1) p]
        by_cases he : p + 2 ≤ 7
        · rw [h1 _ he]
        have ep : p = 6 := by omega
        subst p
        by_cases hm : (t + 1) % 4 = 0
        · have z := hs ((t + 1) / 4) (by omega)
          change drv (wordAt w0111) _ (4 * ((t + 1) / 4)) 1 = false at z
          rw [show 4 * ((t + 1) / 4) = t + 1 by omega] at z
          rw [show 6 + 2 = 7 + 1 by decide, h2 1, z,
              ether_congr (j := 2 + (7 + 1)) (j' := 3) (φ := 2 + (t + 1)) (φ' := 2) rfl (by omega)]
          rfl
        · have b : ether (2 + (6 + 1)) (2 + (t + 1)) = true := by
            rw [ether_congr (j := 2 + (6 + 1)) (j' := 2) rfl rfl, ← boundary,
                Rule30PeriodFourSkeleton.wordAt_0111]
            exact decide_eq_true (by omega)
          rw [b]; simp [rule]
    exact ⟨e, push (t + 1) h2 e⟩

theorem stripeNine_nine_bits {x : Nat → Bool} {L : Nat}
    (hp : ∀ p, 1 ≤ p → p ≤ L → x p = stripeNine p)
    (hz : ∀ p, L + 9 < p → x p = false) :
    (∃ d, AtWall x d 436) ∧ (49 ≤ L → ∀ m, 1 ≤ m → sample x m = false) := by
  induction L using Nat.strongRecOn generalizing x with
  | ind L ih =>
    by_cases hl : L < 56
    · exact stripe_base hl hp hz
    let y := fun p => x (7 + p)
    have e (p : Nat) (h : 1 ≤ p) (h' : p ≤ L - 7) : y p = stripeNine p := by
      unfold y
      rw [hp _ (by omega) (by omega)]
      unfold stripeNine
      rw [show (7 + p + 6) % 7 = (p + 6) % 7 by omega]
    obtain ⟨⟨d, v, hv, hw⟩, hs⟩ := ih (L - 7) (by omega) e (fun p h => hz _ (by omega))
    have ext := extend_seven (fun p h he => hp p h (by omega : p ≤ L)) (hs (by omega))
    constructor
    · refine ⟨d + 1, v, hv, ?_⟩
      rw [show widthAt 2 (d + 1) = 7 + widthAt 2 d by unfold widthAt; omega]
      unfold winDrv Rule30Ether.rowOf
      rw [seg_join, frameAt]
      have cat {a b c d : List Bool} (h : a = b) (e : c = d) : a ++ c = b ++ d := by rw [h, e]
      refine cat ?_ ?_
      · unfold Rule30PeriodFourLockTower.brickAt Rule30Ether.etherRow
        apply Rule30Ether.seg_congr
        intro i hi
        rw [Nat.zero_add]
        exact ((ext 435).1 (i + 1) (by omega)).trans (ether_congr rfl rfl)
      · refine Eq.trans ?_ hw
        unfold winDrv Rule30Ether.rowOf
        apply Rule30Ether.seg_congr
        intro i _
        rw [Nat.zero_add, Nat.zero_add, show 7 + i + 1 = 7 + (i + 1) by omega]
        exact (ext 435).2 _
    · intro _ m hm
      have b := (ext (4 * m - 1)).1 1 (by decide)
      rw [show 4 * m - 1 + 1 = 4 * m by omega, ether_congr (φ' := 2) rfl (by omega)] at b
      exact b

theorem preimage_outer_enters_all_L {x S : Nat → Bool} {n L : Nat} (hn : 0 < n)
    (hs : IsEtherPreimage0111 n S) (hp : ∀ p, 1 ≤ p → p ≤ L → x p = S p)
    (hz : ∀ p, L + 9 < p → x p = false) : EntersBy x 484 := by
  rcases (preimage_iff hn).mp hs with he | he
  · exact ether_prefix_ten (L := L) (fun i h l => (hp i h l).trans (he i h))
      (fun i h => hz i (by omega))
  · obtain ⟨d, hw⟩ := (stripeNine_nine_bits (L := L) (fun i h l => (hp i h l).trans (he i h)) hz).1
    exact ⟨d, 436, by decide, hw⟩

theorem preimage_outer_samples {x S : Nat → Bool} {n L K : Nat}
    (hs : IsEtherPreimage0111 n S) (hk : K ≤ 9 ∨ K + 2 * n ≤ 10)
    (hp : ∀ p, 1 ≤ p → p ≤ L → x p = S p) (hz : ∀ p, L + K < p → x p = false) :
    EntersBy x 484 ∧ ∀ m, 121 ≤ m → sample x m = false := by
  suffices e : EntersBy x 484 from ⟨e, fun m hm => zero_of_entry e m (by omega)⟩
  cases n with
  | zero =>
    apply ether_prefix_ten (L := L) _ (fun p h => hz p (by omega))
    intro p h l
    exact (hp _ h l).trans ((drv_init _ _ _ h).symm.trans (hs _ h))
  | succ n => exact preimage_outer_enters_all_L (by omega) hs hp (fun p h => hz p (by omega))

theorem preimage4_sandwich_self_locks {x S : Nat → Bool} {K L : Nat}
    (hs : IsEtherPreimage0111 4 S) (hk : K ≤ 4) (hl : 394 ≤ L)
    (hb : ∀ p, K < p → p ≤ K + L → x p = S p)
    (hc : (∃ p, 1 ≤ p ∧ p ≤ K ∧ x p ≠ S p) ∨
      ((∀ p, 1 ≤ p → p ≤ K → x p = S p) ∧ ∀ p, K + L + 9 < p → x p = false)) :
    EntersBy x 484 ∧ ∀ m, 121 ≤ m → sample x m = false := by
  suffices e : EntersBy x 484 from ⟨e, fun m hm => zero_of_entry e m (by omega)⟩
  rcases hc with h | ⟨h, hz⟩
  · obtain ⟨d, t, ht, hw⟩ := preimage4_changed_prefix hs hk hl hb h
    exact ⟨d, t, by omega, hw⟩
  · apply preimage_outer_enters_all_L (by decide : 0 < 4) hs _ hz
    intro p hp he
    by_cases hle : p ≤ K
    · exact h p hp hle
    · exact hb p (by omega) he

theorem singleton_eastRow_ne_etherPerturbed_0111_all_L {T L K mask : Nat}
    (hc : ∀ u, center (T + u) = wordAt w0111 u) (hK : K ≤ 10) (hm : mask < 2 ^ K) :
    eastRow T ≠ etherPerturbed 2 2 L K mask := by
  intro heq
  obtain ⟨d, t, _, hw⟩ := etherPerturbed_0111_ten_bit_enters_all_L L hK hm
  rw [← heq] at hw
  exact (singleton_never_enters_period_four_tower_all_d aligned_0111_2 hc d t).1 hw

theorem singleton_preimage_slab {S : Nat → Bool} {K L T : Nat}
    (hc : ∀ u, center (T + u) = wordAt w0111 u)
    (hs : IsEtherPreimage0111 4 S) (hk : K ≤ 4) (hl : 394 ≤ L)
    (hb : ∀ p, K < p → p ≤ K + L → eastRow T p = S p) :
    (∀ p, 1 ≤ p → p ≤ K → eastRow T p = S p) ∧ K + L + 9 < T := by
  have no {H : Nat} (h : EntersBy (eastRow T) H) : False := by
    obtain ⟨d, t, _, hw⟩ := h
    exact (singleton_never_enters_period_four_tower_all_d aligned_0111_2 hc d t).1 hw
  have hi (p : Nat) (h : 1 ≤ p) (l : p ≤ K) : eastRow T p = S p :=
    Decidable.byContradiction (fun hn =>
      no (preimage4_changed_prefix hs hk hl hb ⟨p, h, l, hn⟩))
  refine ⟨hi, ?_⟩
  by_cases ht : K + L + 9 < T
  · exact ht
  exact False.elim (no (preimage4_sandwich_self_locks hs hk hl hb
    (.inr ⟨hi, fun p h => (eastRow_finSupp T).2 p (by omega)⟩)).1)

private theorem encode_etherPerturbed (L m x : Nat) (hx : x < 2 ^ (L + 10))
    (h : ∀ p : Fin (L + 11), etherPerturbed 2 2 L 10 m p.val = rowOfNat x p.val) :
    etherPerturbed 2 2 L 10 m = rowOfNat x := by
  funext p
  by_cases hl : L + 10 < p
  · rw [(etherPerturbed_finSupp 2 2 L 10 m).2 p hl, rowOfNat_gt hx p hl]
  exact h ⟨p, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem short_needs_eleven :
    AtWall (etherPerturbed 2 2 65 10 588) 11 10 ∧
    ∀ e u, e ≤ 10 → ¬ AtWall (etherPerturbed 2 2 65 10 588) e u := by
  suffices h : AtWall (etherPerturbed 2 2 65 10 588) 11 10 from
    ⟨h, fun e u he => no_lower_entry h e u (by omega)⟩
  rw [encode_etherPerturbed 65 588 21715449023589549644082 (by decide) (by decide +kernel)]
  unfold AtWall
  rw [packed_window]
  exact ⟨seg (130 : Nat).testBit 13, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem ten_bit_time_attained : FirstAt (etherPerturbed 2 2 52 10 601) 484 := by
  rw [encode_etherPerturbed 52 601 2708010909796440370 (by decide) (by decide +kernel)]
  exact first_zero _ _ (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem stripe_nine_time_attained :
    (∀ p, 1 ≤ p → p ≤ 12 → rowOfNat 2094217 p = stripeNine p) ∧
    (∀ p, 12 + 9 < p → rowOfNat 2094217 p = false) ∧
    FirstAt (rowOfNat 2094217) 436 := by
  refine ⟨?_, rowOfNat_gt (by decide), first_zero _ _ (by decide +kernel) (by decide +kernel)⟩
  intro p _ hp
  exact (show ∀ i : Fin 13, rowOfNat 2094217 i.val = stripeNine i.val by decide) ⟨p, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem ten_outer_bits_exceed_488 :
    (∀ p, 1 ≤ p → p ≤ 7 → rowOfNat 78857 p = stripeNine p) ∧
    (∀ p, 7 + 10 < p → rowOfNat 78857 p = false) ∧
    sample (rowOfNat 78857) 148 = true ∧ ¬ EntersBy (rowOfNat 78857) 488 := by
  have e : sample (rowOfNat 78857) 148 = true := by rw [sample_rowOfNat]; decide +kernel
  refine ⟨?_, rowOfNat_gt (by decide), e, fun h =>
    absurd (zero_of_entry h 148 (by decide)) (by rw [e]; decide)⟩
  intro p _ hp
  exact (show ∀ i : Fin 8, rowOfNat 78857 i.val = stripeNine i.val by decide) ⟨p, by omega⟩

end Ruliology.CellularAutomata.Rule30PeriodFour0111Preimages
