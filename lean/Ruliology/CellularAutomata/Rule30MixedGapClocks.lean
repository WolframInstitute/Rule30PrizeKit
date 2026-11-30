module

public import Ruliology.CellularAutomata.Rule30Certificates.MixedGapClocks
public import Ruliology.CellularAutomata.Rule30Certificates.MixedGapClocksSeven
public import Ruliology.CellularAutomata.Rule30RankedWords

/-!
# Excluding cyclic mixtures of isolated black ticks with seven-white gaps

For every finite list of gaps, each equal to seven or at least nine and some at least 22,
the pulse blocks of this list cannot form an eventual period of the singleton center.
The independent rank certificate imported here also excludes the pure seven-white clock.

Contributors: Dusty Galindo; OpenAI Codex (GPT-6.2 Astra).
-/

@[expose] public section

/-! The invariant twelve-cell strip prescribes the masked response to each admissible pulse
and to each concatenation of them. -/
namespace Ruliology.CellularAutomata.Rule30MixedGapClocks.Rank
open Ruliology.CellularAutomata Rule30StripCertificates Rule30RunEnvelopes Rule30RankedWords
open Rule30Jen Rule30MaskedJen

def pulse (q : Nat) : List Bool := true :: List.replicate q false

theorem apply_whites (q A : Nat) : applyWord 12 (List.replicate q false) A = Strip.W q A := by
  induction q with
  | zero => rfl
  | succ q ih => rw [whites_add 12 q 1 A,ih]; rfl

theorem apply_pulse (q A : Nat) : applyWord 12 (pulse q) A = Strip.mac q A :=
  apply_whites q _

private theorem reads_take {t : Nat} {w : List Bool} (h : Reads t w) (i : Nat) :
    Reads t (w.take i) := by
  intro k hk
  have hi : k<i := by simp only [List.length_take] at hk; omega
  have hw : k<w.length := by simp only [List.length_take] at hk; omega
  simpa [List.getD_eq_getElem?_getD,List.getElem?_take,hi] using h k hw

/-- The black letter has masked output true. Within the ensuing white run the third and all
later white phases have output true. -/
theorem ranked_pulse (q : Nat) (safe : Strip.Safe q) :
    Ranked 12 Strip.E (fun _ => 0) (pulse q) (fun _ i => decide (i=0 ∨ 3≤i)) := by
  intro t h hs
  have end_mem := code_word h hs
  rw [apply_pulse] at end_mem
  refine ⟨Strip.stableE q safe _ end_mem,Nat.le_refl _,fun _ i hi => ?_⟩
  have hc := h i hi
  cases i with
  | zero =>
    have hc' : cell t 0=true := by simpa [pulse] using hc
    simp [orCol,hc']
  | succ j =>
    have jq : j<q := by simpa [pulse] using hi
    have hc' : cell (t+(j+1)) 0=false := by simpa [pulse,List.getD_eq_getElem?_getD,List.getElem?_replicate,jq] using hc
    have cut_eq : (pulse q).take (j+1)=pulse j := by simp [pulse,List.take_replicate,Nat.min_eq_left (by omega : j≤q)]
    have mid := code_word (reads_take h (j+1)) hs
    rw [cut_eq,apply_pulse] at mid
    have hm : (Strip.mac j Strip.E).testBit (code 12 (t+(j+1)))=true := by
      simpa [pulse] using mid
    have val := Strip.mask j (code 12 (t+(j+1))) (enc_encRow 12 _ 0).1 hm
    have bit := (enc_encRow 12 (t+(j+1)) 0).2 0 (by decide)
    change (code 12 (t+(j+1))).testBit 0=cell (t+(j+1)) 1 at bit
    rw [bit] at val
    simp [orCol,hc',val,show (3≤j+1) ↔ 2≤j by omega]

/-- A single phase table exists for every listed concatenation, including the empty one. -/
theorem ranked_gaps (gaps : List Nat) (safe : ∀ q ∈ gaps, Strip.Safe q) :
    ∃ g, Ranked 12 Strip.E (fun _ => 0) (gaps.flatMap pulse) g := by
  induction gaps with
  | nil => exact ⟨fun _ _ => false,ranked_nil _ _ _ _⟩
  | cons q qs ih =>
    obtain ⟨g,hg⟩ := ih (fun r hr => safe r (by simp [hr]))
    exact ⟨_,ranked_append (ranked_pulse q (safe q (by simp))) hg⟩

end Ruliology.CellularAutomata.Rule30MixedGapClocks.Rank

/-! Excluding periodic mixtures of isolated black ticks for the singleton center.
The two finite sets and their masked responses are certified in Strip. -/

namespace Ruliology.CellularAutomata.Rule30MixedGapClocks
open Ruliology.CellularAutomata
open Rule30StripCertificates Rule30RunEnvelopes Rule30RankedWords Strip Rank

abbrev blocks (gaps : List Nat) := gaps.flatMap pulse

theorem preserves (B : Nat) (one : ∀ q, Safe q → Sub (mac q B) B)
    (qs : List Nat) (safe : ∀ q ∈ qs, Safe q) : Sub (applyWord 12 (blocks qs) B) B := by
  induction qs with
  | nil => exact sub_refl B
  | cons q qs ih =>
    change Sub (applyWord 12 (pulse q ++ blocks qs) B) B
    rw [apply_append, apply_pulse]
    exact sub_trans (word_mono 12 (one q (safe q (by simp))) _) (ih (fun r hr => safe r (by simp [hr])))

theorem first_period (qs : List Nat) (hn : qs ≠ []) (safe : ∀ q ∈ qs, Safe q) :
    Sub (applyWord 12 (blocks qs) (fullSet 12)) F := by
  cases qs with
  | nil => exact (hn rfl).elim
  | cons q qs =>
    change Sub (applyWord 12 (pulse q ++ blocks qs) (fullSet 12)) F
    rw [apply_append, apply_pulse]
    exact sub_trans (word_mono 12 (entry q (safe q (by simp))) _)
      (preserves F stableF qs (fun r hr => safe r (by simp [hr])))

theorem reset_period (qs : List Nat) (safe : ∀ q ∈ qs, Safe q) (large : ∃ q ∈ qs, 22 ≤ q) :
    Sub (applyWord 12 (blocks qs) F) E := by
  induction qs with
  | nil => obtain ⟨q,h,_⟩ := large; simp at h
  | cons q qs ih =>
    have rest : ∀ r ∈ qs, Safe r := fun r hr => safe r (by simp [hr])
    change Sub (applyWord 12 (pulse q ++ blocks qs) F) E
    rw [apply_append, apply_pulse]
    by_cases h : 22 ≤ q
    · exact sub_trans (word_mono 12 (reset q h) _) (preserves E stableE _ rest)
    · have next : ∃ r ∈ qs, 22 ≤ r := by
        obtain ⟨r,hr,hl⟩ := large
        rcases List.mem_cons.mp hr with he | hm
        · exact (h (he ▸ hl)).elim
        · exact ⟨r,hm,hl⟩
      exact sub_trans (word_mono 12 (stableF q (safe q (by simp))) _) (ih rest next)

/-- The center of the single black cell cannot eventually repeat any such word,
even if the proposed onset is arbitrarily late. -/
theorem excluded (qs : List Nat) (safe : ∀ q ∈ qs, q = 7 ∨ 9 ≤ q)
    (large : ∃ q ∈ qs, 22 ≤ q) : ¬ EventuallyWord (blocks qs) := by
  have hn : qs ≠ [] := by rintro rfl; obtain ⟨q,h,_⟩ := large; simp at h
  have hp : 0 < (blocks qs).length := by
    cases qs with
    | nil => exact (hn rfl).elim
    | cons q qs => simp [blocks, pulse]
  obtain ⟨g,hr⟩ := ranked_gaps qs safe
  apply no_word_ranked 12 E 2 (fun _ => 0) (blocks qs) g hp _ hr
  exact sub_trans (word_mono 12 (first_period qs hn safe) _) (reset_period qs safe large)

/-- One gap of length 22, with any number of gaps of length 7.
The unique long gap identifies a single phase of each cycle. -/
theorem marked_family (m : Nat) :
    ¬ EventuallyWord (blocks (22 :: List.replicate m 7)) := by
  apply excluded
  · intro q h
    rcases List.mem_cons.mp h with he | hm
    · omega
    · exact Or.inl (List.eq_of_mem_replicate hm)
  · exact ⟨22, by simp, by decide⟩

/-- There is a two-gap exclusion with a seven-white gap at every length at least 31. -/
theorem two_gaps (q : Nat) (h : 22 ≤ q) : ¬ EventuallyWord (blocks [7, q]) := by
  apply excluded
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  · exact ⟨q, by simp, h⟩

/-- The singleton center cannot eventually repeat the pure seven-white clock. -/
theorem seven_white_one_black : ¬ EventuallyWord Seven.clock := Seven.seven_white_one_black

def countGe20 : List Nat → Nat
  | [] => 0
  | q :: qs => (if 20 ≤ q then 1 else 0) + countGe20 qs

private theorem countGe20_append : ∀ (u v : List Nat),
    countGe20 (u ++ v) = countGe20 u + countGe20 v
  | [], _ => by simp [countGe20]
  | q :: u, v => by simp only [List.cons_append, countGe20, countGe20_append u v]; omega

private theorem countGe20_pos_of_exists : ∀ {qs : List Nat},
    (∃ q ∈ qs, 20 ≤ q) → 1 ≤ countGe20 qs
  | [], ⟨_, hm, _⟩ => by simp at hm
  | q :: qs, ⟨r, hm, hr⟩ => by
    simp only [countGe20]
    rcases List.mem_cons.mp hm with rfl | hrest
    · simp [hr]
    · have ih := countGe20_pos_of_exists ⟨r, hrest, hr⟩; omega

theorem sub_G_of_one_twenty : ∀ (qs : List Nat), (∀ q ∈ qs, Strip.Safe q) →
    1 ≤ countGe20 qs → Sub (applyWord 12 (blocks qs) Strip.G) Strip.E
  | [], _, hc => by simp [countGe20] at hc
  | q :: qs, hs, hc => by
    have hrest : ∀ r ∈ qs, Strip.Safe r := fun r hr => hs r (by simp [hr])
    unfold blocks; rw [List.flatMap_cons, apply_append, Rank.apply_pulse]
    by_cases h20 : 20 ≤ q
    · exact sub_trans (word_mono 12 (Strip.sub_E_of_G_twenty h20) _) (preserves Strip.E Strip.stableE qs hrest)
    · have hc' : 1 ≤ countGe20 qs := by simp [countGe20, h20] at hc; exact hc
      exact sub_trans (word_mono 12 (Strip.stableG q (hs q (by simp))) _) (sub_G_of_one_twenty qs hrest hc')

/-- **Two-occurrence sharp reset theorem:** any safe gap list with at least two gaps `≥ 20`
maps `F` into `E` in a single pass. -/
theorem sub_E_of_two_twenty : ∀ (qs : List Nat), (∀ q ∈ qs, Strip.Safe q) →
    2 ≤ countGe20 qs → Sub (applyWord 12 (blocks qs) Strip.F) Strip.E
  | [], _, hc => by simp [countGe20] at hc
  | q :: qs, hs, hc => by
    have hrest : ∀ r ∈ qs, Strip.Safe r := fun r hr => hs r (by simp [hr])
    unfold blocks; rw [List.flatMap_cons, apply_append, Rank.apply_pulse]
    by_cases h20 : 20 ≤ q
    · have hc' : 1 ≤ countGe20 qs := by simp [countGe20, h20] at hc; omega
      exact sub_trans (word_mono 12 (Strip.sub_G_of_twenty h20) _) (sub_G_of_one_twenty qs hrest hc')
    · have hc' : 2 ≤ countGe20 qs := by simp [countGe20, h20] at hc; exact hc
      exact sub_trans (word_mono 12 (Strip.stableF q (hs q (by simp))) _) (sub_E_of_two_twenty qs hrest hc')

private theorem iterW12_mono (w : List Bool) : ∀ k {A B : Nat}, Sub A B → Sub (iterW 12 w k A) (iterW 12 w k B)
  | 0, _, _, h => h
  | k + 1, _, _, h => iterW12_mono w k (word_mono 12 h w)

private theorem excludes_of_iterate_local (qs : List Nat) (hs : ∀ q ∈ qs, Strip.Safe q) (hn : qs ≠ []) (k : Nat)
    (hres : Sub (iterW 12 (blocks qs) k Strip.F) Strip.E) : ¬ EventuallyWord (blocks qs) := by
  have hp : 0 < (blocks qs).length := by
    cases qs with
    | nil => exact (hn rfl).elim
    | cons q _ => simp [blocks, Rank.pulse]
  obtain ⟨g, hr⟩ := Rank.ranked_gaps qs hs
  apply no_word_ranked 12 Strip.E (k + 1) (fun _ => 0) (blocks qs) g hp _ hr
  exact sub_trans (iterW12_mono (blocks qs) k (first_period qs hn hs)) hres

/-- **Sharp mixed-gap exclusion theorem (upgrading `22 ≤ q` to `20 ≤ q`):**
no finite list of safe gaps containing a gap `≥ 20` can be an eventual period of the center. -/
theorem excluded_from_twenty (qs : List Nat) (hs : ∀ q ∈ qs, q = 7 ∨ 9 ≤ q)
    (hl : ∃ q ∈ qs, 20 ≤ q) : ¬ EventuallyWord (blocks qs) := by
  have hn : qs ≠ [] := by rintro rfl; obtain ⟨q, h, _⟩ := hl; simp at h
  apply excludes_of_iterate_local qs hs hn 2
  have h1 := countGe20_pos_of_exists hl
  have h2 : 2 ≤ countGe20 (qs ++ qs) := by rw [countGe20_append]; omega
  have hs2 : ∀ q ∈ qs ++ qs, Strip.Safe q := by
    intro q hq; rcases List.mem_append.mp hq with h | h <;> exact hs q h
  have hblk : iterW 12 (blocks qs) 2 Strip.F = applyWord 12 (blocks (qs ++ qs)) Strip.F := by
    simp [iterW, blocks, List.flatMap_append, apply_append]
  rw [hblk]
  exact sub_E_of_two_twenty (qs ++ qs) hs2 h2

theorem marked_family_twenty (m : Nat) :
    ¬ EventuallyWord (blocks (20 :: List.replicate m 7)) := by
  apply excluded_from_twenty
  · intro q h
    rcases List.mem_cons.mp h with rfl | hm
    · omega
    · exact Or.inl (List.eq_of_mem_replicate hm)
  · exact ⟨20, by simp, Nat.le_refl _⟩

theorem two_gaps_twenty (q : Nat) (hq : 20 ≤ q) : ¬ EventuallyWord (blocks [7, q]) := by
  apply excluded_from_twenty
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
  · exact ⟨q, by simp, hq⟩

private theorem fblocks12_eq_apply_blocks : ∀ (qs : List Nat) (A : Nat),
    Strip.fblocks12 qs A = applyWord 12 (blocks qs) A
  | [], _ => rfl
  | q :: qs, A => by
    unfold blocks
    rw [List.flatMap_cons, apply_append, Rank.apply_pulse, ← Strip.fmac12_eq_mac]
    unfold Strip.fblocks12
    cases Strip.fmac12 q A <;> exact fblocks12_eq_apply_blocks qs _

private theorem fiterPulse12_eq_iterW (q : Nat) : ∀ (k A : Nat),
    Strip.fiterPulse12 q k A = iterW 12 (Rank.pulse q) k A
  | 0, _ => rfl
  | k + 1, A => by
    unfold Strip.fiterPulse12 iterW
    rw [Rank.apply_pulse, ← Strip.fmac12_eq_mac]
    cases Strip.fmac12 q A <;> exact fiterPulse12_eq_iterW q k _

private theorem iterW_add (w : List Bool) : ∀ (m b A : Nat),
    iterW 12 w (m + b) A = iterW 12 w b (iterW 12 w m A)
  | 0, _, _ => by simp [iterW]
  | m + 1, b, A => by rw [Nat.succ_add]; exact iterW_add w m b (applyWord 12 w A)

private theorem iterW_fix (w : List Bool) {A : Nat} (hA : applyWord 12 w A = A) :
    ∀ d, iterW 12 w d A = A
  | 0 => rfl
  | d + 1 => by simp only [iterW, hA]; exact iterW_fix w hA d

/-- **Exact sharpness of `20` for `(F, E)`:** `[9, 7, 9, 7, 19]` never carries `F` into `E`. -/
theorem not_reset_iter_nineteen_witness (k : Nat) :
    ¬ Sub (iterW 12 (blocks [9, 7, 9, 7, 19]) k Strip.F) Strip.E := by
  have ho := Strip.sharp_s19_ok_true; unfold Strip.sharp_s19_ok at ho
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at ho
  obtain ⟨hF, hs19_raw⟩ := ho
  obtain ⟨hs19, hfix⟩ := Strip.isFixedNonSubE_spec (Strip.fblocks12 [9, 7, 9, 7, 19])
    (Strip.fblocks12 [9, 7, 9, 7, 19] Strip.F) hs19_raw
  rw [fblocks12_eq_apply_blocks, fblocks12_eq_apply_blocks] at hfix
  rw [fblocks12_eq_apply_blocks] at hs19
  intro hsub
  have hb := Strip.subB_of_sub hsub
  cases k with
  | zero => simp [iterW] at hb; rw [hb] at hF; exact absurd hF (by decide)
  | succ m =>
    rw [Nat.add_comm m 1, iterW_add] at hb
    simp only [iterW] at hb
    rw [iterW_fix _ hfix m] at hb
    rw [hb] at hs19; exact absurd hs19 (by decide)

/-- **Exact single-gap `(F, E)` reset dichotomy across all safe gaps:**
`(pulse q)` iterated `k` times resets `F` into `E` for some `k` if and only if `15 ≤ q`. -/
theorem single_gap_reset_iff_fifteen {q : Nat} (hq : Strip.Safe q) :
    (∃ k, Sub (iterW 12 (Rank.pulse q) k Strip.F) Strip.E) ↔ 15 ≤ q := by
  constructor
  · rintro ⟨k, hk⟩
    apply Classical.byContradiction
    intro hlt
    have hmem : q ∈ ([7, 9, 10, 11, 12, 13, 14] : List Nat) := by
      rcases hq with rfl | h9
      · simp
      · have : q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    obtain ⟨hrange, hfix⟩ := Strip.chkOrb_spec q 7 Strip.F (Strip.sharp_7_14_all hmem)
    have hb := Strip.subB_of_sub hk
    by_cases hk7 : k ≤ 7
    · have hnot := hrange k hk7
      rw [fiterPulse12_eq_iterW] at hnot
      rw [hb] at hnot; exact absurd hnot (by decide)
    · have h7not := hrange 7 (Nat.le_refl 7)
      rw [fiterPulse12_eq_iterW] at h7not
      rw [fiterPulse12_eq_iterW, Strip.fmac12_eq_mac, ← Rank.apply_pulse] at hfix
      have hk_eq : k = 7 + (k - 7) := by omega
      rw [hk_eq, iterW_add, iterW_fix (Rank.pulse q) hfix (k - 7)] at hb
      rw [hb] at h7not; exact absurd h7not (by decide)
  · intro h15
    by_cases h22 : 22 ≤ q
    · exact ⟨1, by simpa [iterW, Rank.apply_pulse] using Strip.reset q h22⟩
    · have hmem : q ∈ ([15, 16, 17, 18, 19, 20, 21] : List Nat) := by
        have : q = 15 ∨ q = 16 ∨ q = 17 ∨ q = 18 ∨ q = 19 ∨ q = 20 ∨ q = 21 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
      have c := Strip.sub_of_subB (Strip.sharp_15_21_all hmem)
      rw [fiterPulse12_eq_iterW] at c
      exact ⟨4, c⟩

theorem pulse_excluded_from_fifteen {q : Nat} (hq : 15 ≤ q) :
    ¬ EventuallyWord (Rank.pulse q) := by
  have hs : ∀ r ∈ ([q] : List Nat), Strip.Safe r := by
    intro r hr; simp at hr; subst hr; exact Or.inr (by omega)
  obtain ⟨k, hk⟩ := (single_gap_reset_iff_fifteen (Or.inr (by omega : 9 ≤ q))).mpr hq
  have hb : blocks [q] = Rank.pulse q := by simp [blocks]
  rw [← hb]
  exact excludes_of_iterate_local [q] hs (by simp) k (by rwa [hb])

end Ruliology.CellularAutomata.Rule30MixedGapClocks
