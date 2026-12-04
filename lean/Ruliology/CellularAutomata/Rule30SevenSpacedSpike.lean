module

public import Ruliology.CellularAutomata.Rule30Certificates.SevenSpikeGCertificates
public import Ruliology.CellularAutomata.Rule30Certificates.SevenSpikeEven
import all Ruliology.CellularAutomata.Rule30MassCounterexamples

/-!
# One added black cell beyond a seven-spaced cut: a sharp wall deadline and the optimal mass intercepts

`Rule30MassCounterexamples.Suffix.row n q` is the seven-spaced reference beside a white wall: black cells 2 and 4,
the spikes `1 + 7i` for `i < n`, and a suffix `q` from the first omitted spike `c = cut n = 1 + 7n` on. One added
black cell at `c + k` is `q = 2^k`. `GWord (tr Y) H` says the wall trace of `Y` passes the G test at every tick
`t < H` (`Rule30PeriodTwoMass`).

* `SevenSpikeGCertificates.all_deadlines`: for every `n ≥ 1` and `k`, the row fails a G test before `c + 44`.
  `SevenSpacedCutoffs.sharp_first_G`: on `n = 551499 + j·2^46` with `k = 17` the first failure is exactly `c + 43`.
* `SevenSpacedCutoffs.two_black_bits_of_survival`, `SevenSpacedCutoffs.black_bit_of_survival`: for every suffix
  `q`, passing every test through `c + 43` forces two black cells among its first 44 cells, and passing every test
  through `c + 17` forces one among its first 18.
* `SevenSpacedCutoffs.all_horizon_intercept_iff`, `SevenSpacedCutoffs.even_horizon_intercept_iff`: over the whole
  family the least `b` with `H ≤ 7·wt H Y + b` at every accepted horizon containing the seed is 23, and 22 at even
  horizons. Both are attained at unbounded horizons (`arbitrarily_late_excess_23`,
  `arbitrarily_late_even_excess_22`), so `MassFloor 7 d` needs `d ≥ 23` (`necessary_slope_seven_intercept`).

Offsets `k ≥ 18` fail by `c + 17` from eighteen white suffix cells (`SevenSpikeWindows.eighteen_white`), `k = 0` at
the next ordinary cut, offsets 1 to 8 within eight driven periods (`SevenSpikeMassUpper.first_eight`), and offsets
9 to 17 by nine checkpoint tapes (`SevenSpikeGCertificates`). Galindo's moving strip carries each tape to every seed
length.
-/

/-! Sharp slope-seven intercepts for every one-spike continuation of
AIOvernight's seven-spaced seed, using Galindo's suffix recurrence. -/
@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SevenSpacedSpike

namespace SevenSpacedCutoffs
open Ruliology.CellularAutomata Rule30MassCounterexamples Rule30PeriodTwoMass
open SevenSpikeMassUpper SevenSpikeGCertificates

/-- A certified join state turns the long prefix check into 43 short
wall-cone checks. Recurrence then transfers it to unbounded horizons. -/
private theorem prefix_from_join {n q w x : Nat} (hn : 3≤n)
    (joinRow : window n q w=x) (tail : ∀ i : Fin w, localG n x i.val = true) :
    GWord (tr (Suffix.row n q)) (cut n+w) := by
  apply (Suffix.word_iff_tail _ _ _ (by omega)).2
  intro i hi
  rw [localG_sound n q w i hn hi, joinRow]
  exact tail ⟨i,hi⟩

private def readWindow (x : Nat) := enc (ether (join 551499)) 16 ||| ((x >>> 2) <<< 16)
private theorem small_window : readWindow 20465608033624 = 335308522022905430 := by decide +kernel
private theorem join_value : window 551499 (2^17) 43 = 335308522022905430 :=
  (congrArg readWindow witness_join).trans small_window

private theorem base_tail : ∀ j : Fin 43, localG 551499 335308522022905430 j.val = true := by
  decide +kernel

private theorem base_word : GWord (tr (Suffix.row 551499 (2^17))) (cut 551499+43) :=
  @prefix_from_join 551499 (2^17) 43 335308522022905430 (by decide) join_value base_tail

/-- Arbitrarily large accepted horizons attain excess 23 above seven
times the number of black seed cells. -/
theorem arbitrarily_late_excess_23 (M : Nat) :
    ∃ H Y, M≤H ∧ Y<2^H ∧ GWord (tr Y) H ∧ H=7*wt H Y+23 := by
  let n := 551499+M*Suffix.jump 43
  have hn : 0<n := by dsimp [n]; omega
  have jump : Suffix.jump 43=70368744177664 := by decide
  have word := (Suffix.suffix_word_multiples 551499 (2^17) 43 M (by decide)).2 base_word
  have count : cnt (2^17:Nat).testBit 43=1 := by decide +kernel
  refine ⟨cut n+43, Suffix.row n (2^17), ?_, (Suffix.suffix_fits n _ _ hn).2 (by decide), word, ?_⟩
  · dsimp [cut,n]; rw [jump]; omega
  · rw [Suffix.suffix_weight _ _ _ hn, count]; unfold cut; omega

/-- Arbitrarily large even accepted horizons attain excess 22. -/
theorem arbitrarily_late_even_excess_22 (M : Nat) :
    ∃ m Y, M≤2*m ∧ Y<2^(2*m) ∧ GWord (tr Y) (2*m) ∧ 2*m=7*wt (2*m) Y+22 := by
  let n := 551499+M*Suffix.jump 42
  have hn : 0<n := by dsimp [n]; omega
  have jump : Suffix.jump 42=35184372088832 := by decide
  have base : GWord (tr (Suffix.row 551499 (2^17))) (cut 551499+42) :=
    fun t ht => base_word t (by omega)
  have word := (Suffix.suffix_word_multiples 551499 (2^17) 42 M (by decide)).2 base
  have count : cnt (2^17:Nat).testBit 42=1 := by decide +kernel
  have even : 2*((cut n+42)/2)=cut n+42 := by dsimp [cut,n]; rw [jump]; omega
  refine ⟨(cut n+42)/2, Suffix.row n (2^17), ?_⟩
  rw [even]
  refine ⟨?_, (Suffix.suffix_fits n _ _ hn).2 (by decide), word, ?_⟩
  · dsimp [cut,n]; rw [jump]; omega
  · rw [Suffix.suffix_weight _ _ _ hn, count]; unfold cut; omega

theorem necessary_slope_seven_intercept (d : Nat) (h : MassFloor 7 d) : 23≤d := by
  obtain ⟨H,Y,_,fits,word,excess⟩ := arbitrarily_late_excess_23 0
  have bound := h H Y fits word
  omega

/-- Every listed width in the progression fails its first full G test
exactly at the claimed deadline, with the horizon containing its whole seed. -/
theorem sharp_first_G (j : Nat) :
    let n := 551499+j*Suffix.jump 43
    FirstFailure (gstep (tr (Suffix.row n (2^17)))) (cut n+43) := by
  dsimp only
  let n := 551499+j*Suffix.jump 43
  have word := (Suffix.suffix_word_multiples 551499 (2^17) 43 j (by decide)).2 base_word
  change GWord (tr (Suffix.row n (2^17))) (cut n+43) at word
  obtain ⟨d,small,fail⟩ := all_deadlines n 17 (by dsimp [n]; omega)
  have le := horizon_le word fail
  have eq : d=43 := by omega
  rw [eq] at fail
  exact ⟨fail,word⟩

/-- Characterize every valid additive constant at slope seven for this
whole two-parameter family, including the smallest spike count. -/
theorem all_horizon_intercept_iff (b : Nat) :
    (∀ n k H : Nat, 0<n → Suffix.row n (2^k)<2^H → GWord (tr (Suffix.row n (2^k))) H →
      H ≤ 7*wt H (Suffix.row n (2^k))+b) ↔ 23≤b := by
  constructor
  · intro universal
    let H := cut 551499+43
    have fits : Suffix.row 551499 (2^17)<2^H :=
      (Suffix.suffix_fits 551499 (2^17) 43 (by decide)).2 (by decide)
    have limit := universal 551499 17 H (by decide) fits base_word
    rw [weight_of_fits 551499 17 H (by decide) fits] at limit
    dsimp [H,cut] at limit
    omega
  · intro hb n k H hn fits word
    have := all_offsets n k H hn fits word
    omega

/-- The even-horizon family has least additive constant 22. -/
theorem even_horizon_intercept_iff (b : Nat) :
    (∀ n k H : Nat, 0<n → H%2=0 → Suffix.row n (2^k)<2^H → GWord (tr (Suffix.row n (2^k))) H →
      H ≤ 7*wt H (Suffix.row n (2^k))+b) ↔ 22≤b := by
  constructor
  · intro universal
    let H := cut 551499+42
    have fits : Suffix.row 551499 (2^17)<2^H :=
      (Suffix.suffix_fits 551499 (2^17) 42 (by decide)).2 (by decide)
    have word : GWord (tr (Suffix.row 551499 (2^17))) H :=
      fun t ht => base_word t (by change t<cut 551499+42 at ht; omega)
    have limit := universal 551499 17 H (by decide) (by decide) fits word
    rw [weight_of_fits 551499 17 H (by decide) fits] at limit
    dsimp [H,cut] at limit
    omega
  · intro hb n k H hn even fits word
    have := SevenSpikeEven.even_upper_of_upper n k H hn even fits word (all_offsets n k H hn fits word)
    omega

/-- Any extension that passes all checks through the sharp deadline must
have two distinct black bits among the first 44 suffix cells, regardless
of the seed beyond those cells. -/
theorem two_black_bits_of_survival (n q : Nat) (hn : 0<n)
    (word : GWord (tr (Suffix.row n q)) (cut n+44)) :
    ∃ i j : Fin 44, i≠j ∧ q.testBit i.val=true ∧ q.testBit j.val=true := by
  classical
  apply Classical.byContradiction
  intro missing
  have sparse : ∃ k : Nat, q%2^44=(2^k)%2^44 := by
    by_cases black : ∃ i : Fin 44, q.testBit i.val=true
    · obtain ⟨i,hi⟩ := black
      refine ⟨i.val,Nat.eq_of_testBit_eq ?_⟩
      intro t
      rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_two_pow]
      by_cases ht : t<44
      · by_cases same : i.val=t
        · subst t
          simp [i.isLt,hi]
        · have white : q.testBit t=false := by
            cases h : q.testBit t
            · rfl
            · exact False.elim (missing ⟨i,⟨t,ht⟩,fun h => same (congrArg Fin.val h),hi,h⟩)
          simp [ht, white, same]
      · simp [ht]
    · refine ⟨44,Nat.eq_of_testBit_eq ?_⟩
      intro t
      rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_two_pow]
      by_cases ht : t<44
      · have white : q.testBit t=false := by
          cases h : q.testBit t
          · rfl
          · exact False.elim (black ⟨⟨t,ht⟩,h⟩)
        simp [ht,white,
          Ne.symm (Nat.ne_of_lt ht)]
      · simp [ht]
  obtain ⟨k,same⟩ := sparse
  obtain ⟨d,hd,bad⟩ := all_deadlines n k hn
  have eq := SevenSpikeWindows.cylinder false n q (2^k) 44 d hn hd same
  change gstep (tr (Suffix.row n q)) (cut n+d) = gstep (tr (Suffix.row n (2^k))) (cut n+d) at eq
  have good := word (cut n+d) (by omega)
  rw [eq,bad] at good
  contradiction

end SevenSpacedCutoffs

namespace SevenSpacedCutoffs

open Ruliology.CellularAutomata Rule30MassCounterexamples Rule30PeriodTwoMass

/-- Any extension that passes all checks through tick 17 after the first omitted spike has a black
bit among the first 18 suffix cells, regardless of the seed beyond those cells. With
`two_black_bits_of_survival`, this is a mass floor at two scales on every tail. -/
theorem black_bit_of_survival (n q : Nat) (hn : 0<n)
    (word : GWord (tr (Suffix.row n q)) (cut n+18)) :
    ∃ i : Fin 18, q.testBit i.val=true := by
  apply Classical.byContradiction
  intro missing
  have white : q%2^18=0 := by
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases ht : t<18
    · cases h : q.testBit t
      · simp
      · exact False.elim (missing ⟨⟨t,ht⟩,h⟩)
    · simp [ht]
  obtain ⟨i,hi,bad⟩ := SevenSpikeWindows.eighteen_white n q hn white
  have good := word (cut n+i) (by omega)
  rw [bad] at good
  contradiction

end SevenSpacedCutoffs

end Ruliology.CellularAutomata.Rule30SevenSpacedSpike
