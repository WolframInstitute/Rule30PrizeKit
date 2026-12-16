module

public import Ruliology.CellularAutomata.Rule30TerminalCensus
public import Ruliology.CellularAutomata.Rule30DrivenLeftComplexity

/-!
# Late terminal forks with a shared centre future

For every future length `r` and every lower width `h` there is one terminal
width `s` with `h ≤ s < 2^(h+r+1)` such that, after every age, the singleton
has a terminal fork of width `s` (`Rule30TerminalCensus.Fork`) between two
ages whose next `r` centre readings agree. No hypothesis on the centre
column is used. Consequently every `r` admits arbitrarily late forks with a
shared `r`-bit centre future at unboundedly many widths.

Method: with `M = 2^(h+r)`, Jen's theorem makes column `-M` or `1-M`
aperiodic. Morse–Hedlund gives `M+1` ages after any bound with distinct
`M`-bit readings of that column. These readings lie in the light cone of
the sites `-2M+1..0`, so the left windows of width `2M` differ. The key
(width-`h` window, next `r` centre readings) takes at most `M` values, so
two of the ages share it; their first difference is a fork of width in
`[h, 2M)`. A finite range of widths then recurs at arbitrarily late ages.
The finite left support enters through Jen's theorem.

Contributed by Katip Kurtuluş with Claude (Anthropic), ChatGPT (OpenAI) and Gemini (Google).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LateForks

open Rule30Jen Rule30TerminalCensus Rule30DrivenLeftComplexity

/-- Agreement of two rows on an interval persists on the shrinking light cone. -/
theorem cone {t u : Nat} {lo hi : Int}
    (h : ∀ p, lo ≤ p → p ≤ hi → cell t p = cell u p) :
    ∀ k : Nat, ∀ p : Int, lo + k ≤ p → p ≤ hi - k → cell (t+k) p = cell (u+k) p := by
  intro k
  induction k with
  | zero => intro p h1 h2; simpa using h p (by omega) (by omega)
  | succ k ih =>
    intro p h1 h2
    show cell ((t+k)+1) p = cell ((u+k)+1) p
    simp only [cell]
    rw [ih (p-1) (by omega) (by omega), ih p (by omega) (by omega), ih (p+1) (by omega) (by omega)]

/-- A witnessed property has a least witness. -/
theorem exists_least {P : Nat → Prop} (n : Nat) (hn : P n) :
    ∃ d, P d ∧ ∀ k, k < d → ¬ P k := by
  revert hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rcases Classical.em (∃ k, k < n ∧ P k) with h | h
    · obtain ⟨k, hk, hp⟩ := h
      exact ih k hk hp
    · exact ⟨n, hn, fun k hk hp => h ⟨k, hk, hp⟩⟩

/-- The key of an age: its width-`h` window and its next `r` centre readings. -/
def key (h r t : Nat) : List Bool :=
  seg (fun j => bit t j) 0 h ++ seg (fun j => bit (t+1+j) 0) 0 r

theorem key_length (h r t : Nat) : (key h r t).length = h + r := by
  simp [key, seg_length]

/-- After any age bound there is a fork of some width in `[h, 2^(h+r+1))` whose
two ages share their next `r` centre readings. -/
theorem fork_window (r h A : Nat) :
    ∃ s t u, h ≤ s ∧ s < 2*2^(h+r) ∧ A ≤ t ∧ A ≤ u ∧ Fork s t u ∧
      ∀ j, 0 < j → j ≤ r → bit (t+j) 0 = bit (u+j) 0 := by
  generalize hM : 2^(h+r) = M
  have hMpos : 0 < M := hM ▸ Nat.two_pow_pos _
  -- an aperiodic column among `-M` and `1-M`
  obtain ⟨i, hi1, hi2, hnp⟩ : ∃ i : Int, -(M:Int) ≤ i ∧ i ≤ -(M:Int)+1 ∧
      ¬ EventuallyPeriodic (fun t => cell t i) := by
    refine Classical.byContradiction fun hc => ?_
    have h0 : EventuallyPeriodic (fun t => cell t (-(M:Int))) :=
      Classical.byContradiction fun hn => hc ⟨_, Int.le_refl _, by omega, hn⟩
    have h1 : EventuallyPeriodic (fun t => cell t (-(M:Int)+1)) :=
      Classical.byContradiction fun hn => hc ⟨_, by omega, Int.le_refl _, hn⟩
    exact not_adjacent _ h0 h1
  obtain ⟨ts, hts, hnd, hlen⟩ := morse_hedlund_lower_bound hnp A M
  obtain ⟨m, n, hmn, hnM, hkey⟩ :=
    pigeonhole (h+r) (fun m => key h r (ts.getD m 0)) (fun m => key_length h r _)
  rw [hM] at hnM
  have hm : m < ts.length := by omega
  have hn : n < ts.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm,
    List.getElem?_eq_getElem hn, Option.getD_some, Option.getD_some] at hkey
  -- the two ages
  have hAt : A ≤ ts[m] := hts _ (List.getElem_mem hm)
  have hAu : A ≤ ts[n] := hts _ (List.getElem_mem hn)
  have hseg : seg (fun t => cell t i) ts[m] M ≠ seg (fun t => cell t i) ts[n] M := by
    intro e
    have hm' : m < (ts.map (fun t => seg (fun t => cell t i) t M)).length := by simpa using hm
    have hn' : n < (ts.map (fun t => seg (fun t => cell t i) t M)).length := by simpa using hn
    have := List.Nodup.eq_of_getElem_eq hnd hm' hn' (by simpa using e)
    omega
  -- some cell of the window of width `2M` differs
  obtain ⟨j, hj, hbit⟩ : ∃ j, j < 2*M ∧ bit ts[m] j ≠ bit ts[n] j := by
    refine Classical.byContradiction fun hc => hseg ?_
    have hrow : ∀ p : Int, -(2*(M:Int))+1 ≤ p → p ≤ 0 → cell ts[m] p = cell ts[n] p := by
      intro p h1 h2
      refine Classical.byContradiction fun hp => hc ⟨p.natAbs, by omega, ?_⟩
      have : -((p.natAbs : Nat) : Int) = p := by omega
      simpa [bit, this] using hp
    rw [seg_eq_iff]
    intro k hk
    simpa [Nat.zero_add] using cone hrow k i (by omega) (by omega)
  obtain ⟨d, hd, hmin⟩ := exists_least (P := fun d => bit ts[m] d ≠ bit ts[n] d) j hbit
  -- the first difference
  have hparts := List.append_inj hkey (by simp [seg_length])
  have hlow := (seg_eq_iff _ _ 0 0 h).1 hparts.1
  have hhigh := (seg_eq_iff _ _ 0 0 r).1 hparts.2
  refine ⟨d, ts[m], ts[n], ?_, ?_, hAt, hAu, ⟨?_, hd⟩, ?_⟩
  · refine Nat.le_of_not_lt fun hlt => hd ?_
    simpa using hlow _ hlt
  · have : d ≤ j := Nat.le_of_not_lt fun hlt => hmin j hlt hbit
    omega
  · intro k hk
    exact Classical.byContradiction fun hne => hmin k hk hne
  · intro k hk1 hk2
    have := hhigh (k-1) (by omega)
    simpa [show ts[m] + 1 + (k-1) = ts[m] + k by omega,
      show ts[n] + 1 + (k-1) = ts[n] + k by omega] using this

/-- Running maximum of a bound over the first `n` widths. -/
def cap (B : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => max (cap B n) (B n)

theorem le_cap (B : Nat → Nat) : ∀ {s n : Nat}, s < n → B s ≤ cap B n := by
  intro s n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    by_cases e : s = n
    · subst e; exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

/-- **Late forks.** For every future length `r` and lower width `h` one width
`s` in `[h, 2^(h+r+1))` carries, after every age, a terminal fork between two
ages with the same next `r` centre readings. No assumption on the centre. -/
theorem late_forks (r h : Nat) :
    ∃ s, h ≤ s ∧ s < 2*2^(h+r) ∧ ∀ A, ∃ t u, A ≤ t ∧ A ≤ u ∧ Fork s t u ∧
      ∀ j, 0 < j → j ≤ r → bit (t+j) 0 = bit (u+j) 0 := by
  refine Classical.byContradiction fun hc => ?_
  have hB : ∀ s, ∃ A, h ≤ s → s < 2*2^(h+r) → ∀ t u, A ≤ t → A ≤ u → Fork s t u →
      ¬ ∀ j, 0 < j → j ≤ r → bit (t+j) 0 = bit (u+j) 0 := by
    intro s
    refine Classical.byContradiction fun hn => ?_
    refine hn ⟨0, fun h1 h2 => ?_⟩
    exfalso
    refine hc ⟨s, h1, h2, fun A => Classical.byContradiction fun hA => hn ⟨A, fun _ _ => ?_⟩⟩
    intro t u ht hu hf hfut
    exact hA ⟨t, u, ht, hu, hf, hfut⟩
  obtain ⟨B, hB⟩ := Classical.axiomOfChoice hB
  obtain ⟨s, t, u, hs1, hs2, ht, hu, hf, hfut⟩ := fork_window r h (cap B (2*2^(h+r)))
  exact hB s hs1 hs2 t u (Nat.le_trans (le_cap B hs2) ht) (Nat.le_trans (le_cap B hs2) hu) hf hfut

/-- Every future length admits arbitrarily late forks with that shared centre
future at unboundedly many widths. -/
theorem unbounded_widths (r L : Nat) :
    ∃ s, L ≤ s ∧ ∀ A, ∃ t u, A ≤ t ∧ A ≤ u ∧ Fork s t u ∧
      ∀ j, 0 < j → j ≤ r → bit (t+j) 0 = bit (u+j) 0 := by
  obtain ⟨s, hs, -, h⟩ := late_forks r L
  exact ⟨s, hs, h⟩

end Ruliology.CellularAutomata.Rule30LateForks
