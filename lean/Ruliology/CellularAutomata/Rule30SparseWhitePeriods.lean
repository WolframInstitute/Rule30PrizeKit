module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30BlackRuns

/-!
# How long can a center period with k white phases be?

If the singleton center has period P after any transient T, then P ≤ F(k),
where k counts the white dates in [T, T+P), F(0) = 0, and
F(k+1) = F(k) + 9 + 7 ⌊F(k)/4⌋. For two, three, and four whites the
upper bounds are 32, 97, and 274. The white phases can have any spacing.

Sliding the catalogue's nine-black lemma along a run gives 4j determined
dates at the right neighbor after 7j+2 black dates. Scan backwards from a
white date where the neighbor disagrees with its period translate, supplied
by masked Jen. Before a white at distance d, a run of r blacks must satisfy
r ≤ 7 ⌊d/4⌋ + 8; otherwise the disagreement lies in the determined interval.

The catalogue imports Jen's adjacent-column theorem through
`Rule30MaskedJen.periodic_window`. Renaud Bosdure obtained 4j determined dates after
9j black dates ([R30-20261027-317c64](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261027-317c64)).
Andy Norris and Jesse's iterated cascade already attains the limiting 7/4 slope
([R30-20261023-603218](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261023-603218)).
The later catalogue module `Rule30PulseRelay` also proves the seven-tick
relay and the 4j agreement for runs ending in white, and applies both to
period exclusions ([Gareth Herbert with Claude and GPT, R30-20261122-a963b5](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261122-a963b5)).
Here the backward count across every white phase gives the uniform bound on P.

Contributed by Yevgeniy Antipov with OpenAI Codex.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SparseWhitePeriods
open Ruliology.CellularAutomata
open Rule30Jen Rule30BlackRuns Rule30BlackRuns.SelfShielded Rule30MaskedJen

/-- Every complete sliding nine-date run supplies the two values. -/
private theorem pair_at (m : Int) (v : Nat) (hv : 9 ≤ v)
    (h : ∀ u, v-9 ≤ u → u < v → cell u m = true) :
    cell v (m+1) = false ∧ cell v (m+2) = true := by
  have H := nine_black (v-9) m (fun s hs => h _ (by omega) (by omega))
  rwa [show v-9+9=v by omega] at H

/-- After each two-site advance the black run ends two dates later. -/
private theorem moving_black {m : Int} {t r : Nat} (H : ∀ u, t ≤ u → u < t+r → cell u m = true) :
    ∀ (j v : Nat), 7*j+2 ≤ r → t+9*j ≤ v → v < t+r+2*j →
      cell v (m+2*(j:Int)) = true := by
  intro j
  induction j with
  | zero => intro v _ hv he; simpa using H v (by omega) (by omega)
  | succ j ih =>
    intro v hr hv he
    let k : Int := m+2*(j:Int)
    have hright : m+2*((j+1 : Nat):Int)=k+2 := by dsimp [k]; omega
    rw [hright]
    by_cases hlast : v = t+r+2*j+1
    · subst v
      have hp := pair_at k (t+r+2*j) (by omega)
        (fun u hu hu' => ih u (by omega) (by omega) (by omega))
      change rule (cell (t+r+2*j) (k+2-1)) (cell (t+r+2*j) (k+2))
        (cell (t+r+2*j) (k+2+1)) = true
      rw [show k+2-1=k+1 by omega, hp.1, hp.2]
      rfl
    · exact (pair_at k v (by omega) (fun u hu hu' => ih u (by omega) (by omega) (by omega))).2

private theorem last_pair (m : Int) (t r j : Nat)
    (H : ∀ u, t ≤ u → u < t+r → cell u m = true) (hr : 7*(j+1)+2 ≤ r) :
    cell (t+r+2*j) (m+2*(j:Int)+1) = false ∧
      cell (t+r+2*j) (m+2*(j:Int)+2) = true := by
  apply pair_at _ _ (by omega)
  intro u hu he
  exact moving_black H j u (by omega) (by omega) (by omega)

private abbrev Agree (m : Int) (t t' W : Nat) : Prop :=
  ∀ p : Int, m+1 ≤ p → p ≤ m+(W:Int) → cell t p = cell t' p

/-- One update preserves the whole determined interval if its last bit is black. -/
private theorem black_step {m : Int} {t t' W : Nat} (h : Agree m t t' W)
    (hb : cell t m = cell t' m) (hw : cell t (m+(W:Int)) = true) :
    Agree m (t+1) (t'+1) W := by
  intro p hpl hpr
  change rule (cell t (p-1)) (cell t p) (cell t (p+1)) =
    rule (cell t' (p-1)) (cell t' p) (cell t' (p+1))
  have hl : cell t (p-1) = cell t' (p-1) := by
    by_cases e : p-1=m
    · rwa [e]
    · exact h _ (by omega) (by omega)
  have hm := h p hpl hpr
  by_cases e : p=m+(W:Int)
  · have H : cell t p=true := e ▸ hw
    rw [hl, ←hm, H]; rfl
  · rw [hl, hm, h (p+1) (by omega) (by omega)]

section TwoRuns
variable {m : Int} {t t' r : Nat}
variable (h0 : ∀ u, t ≤ u → u < t+r → cell u m = true)
variable (h1 : ∀ u, t' ≤ u → u < t'+r → cell u m = true)
variable (hd : ∀ s, cell (t+r+s) m = cell (t'+r+s) m)
include h0 h1 hd

private theorem stair : ∀ j : Nat, 7*j+2 ≤ r →
    Agree m (t+r+2*j) (t'+r+2*j) (2*j) ∧
      ∀ s, s < 2*j → cell (t+r+s) (m+1) = cell (t'+r+s) (m+1) := by
  intro j
  induction j with
  | zero =>
    intro _
    constructor
    · intro p left right
      omega
    · intro s hs; omega
  | succ j ih =>
    intro hr
    have ⟨hold,hearly⟩ := ih (by omega)
    have p0 := last_pair m t r j h0 hr
    have p1 := last_pair m t' r j h1 hr
    have wide : Agree m (t+r+2*j) (t'+r+2*j) (2*(j+1)) := by
      intro p hp hp'
      by_cases ha : p ≤ m+2*(j:Int)
      · exact hold p hp (by omega)
      · rcases (show p=m+2*(j:Int)+1 ∨ p=m+2*(j:Int)+2 by omega) with e|e
        · rw [e, p0.1, p1.1]
        · rw [e, p0.2, p1.2]
    have addr : m+((2*(j+1):Nat):Int)=m+2*(j:Int)+2 := by omega
    have mid := black_step wide (hd _) (addr ▸ p0.2)
    have nxt : cell ((t+r+2*j)+1) (m+((2*(j+1):Nat):Int)) = true := by
      rw [show m+((2*(j+1):Nat):Int)=m+2*((j+1:Nat):Int) by omega]
      exact moving_black h0 (j+1) _ (by omega) (by omega) (by omega)
    have hmid : cell (t+r+2*j+1) m = cell (t'+r+2*j+1) m := by
      simpa only [Nat.add_assoc] using hd (2*j+1)
    have final := black_step mid hmid nxt
    constructor
    · rwa [show t+r+2*(j+1)=t+r+2*j+1+1 by omega,
        show t'+r+2*(j+1)=t'+r+2*j+1+1 by omega]
    · intro s hs
      by_cases hlt : s<2*j
      · exact hearly s hlt
      · rcases (show s=2*j ∨ s=2*j+1 by omega) with e|e
        · subst s; exact wide (m+1) (by omega) (by omega)
        · subst s
          simpa only [Nat.add_assoc] using mid (m+1) (by omega) (by omega)

private theorem determined (j : Nat) (hr : 7*j+2 ≤ r) (s : Nat) (hs : s<4*j) :
    cell (t+r+s) (m+1) = cell (t'+r+s) (m+1) := by
  have ⟨box,early⟩ := stair h0 h1 hd j hr
  by_cases h : s<2*j
  · exact early s h
  · have eq := cone_agree_gen (t+r+2*j) (t'+r+2*j) m (2*j)
      (fun v => by simpa only [Nat.add_assoc] using hd (2*j+v)) box
      (s-2*j) (m+1) (by omega) (by omega)
    rwa [show t+r+2*j+(s-2*j)=t+r+s by omega,
      show t'+r+2*j+(s-2*j)=t'+r+s by omega] at eq
end TwoRuns

/-- A late white disagreement lies outside each determined interval. -/
private theorem dyadic_uncovered {T P : Nat} (hP : 0<P)
    (hc : ∀ u, T≤u → cell (u+P) 0=cell u 0) (n : Nat) (hn : T+P≤n) :
    ∃ v, n≤v ∧ cell v 0=false ∧
      ∀ a r j, T+P≤a → (∀ u, a≤u → u<a+r → cell u 0=true) →
        7*j+2≤r → a+r≤v → a+r+4*j≤v := by
  obtain ⟨v,hnv,_,hw,hm⟩ := periodic_window hP hc n hn
  refine ⟨v,hnv,hw,?_⟩
  intro a r j ha run hj hav
  by_cases hstop : v<a+r+4*j
  · have earlier : ∀ u, a-P≤u → u<a-P+r → cell u 0=true := by
      intro u hu hu'
      rw [←hc u (by omega)]; exact run _ (by omega) (by omega)
    have drivers : ∀ s, cell (a+r+s) 0=cell (a-P+r+s) 0 := by
      intro s
      rw [show a+r+s=(a-P+r+s)+P by omega, hc _ (by omega)]
    have eq := determined run earlier drivers j hj (v-(a+r)) (by omega)
    rw [show a+r+(v-(a+r))=v by omega, show a-P+r+(v-(a+r))=v-P by omega] at eq
    exact (hm eq).elim
  · omega

/-- Upper bound on the period length in terms of its number of white phases. -/
def whiteBound : Nat → Nat
  | 0 => 0
  | n+1 => whiteBound n + 9 + 7 * (whiteBound n / 4)

open Ruliology.CellularAutomata.Rule30Prize (center)

/-- The white dates among T, T+1, …, T+P-1 of the official singleton center. -/
def whiteCount (T P : Nat) : Nat :=
  ((List.range' T P).filter (fun t => !(center t))).length

private theorem count_first (T n : Nat) :
    whiteCount T (n+1) = whiteCount (T+1) n + (if center T then 0 else 1) := by
  cases h : center T <;> simp [whiteCount, List.range'_succ, h]

private theorem count_last (T n : Nat) :
    whiteCount T (n+1) = whiteCount T n + (if center (T+n) then 0 else 1) := by
  cases h : center (T+n) <;> simp [whiteCount, List.range'_1_concat, List.filter_append, h]

/-- Sliding a complete period preserves the count, since the departing and
    arriving dates have the same color. -/
private theorem count_period {T P : Nat} (periodic : ∀ t, T≤t → center (t+P)=center t)
    (d : Nat) : whiteCount (T+d) P = whiteCount T P := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have first := count_first (T+d) P
    have last := count_last (T+d) P
    rw [periodic (T+d) (by omega), ih] at last
    rw [show T+(d+1)=T+d+1 by omega]
    omega

/-- In a backward scan of n dates, l is the distance to the last white visited
    (or the starting date at distance zero). The dates scanned after it are all black. -/
private theorem scan {T P v : Nat}
    (uncovered : ∀ a r j, T+P≤a → (∀ u, a≤u → u<a+r → cell u 0=true) →
      7*j+2≤r → a+r≤v → a+r+4*j≤v) :
    ∀ n, T+P+n≤v → ∃ l, l≤n ∧ l≤whiteBound (whiteCount (v-n) n) ∧
      ∀ u, v-n≤u → u<v-l → cell u 0=true := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨0, by omega, by simp [whiteBound, whiteCount], fun _ h h' => by omega⟩
  | succ n ih =>
    intro late
    obtain ⟨l, hln, hbound, run⟩ := ih (by omega)
    have count := count_first (v-(n+1)) n
    rw [show v-(n+1)+1=v-n by omega] at count
    cases hit : center (v-(n+1)) with
    | false =>
      have bound : n-l ≤ 7*(l/4)+8 := by
        by_cases bad : n-l ≤ 7*(l/4)+8
        · exact bad
        have ends := uncovered (v-n) (n-l) (l/4+1) (by omega)
          (fun u hu hv => run u hu (by omega)) (by omega) (by omega)
        omega
      refine ⟨n+1, by omega, ?_, fun _ h h' => by omega⟩
      rw [count, hit]
      change n+1 ≤ whiteBound (whiteCount (v-n) n) + 9 + 7*(whiteBound (whiteCount (v-n) n)/4)
      omega
    | true =>
      refine ⟨l, by omega, ?_, ?_⟩
      · simpa [count, hit] using hbound
      · intro u hu hu'
        by_cases h : u=v-(n+1)
        · subst u
          exact hit
        · exact run u (by omega) hu'

/-- Any positive period of the singleton center, after any transient, is
    bounded in terms of the white count in its first complete period. -/
theorem period_le_white_span {T P : Nat} (positive : 0 < P)
    (periodic : ∀ t, T ≤ t → center (t+P) = center t) :
    P ≤ whiteBound (whiteCount T P) := by
  obtain ⟨v, late, white, uncovered⟩ := dyadic_uncovered positive periodic (T+2*P) (by omega)
  have prev : cell (v-P) 0=false := by
    have eq := periodic (v-P) (by omega)
    rw [show v-P+P=v by omega] at eq
    exact eq.symm.trans white
  obtain ⟨l, hl, hbound, run⟩ := scan uncovered P (by omega)
  have count := count_period periodic (v-P-T)
  rw [show T+(v-P-T)=v-P by omega] at count
  rw [count] at hbound
  by_cases enough : P≤l
  · omega
  · have black := run (v-P) (by omega) (by omega)
    simp [prev] at black

/-- In particular the bound for three white phases is ninety-seven. -/
theorem three_white_period_le_97 {T P : Nat} (positive : 0 < P)
    (periodic : ∀ t, T ≤ t → center (t+P) = center t) (three : whiteCount T P = 3) :
    P ≤ 97 := by
  have bound := period_le_white_span positive periodic
  rw [three] at bound
  exact bound

end Ruliology.CellularAutomata.Rule30SparseWhitePeriods
