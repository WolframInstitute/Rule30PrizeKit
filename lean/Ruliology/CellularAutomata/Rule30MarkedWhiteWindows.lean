module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30FiniteConfigs
public import Ruliology.CellularAutomata.Rule30CenterRuns
public import Ruliology.CellularAutomata.Rule30BlackRunErosion
public import Ruliology.CellularAutomata.Rule30RightPeriods
public import Ruliology.CellularAutomata.Rule30AgedLeftDiagonals
public import Ruliology.CellularAutomata.Rule30WhiteSpacing

/-!
# Marked black interruptions in white Rule 30 windows

A black date b is marked when column i+1 is black at date b+1.
On one marked black interruption, the complete window obeys the same logarithmic
length bound as an uninterrupted white window. The marker also determines a fan,
is equivalent to a white interval in the initial row of the window and forces the
next black date to be unmarked.

Contributed by Yevgeniy Antipov with OpenAI Codex.
This module specializes the authors' earlier uninterrupted white-run margin proof. Its input namespace
includes the every-column evolution lemmas of Jacob Dyer, Claude, Qwen3.6-35B-A3B
and Inkling-2-Mini (26 Nov 2026, Wolfram R30-20261126-19e94d), renamed to avoid
collisions at the verifier pin. The original proof imports the kit's center-run
results, including the function preRow and its evolution identities.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30MarkedWhiteWindows
namespace MarkedWindowInput
open Ruliology.CellularAutomata Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30FiniteConfigs Ruliology.CellularAutomata.Rule30Realization
open Ruliology.CellularAutomata.Rule30CenterRuns

theorem wr_evol_succ_eq (x : Int → Bool) (t : Nat) (p : Int) :
    evol x (t + 1) p = rule (evol x t (p - 1)) (evol x t p) (evol x t (p + 1)) := rfl

theorem wr_evol_pos {x : Int → Bool} {t : Nat} {p q : Int} (h : p = q) :
    evol x t p = evol x t q :=
  h ▸ rfl

/-! ### L2: the front right of column `i` -/

/-- During a white run of column `i`, the first black cell right of `i` moves one column left per
step (port of `Rule30BlackRuns.front_moves`). -/
theorem front_moves_evol (x : Int → Bool) (i : Int) (a ℓ n : Nat)
    (hc : ∀ j, j < n → evol x (a + j) i = false)
    (hw : ∀ p : Nat, 1 ≤ p → p ≤ ℓ → evol x a (i + p) = false)
    (hb : evol x a (i + ((ℓ + 1 : Nat) : Int)) = true) :
    ∀ j, j ≤ n → j ≤ ℓ →
      (∀ p : Nat, 1 ≤ p → p ≤ ℓ - j → evol x (a + j) (i + p) = false) ∧
        evol x (a + j) (i + ((ℓ - j + 1 : Nat) : Int)) = true
  | 0, _, _ => ⟨fun p h1 h2 => by simpa using hw p h1 (by omega), by simpa using hb⟩
  | j + 1, hjn, hjl => by
    obtain ⟨ihw, ihb⟩ := front_moves_evol x i a ℓ n hc hw hb j (by omega) (by omega)
    have wh : ∀ q : Int, 0 ≤ q → q ≤ ((ℓ - j : Nat) : Int) → evol x (a + j) (i + q) = false := by
      intro q hq0 hq1
      by_cases hq : q = 0
      · subst hq
        rw [wr_evol_pos (show i + 0 = i by omega)]
        exact hc j (by omega)
      · have := ihw q.toNat (by omega) (by omega)
        rwa [show ((q.toNat : Nat) : Int) = q by omega] at this
    have hs : a + (j + 1) = (a + j) + 1 := rfl
    refine ⟨fun p h1 h2 => ?_, ?_⟩
    · rw [hs, wr_evol_succ_eq,
        wr_evol_pos (show i + (p : Int) - 1 = i + ((p : Int) - 1) by omega),
        wr_evol_pos (show i + (p : Int) + 1 = i + ((p : Int) + 1) by omega),
        wh _ (by omega) (by omega), wh _ (by omega) (by omega), wh _ (by omega) (by omega)]
      rfl
    · rw [hs, wr_evol_succ_eq,
        wr_evol_pos (show i + ((ℓ - (j + 1) + 1 : Nat) : Int) - 1 = i + ((ℓ - (j + 1) : Nat) : Int)
          by omega),
        wr_evol_pos (show i + ((ℓ - (j + 1) + 1 : Nat) : Int) = i + ((ℓ - (j + 1) + 1 : Nat) : Int)
          by omega),
        wr_evol_pos (show i + ((ℓ - (j + 1) + 1 : Nat) : Int) + 1 = i + ((ℓ - j + 1 : Nat) : Int)
          by omega),
        wh _ (by omega) (by omega), wh _ (by omega) (by omega), ihb]
      rfl

/-- Once column `i + 1` is black during a white run of column `i`, it stays black (port of
`Rule30BlackRuns.black_stays`). -/
theorem black_stays_evol (x : Int → Bool) (i : Int) (a n : Nat)
    (hc : ∀ j, j < n → evol x (a + j) i = false) (h1 : evol x a (i + 1) = true) :
    ∀ j, j ≤ n → evol x (a + j) (i + 1) = true
  | 0, _ => by simpa using h1
  | j + 1, hj => by
    have ih := black_stays_evol x i a n hc h1 j (by omega)
    rw [show a + (j + 1) = (a + j) + 1 from rfl, wr_evol_succ_eq,
      wr_evol_pos (show i + 1 - 1 = i by omega), hc j (by omega), ih]
    rfl
theorem right_white_evol (x : Int → Bool) (i : Int) (a L : Nat)
    (h0 : ∀ j, j < L → evol x (a + j) i = false)
    (hr : ∀ q, i < q → evol x a q = false) :
    ∀ j, j ≤ L → ∀ q, i < q → evol x (a + j) q = false
  | 0, _, q, hq => by simpa using hr q hq
  | j + 1, hj, q, hq => by
    have ih := right_white_evol x i a L h0 hr j (by omega)
    have hle : ∀ p, i ≤ p → evol x (a + j) p = false := fun p hp => by
      by_cases hpi : p = i
      · subst hpi; exact h0 j (by omega)
      · exact ih p (by omega)
    rw [show a + (j + 1) = (a + j) + 1 from rfl, wr_evol_succ_eq,
      hle _ (by omega), hle _ (by omega), hle _ (by omega)]
    rfl
theorem first_black_evol_aux (x : Int → Bool) (i : Int) (a : Nat) : ∀ n : Nat,
    (∀ p : Nat, 1 ≤ p → p ≤ n → evol x a (i + p) = false) ∨
    ∃ ℓ, ℓ < n ∧ (∀ p : Nat, 1 ≤ p → p ≤ ℓ → evol x a (i + p) = false) ∧
      evol x a (i + ((ℓ + 1 : Nat) : Int)) = true
  | 0 => Or.inl (fun p h1 h2 => by omega)
  | n + 1 => by
    rcases first_black_evol_aux x i a n with hw | ⟨ℓ, hℓ, hw, hb⟩
    · by_cases hc : evol x a (i + ((n + 1 : Nat) : Int)) = true
      · exact Or.inr ⟨n, by omega, hw, hc⟩
      · refine Or.inl (fun p h1 h2 => ?_)
        by_cases hp : p ≤ n
        · exact hw p h1 hp
        · have : p = n + 1 := by omega
          subst this
          simpa using hc
    · exact Or.inr ⟨ℓ, by omega, hw, hb⟩

theorem first_black_evol (x : Int → Bool) (i : Int) (a : Nat) (hr : ∃ q, i < q ∧ evol x a q = true) :
    ∃ ℓ, (∀ p : Nat, 1 ≤ p → p ≤ ℓ → evol x a (i + p) = false) ∧
      evol x a (i + ((ℓ + 1 : Nat) : Int)) = true := by
  obtain ⟨q, hq, hqb⟩ := hr
  rcases first_black_evol_aux x i a (q - i).toNat with hw | ⟨ℓ, _, hw, hb⟩
  · have := hw (q - i).toNat (by omega) (Nat.le_refl _)
    rw [wr_evol_pos (show i + (((q - i).toNat : Nat) : Int) = q by omega), hqb] at this
    exact absurd this (by decide)
  · exact ⟨ℓ, hw, hb⟩

end MarkedWindowInput

namespace MarkedWindowClock
open Ruliology.CellularAutomata
open Rule30RightPeriods Rule30Diagonals Rule30Realization Rule30AgedLeftDiagonals
def Strip (b : Nat → Nat → Bool) : Prop :=
  ∀ i t, b (i+2) (t+1) = xor (b i t) (b (i+1) t || b (i+2) t)

theorem next_period {b : Nat → Nat → Bool} (h : Strip b) {H L i : Nat}
    (hp : PeriodFrom (b i) H L) (hq : PeriodFrom (b (i+1)) H L) :
    PeriodFrom (b (i+2)) (H+L) (2*L) := by
  exact transducer_periodic (x:=b (i+2))
    (F:=fun t z => xor (b i t) (b (i+1) t || z))
    (fun t _ => h i t) (fun t ht => by funext z; rw [hp t ht,hq t ht])

theorem no_black_strip {b : Nat → Nat → Bool} (h : Strip b) {H L A : Nat}
    (hL : 0 < L) (hA : H+(2*L)*L ≤ A)
    (h0 : PeriodFrom (b 0) H L) (h1 : PeriodFrom (b 1) H L) :
    ¬ (∀ i, i ≤ 2*L → b i A = true) := by
  intro hb
  have pairs : ∀ i, i < 2*L → PeriodFrom (b i) (H+i*L) L ∧
      PeriodFrom (b (i+1)) (H+i*L) L := by
    intro i
    induction i with
    | zero => intro _; simpa using And.intro h0 h1
    | succ i ih =>
      intro hi
      obtain ⟨p,q⟩ := ih (by omega)
      have hm := Nat.mul_le_mul_right L (show i ≤ 2*L by omega)
      have hn := reset_first_period (x:=b (i+2)) (l:=b i) (g:=b (i+1))
        (fun t => h i t) p q hL (show H+i*L ≤ A by omega) (hb (i+1) (by omega))
      rw [Nat.succ_mul,←Nat.add_assoc]
      exact ⟨period_mono q (by omega),hn⟩
  have e : ∀ n i, 2*(n+1) ≤ i → i ≤ 2*L → b i (A+(n+1)) = false := by
    intro n
    induction n with
    | zero =>
      intro i hi hiL
      obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
      rw [show A+(0+1)=A+1 by omega,h j A,hb _ (by omega),hb _ (by omega),hb _ hiL]
      rfl
    | succ n ih =>
      intro i hi hiL
      obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
      rw [show A+(n+1+1)=A+(n+1)+1 by omega,h,ih _ (by omega) (by omega),
          ih _ (by omega) (by omega),ih _ (by omega) hiL]
      rfl
  have hp := (pairs (2*L-1) (by omega)).2
  have hm := Nat.mul_le_mul_right L (show 2*L-1 ≤ 2*L by omega)
  have hx := hp A (by omega)
  rw [show 2*L-1+1=2*L by omega,hb _ (by omega)] at hx
  have he := e (L-1) (2*L) (by omega) (by omega)
  rw [show L-1+1=L by omega,hx] at he
  contradiction

/-- The singleton's proven spacing of eventual white diagonals pays for both
input clocks at a depth six times the period exponent. -/
theorem left_driver {i c : Nat} (hi : i ≤ 6*c) :
    PeriodFrom (D i) (1+6*c*2^c) (2^c) := by
  have hcount (j : Nat) (hj : j ≤ 6*c) : Rule30LeftReset.whiteCount j ≤ c := by
    have := Rule30WhiteSpacing.whiteCount_bound j
    omega
  obtain ⟨T,hT⟩ := Rule30LeftReset.D_evper_pow_whiteCount i
  have hp : PeriodFrom (D i) (Rule30FrontLaw.frontBound i)
      (2^Rule30LeftReset.whiteCount i) := Rule30FrontLaw.D_period_from_frontBound hT
  have hh := Rule30SettledBarrierEffective.frontBound_le_of_whiteCount_le
    (k:=i) (c:=c) (fun j hj => hcount j (by omega))
  have hm := Nat.mul_le_mul_right (2^c) hi
  have he : 2^c=2^(c-Rule30LeftReset.whiteCount i)*2^Rule30LeftReset.whiteCount i := by
    rw [← Nat.pow_add]
    have := hcount i hi
    congr 1
    omega
  intro t ht
  rw [he]
  exact period_mul hp _ t (by omega)
theorem three_mul_lt_pow {c : Nat} (h : 4 ≤ c) : 3*c+1 ≤ 2^c := by
  obtain ⟨n,rfl⟩ : ∃ n, c=4+n := ⟨c-4,by omega⟩
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 4+(n+1)=(4+n)+1 by omega,Nat.pow_succ]
    omega

end MarkedWindowClock

namespace MarkedWindowHorizontal

open Ruliology.CellularAutomata Rule30AgedLeftDiagonals

def Row (b : Nat → Nat → Bool) (t lo hi : Nat) (v : Bool) : Prop :=
  ∀ i, lo ≤ i → i ≤ hi → b i t = v

/-- Collapse of a white interval in left-edge coordinates. -/
theorem pred_white {b : Nat → Nat → Bool} (hrec : Recurrence b)
    {a l r : Nat} (hl : l ≤ r) (hw : Row b (a+1) (l+2) (r+2) false) :
    Row b a l r true ∨ Row b a l (r+2) false := by
  have rel (i : Nat) (hi : l ≤ i) (hi' : i ≤ r) :
      b i a = (b (i+1) a || b (i+2) a) := by
    have he := hrec.2.2 i a
    rw [hw (i+2) (by omega) (by omega)] at he
    cases h : b i a <;> cases h' : (b (i+1) a || b (i+2) a) <;>
      rw [h,h'] at he <;> first | rfl | contradiction
  have flat (i : Nat) (hi : l ≤ i) (hir : i < r) : b i a = b (i+1) a := by
    rw [rel i hi (by omega)]
    have hr := rel (i+1) (by omega) (by omega)
    rw [hr]
    cases b (i+2) a <;> cases b (i+3) a <;> rfl
  have eqr (k i : Nat) (hlo : l ≤ i) (hk : i+k=r) : b i a = b r a := by
    induction k generalizing i with
    | zero => simp_all
    | succ k ih => exact (flat i hlo (by omega)).trans (ih (i+1) (by omega) (by omega))
  cases hr : b r a with
  | true => exact Or.inl fun i hi hi' => (eqr (r-i) i hi (by omega)).trans hr
  | false =>
    right
    have hh := rel r hl (by omega)
    have h1 : b (r+1) a = false := by cases h : b (r+1) a <;> simp_all
    have h2 : b (r+2) a = false := by simpa [hr,h1] using hh.symm
    intro i hi hi'
    by_cases hir : i ≤ r
    · exact (eqr (r-i) i hi (by omega)).trans hr
    rcases (show i=r+1 ∨ i=r+2 by omega) with rfl | rfl
    · exact h1
    · exact h2

/-- White enlargements either expose a black predecessor or reach the initial row. -/
theorem descent {b : Nat → Nat → Bool} (recurrence : Recurrence b)
    (origin : b 0 0 = true) (a h n : Nat) (hn : h ≤ n)
    (wh : Row b a h n false) :
    (∃ j, j+1 ≤ a ∧ 2*j+2 ≤ h ∧ Row b (a-j-1) (h-2*j-2) (n-2) true) ∨
    (2*a < h ∧ Row b 0 (h-2*a) n false) := by
  have edge (t : Nat) : b 0 t = true := by
    induction t with
    | zero => exact origin
    | succ t ih => exact (recurrence.1 t).trans ih
  induction a generalizing h n with
  | zero =>
    have hp : 0 < h := by
      apply Nat.lt_of_not_ge
      intro he
      have hh := wh 0 (by omega) (by omega)
      rw [origin] at hh
      contradiction
    exact Or.inr ⟨by omega,by simpa using wh⟩
  | succ a ih =>
    have htwo : 2 ≤ h := by
      apply Nat.le_of_not_gt
      intro hc
      rcases (show h=0 ∨ h=1 by omega) with rfl | rfl
      · have hh := wh 0 (by omega) (by omega)
        rw [edge] at hh
        contradiction
      · have hh := wh 1 (by omega) (by omega)
        rw [recurrence.2.1 a,edge] at hh
        contradiction
    have ww : Row b (a+1) ((h-2)+2) ((n-2)+2) false := by
      simpa only [show h-2+2=h by omega,show n-2+2=n by omega] using wh
    obtain hb | hw := pred_white recurrence (show h-2 ≤ n-2 by omega) ww
    · exact Or.inl ⟨0,by omega,by omega,by simpa using hb⟩
    · have ww' : Row b a (h-2) n false := by
        simpa only [show n-2+2=n by omega] using hw
      obtain ⟨j,h1,h2,hh⟩ | ⟨hc,hr⟩ := ih (h-2) n (by omega) ww'
      · exact Or.inl ⟨j+1,by omega,by omega,by
          simpa only [show a+1-(j+1)-1=a-j-1 by omega,
            show h-2*(j+1)-2=(h-2)-2*j-2 by omega] using hh⟩
      · exact Or.inr ⟨by omega,by
          simpa only [show h-2*(a+1)=h-2-2*a by omega] using hr⟩

/-- Late white strips have a black predecessor without assuming any right-hand edge. -/
theorem black_in_past {b : Nat → Nat → Bool} (recurrence : Recurrence b)
    (origin : b 0 0 = true) (a h n : Nat) (hn : h ≤ n) (ha : h≤2*a)
    (wh : Row b a h n false) :
    ∃ j, j+1 ≤ a ∧ 2*j+2 ≤ h ∧ Row b (a-j-1) (h-2*j-2) (n-2) true := by
  obtain hw | ⟨hc,_⟩ := descent recurrence origin a h n hn wh
  · exact hw
  · omega
/-- A forbidden horizontal black block at all sufficiently old ages
excludes a current white block. The age payment is half the near depth. -/
theorem white_exclusion {b : Nat → Nat → Bool} (recurrence : Recurrence b)
    (origin : b 0 0=true) {a h n z w T : Nat} (hn : h ≤ n)
    (hl : h ≤ z+2) (hr : z+w+2 ≤ n) (ha : T+(h+1)/2 ≤ a)
    (late : ∀ s, T ≤ s → ¬Row b s z (z+w) true) : ¬Row b a h n false := by
  intro hw
  obtain ⟨j,hj,hdepth,hh⟩ := black_in_past recurrence origin a h n hn (by omega) hw
  exact late (a-j-1) (by omega) (fun i hi he => hh i (by omega) (by omega))
end MarkedWindowHorizontal

namespace MarkedWindowErosion
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30FiniteConfigs
open Rule30CenterRuns Rule30BlackRunErosion MarkedWindowInput
private theorem four (a b c d e f p : Bool) :
    rule a b c = !p → rule b c d = p → rule c d e = !p → rule d e f = p → a = p := by
  decide +revert

private theorem step (x : Int → Bool) (t : Nat) (p : Int) (v : Bool)
    (h1 : evol x (t+1) (p+1) = !v) (h2 : evol x (t+1) (p+2) = v)
    (h3 : evol x (t+1) (p+3) = !v) (h4 : evol x (t+1) (p+4) = v) :
    evol x t p = v := by
  simp only [wr_evol_succ_eq] at h1 h2 h3 h4
  simp only [show p+1-1=p by omega, show p+1+1=p+2 by omega] at h1
  simp only [show p+2-1=p+1 by omega, show p+2+1=p+3 by omega] at h2
  simp only [show p+3-1=p+2 by omega, show p+3+1=p+4 by omega] at h3
  simp only [show p+4-1=p+3 by omega, show p+4+1=p+5 by omega] at h4
  exact four _ _ _ _ _ _ _ h1 h2 h3 h4

private theorem next (z : Int) : nalt (z+1) = !nalt z := by
  have h := nalt_pred (z+1)
  rw [show z+1-1=z by omega] at h
  rw [h, Bool.not_not]

theorem backwards (x : Int → Bool) (i : Int) (a L e : Nat)
    (row : ∀ k, k < L → evol x a (i-(k:Int)) = preRow k e) :
    ∀ s, s ≤ a → ∀ z : Int, -(L:Int)+1-s ≤ z → z ≤ -(e:Int)-2-4*s →
        evol x (a-s) (i+z) = nalt z := by
  intro s
  induction s with
  | zero =>
    intro _ z zl zr
    have hh := row (-z).toNat (by omega)
    rw [show i+z=i-(((-z).toNat:Nat):Int) by omega, show a-0=a by omega, hh]
    unfold preRow nalt alt
    by_cases hz : z % 2 = 0
    · rw [decide_eq_true hz, decide_eq_false (by omega)]
      rfl
    · rw [decide_eq_false hz, decide_eq_true (by omega)]
      rfl
  | succ s ih =>
    intro hs z zl zr
    have h (n : Int) (hl : 1 ≤ n) (hr : n ≤ 4) :
        evol x (a-(s+1)+1) (i+z+n) = nalt (z+n) := by
      rw [show a-(s+1)+1=a-s by omega, show i+z+n=i+(z+n) by omega]
      exact ih (by omega) _ (by omega) (by omega)
    have p2 : nalt (z+2) = nalt z := by
      rw [show z+2=(z+1)+1 by omega, next, next,Bool.not_not]
    have p3 : nalt (z+3) = !nalt z := by
      rw [show z+3=(z+2)+1 by omega, next,p2]
    have p4 : nalt (z+4) = nalt z := by
      rw [show z+4=(z+3)+1 by omega, next,p3,Bool.not_not]
    exact step x (a-(s+1)) (i+z) (nalt z)
      ((h 1 (by omega) (by omega)).trans (next z))
      ((h 2 (by omega) (by omega)).trans p2)
      ((h 3 (by omega) (by omega)).trans p3)
      ((h 4 (by omega) (by omega)).trans p4)
end MarkedWindowErosion

open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30FiniteConfigs
open MarkedWindowInput Rule30CenterRuns MarkedWindowErosion

/-- Value at western depth k and date t given one pulse at s and the
immediately ensuing black eastern neighbor. -/
def fan (s t k : Nat) : Bool :=
  if t+k=s then true else if s<t+k ∧ k%2=1 then true else false

private theorem interior (s t k : Nat) : fan s t (k+2) =
    xor (fan s (t+1) (k+1)) (fan s t (k+1) || fan s t k) := by
  unfold fan
  repeat' first | split <;> (try omega) | rfl

private theorem boundary (s t : Nat) : fan s t 1 =
    xor (fan s (t+1) 0) (fan s t 0 || decide (s<t)) := by
  unfold fan
  by_cases ht : s<t
  · rw [decide_eq_true ht]
    repeat' first | split <;> (try omega) | rfl
  · rw [decide_eq_false ht]
    repeat' first | split <;> (try omega) | rfl

theorem triangle (x : Int → Bool) (i : Int) (a s H : Nat)
    (center : ∀ t, a≤t → t≤H → evol x t i = decide (t=s))
    (right : ∀ t, a≤t → t<H → evol x t (i+1) = decide (s<t)) :
    ∀ k t, a≤t → t+k≤H → evol x t (i-(k:Int))=fan s t k
  | 0,t,ha,ht => by
    simpa [fan,decide_eq_true_eq] using center t ha (by omega)
  | 1,t,ha,ht => by
    have hh := evol_left x t i
    change evol x t (i-1) = fan s t 1
    rw [hh, show evol x (t+1) i=fan s (t+1) 0 by simpa using triangle x i a s H center right 0 (t+1) (by omega) (by omega),
        show evol x t i=fan s t 0 by simpa using triangle x i a s H center right 0 t ha (by omega),
        right t ha (by omega), boundary]
  | k+2,t,ha,ht => by
    have hh := evol_left x t (i-((k+1:Nat):Int))
    rw [show i-((k+1:Nat):Int)-1=i-((k+2:Nat):Int) by omega,
        show i-((k+1:Nat):Int)+1=i-(k:Int) by omega] at hh
    rw [hh, triangle x i a s H center right (k+1) (t+1) (by omega) (by omega),
        triangle x i a s H center right (k+1) t ha (by omega),
        triangle x i a s H center right k t ha (by omega), interior]

/-- All data are physical hypotheses on a single evolution. Only one eastern
neighbor observation is needed, taken on the date after the pulse. -/
theorem pulse_row (x : Int → Bool) (i : Int) (a p q : Nat) (pos : 0<p)
    (before : ∀ j, j<p → evol x (a+j) i=false)
    (black : evol x (a+p) i=true)
    (after : ∀ j, j<q → evol x (a+p+1+j) i=false)
    (right : evol x (a+p+1) (i+1)=true) :
    ∀ k, k≤p+q → evol x a (i-(k:Int)) = preRow k (p-1) := by
  have eastern_off : evol x (a+p) (i+1)=false := by
    rw [wr_evol_succ_eq, show i+1-1=i by omega, black] at right
    cases h : evol x (a+p) (i+1) <;> simp_all [rule]
  have center (t : Nat) (ha : a≤t) (ht : t≤a+p+q) : evol x t i=decide (t=a+p) := by
    by_cases h : t=a+p
    · simpa [h] using black
    rw [decide_eq_false h]
    by_cases hlt : t<a+p
    · simpa only [show a+(t-a)=t by omega] using before (t-a) (by omega)
    · simpa only [show a+p+1+(t-(a+p+1))=t by omega] using after (t-(a+p+1)) (by omega)
  have east (t : Nat) (ha : a≤t) (ht : t<a+p+q) : evol x t (i+1)=decide (a+p<t) := by
    by_cases h : a+p<t
    · rw [decide_eq_true h]
      simpa only [show a+p+1+(t-(a+p+1))=t by omega] using
        black_stays_evol x i (a+p+1) q after right (t-(a+p+1)) (by omega)
    rw [decide_eq_false h]
    cases he : evol x t (i+1) with
    | false => rfl
    | true =>
      have prior (j : Nat) (hj : j<a+p-t) : evol x (t+j) i=false := by
        simpa only [show a+(t+j-a)=t+j by omega] using before (t+j-a) (by omega)
      have hh := black_stays_evol x i t (a+p-t) prior he (a+p-t) (by omega)
      rw [show t+(a+p-t)=a+p by omega,eastern_off] at hh
      contradiction
  intro k hk
  rw [triangle x i a (a+p) (a+p+q) center east k a (by omega) (by omega)]
  unfold fan preRow
  split
  · exact (decide_eq_true (by omega)).symm
  split
  · exact (decide_eq_true (by omega)).symm
  · exact (decide_eq_false (by omega)).symm

open Rule30BlackRunErosion MarkedWindowClock
open MarkedWindowHorizontal Rule30FiniteDiagonals Rule30Diagonals Rule30AgedLeftDiagonals
private theorem nalt_succ (z : Int) : nalt (z+1) = !nalt z := by
  have h := nalt_pred (z+1)
  rw [show z+1-1=z by omega] at h
  rw [h,Bool.not_not]

private theorem row_erosion (x : Int → Bool) (lo i : Int) (a L e s : Nat)
    (edge : x lo = true) (left : ∀ p, p < lo → x p = false)
    (row : ∀ k, k<L → evol x a (i-(k:Int))=preRow k e)
    (age : s < a) (reach : 5*(s:Int)+e+3 ≤ a+i-lo) :
    (L:Int)+2*s ≤ a+i-lo := by
  refine Classical.byContradiction fun bad => ?_
  let z : Int := lo-((a-s:Nat):Int)-i
  have hb := backwards x i a L e row s (by omega)
  have h0 := hb z (by dsimp [z]; omega) (by dsimp [z]; omega)
  have h1 := hb (z+1) (by dsimp [z]; omega) (by dsimp [z]; omega)
  rw [show i+z=lo-((a-s:Nat):Int) by dsimp [z]; omega, evol_left_edge edge left] at h0
  obtain ⟨u,hu⟩ : ∃ u, a-s = u+1 := ⟨a-s-1,by omega⟩
  rw [show i+(z+1)=lo-((a-s:Nat):Int)+1 by dsimp [z]; omega, hu,
      evol_left_edge_succ edge left u, nalt_succ, ← h0] at h1
  contradiction

/-- Only a spatial row is required. It can be produced either by an
uninterrupted run or by the marked pulse. -/
theorem row_linked {x : Int → Bool} {lo i : Int} (left : ∀ p, p<lo → x p=false)
    (head : x lo=true) (a L m h e : Nat) (depth : (m:Int)=(a:Int)+i-lo)
    (size : 2≤h) (reached : h≤m) (past : (h-2)/5<a)
    (hbound : ¬Row (Ld x lo) a h m false)
    (row : ∀ k, k<L → evol x a (i-(k:Int))=preRow k e) :
    5*L+2*h≤5*m+12 := by
  refine Classical.byContradiction fun bad => ?_
  have small : e<m-h := by
    refine Classical.byContradiction fun large => ?_
    apply hbound
    intro k hk hkm
    change evol x a (lo-(a:Int)+(k:Int)) = false
    have hw := row (m-k) (by omega)
    rw [show i-((m-k:Nat):Int)=lo-(a:Int)+(k:Int) by omega] at hw
    rw [hw]
    exact decide_eq_false (by omega)
  let s := (h-2)/5
  have hlim := row_erosion x lo i a L e s head left row (by dsimp [s]; omega)
    (by dsimp [s]; omega)
  dsimp [s] at hlim
  omega

private theorem singleton_horizontal (a m c : Nat) (hc : 4≤c) (age : 16*(2^c*2^c)≤a)
    (reach : 6*c+1+2*2^c≤m) : ¬Row (Ld seed 0) a (6*c+1) m false := by
  have hl : ∀ p : Int, p<0 → seed p=false := fun _ h => decide_eq_false (by omega)
  have hp : seed 0 = true := by decide
  have lift (k t : Nat) : Ld seed 0 k t = D k t := by
    unfold Ld D
    rw [evol_seed]
    congr 1
    omega
  let z := 6*c-1
  let b := fun k => D (z+k)
  have hq := three_mul_lt_pow hc
  have h6 : 6*c ≤ 2*2^c := by omega
  have hprod := Nat.mul_le_mul_right (2^c) h6
  rw [Nat.mul_assoc 2] at hprod
  have hpow : 2^c≤2^c*2^c := by
    have h := Nat.mul_le_mul_left (2^c) (Nat.two_pow_pos c)
    simpa using h
  have gap : ¬Row (Ld seed 0) a (6*c+1) m false := by
    apply white_exclusion (Ld_recurrence hl) (by simpa [Ld,evol] using hp)
      (z:=z) (w:=2*2^c) (T:=1+6*c*2^c+(2*2^c)*2^c) (by omega)
      (by dsimp [z]; omega) (by dsimp [z]; omega) (by rw [Nat.mul_assoc 2];omega)
    intro s hs hh
    have hrec : Strip b := fun k t => D_step (z+k) t
    have d0 : PeriodFrom (b 0) (1+6*c*2^c) (2^c) := by
      apply left_driver
      dsimp [z]; omega
    have d1 : PeriodFrom (b 1) (1+6*c*2^c) (2^c) := by
      apply left_driver
      dsimp [z]; omega
    apply no_black_strip hrec (Nat.two_pow_pos _) hs d0 d1
    intro k hk
    change D (z+k) s = true
    rw [←lift]
    exact hh _ (by omega) (by omega)
  exact gap

theorem singleton_row_geometric (i : Int) (a L m c e : Nat) (depth : (m:Int)=(a:Int)+i)
    (hc : 4≤c) (age : 16*(2^c*2^c)≤a) (reach : 6*c+1+2*2^c≤m)
    (row : ∀ k, k<L → evol seed a (i-(k:Int))=preRow k e) : 5*L+12*c≤5*m+10 := by
  have hl : ∀ p : Int, p<0 → seed p=false := fun _ h => decide_eq_false (by omega)
  have hp : seed 0 = true := by decide
  have hq := three_mul_lt_pow hc
  have hpow : 2^c≤2^c*2^c := by
    have h := Nat.mul_le_mul_left (2^c) (Nat.two_pow_pos c)
    simpa using h
  have gap := singleton_horizontal a m c hc age reach
  have h := row_linked (i:=i) hl hp a L m (6*c+1) e (by omega) (by omega)
    (by omega) (by omega) gap row
  omega

theorem marked_pulse_linear {x : Int → Bool} {lo i : Int}
    (left : ∀ y, y<lo → x y=false) (head : x lo=true)
    (a p q : Nat) (pos : 0<p) (arrived : lo-i≤a)
    (before : ∀ j, j<p → evol x (a+j) i=false)
    (black : evol x (a+p) i=true) (after : ∀ j, j<q → evol x (a+p+1+j) i=false)
    (right : evol x (a+p+1) (i+1)=true) :
    ((p+q:Nat):Int) ≤ a+i-lo+1 := by
  refine Classical.byContradiction fun bad => ?_
  have row := pulse_row x i a p q pos before black after right
  let m := ((a:Int)+i-lo).toNat
  have hm : (m:Int)=a+i-lo := by dsimp [m]; omega
  have h0 := row m (by omega)
  have h1 := row (m+1) (by omega)
  have h2 := row (m+2) (by omega)
  rw [show i-(m:Int)=lo-(a:Int) by omega,evol_left_edge head left] at h0
  rw [evol_eq_false_of_lt left a _ (by omega)] at h1 h2
  have p0 := preRow_eq_true h0.symm
  have p1 := preRow_eq_false h1.symm
  have p2 := preRow_eq_false h2.symm
  omega

/-- The one-bit marker is equivalent to the initial white interval of exactly
the sufficient length, even if there is no black cell anywhere on the east. -/
theorem mark_iff_vacuum (x : Int → Bool) (i : Int) (a p : Nat)
    (before : ∀ j, j<p → evol x (a+j) i=false) (black : evol x (a+p) i=true) :
    evol x (a+p+1) (i+1)=true ↔
      ∀ k : Nat, 1≤k → k≤p+2 → evol x a (i+k)=false := by
  have step : evol x (a+p+1) (i+1)=true ↔
      evol x (a+p) (i+1)=false ∧ evol x (a+p) (i+2)=false := by
    rw [wr_evol_succ_eq,show i+1-1=i by omega,show i+1+1=i+2 by omega,black]
    cases evol x (a+p) (i+1) <;> cases evol x (a+p) (i+2) <;> decide
  rw [step]
  by_cases hr : ∃ z, i<z ∧ evol x a z=true
  · obtain ⟨e,he,hb⟩ := first_black_evol x i a hr
    have first := front_moves_evol x i a e p before he hb
    have bound : evol x (a+p) (i+1)=false ∧ evol x (a+p) (i+2)=false ↔ p+2≤e := by
      constructor
      · intro ⟨h1,h2⟩
        by_cases eg : e≤p
        · have be := (first e eg (by omega)).2
          rw [show i+((e-e+1:Nat):Int)=i+1 by omega] at be
          have ww (j : Nat) (hj : j<p-e) : evol x (a+e+j) i=false := by
            rw [show a+e+j=a+(e+j) by omega]
            exact before _ (by omega)
          have h := black_stays_evol x i (a+e) (p-e) ww be (p-e) (by omega)
          rw [show a+e+(p-e)=a+p by omega,h1] at h
          contradiction
        by_cases eq : e=p+1
        · have hh := (first p (by omega) (by omega)).2
          rw [show i+((e-p+1:Nat):Int)=i+2 by omega,h2] at hh
          contradiction
        omega
      · intro le
        have wh := (first p (by omega) (by omega)).1
        exact ⟨wh 1 (by omega) (by omega),wh 2 (by omega) (by omega)⟩
    rw [bound]
    constructor
    · intro h k hk hh
      exact he k hk (by omega)
    · intro vac
      refine Classical.byContradiction fun bad => ?_
      have h := vac (e+1) (by omega) (by omega)
      rw [hb] at h
      contradiction
  · have allw (z : Int) (hz : i<z) : evol x a z=false := by
      cases r : evol x a z
      · rfl
      · exact False.elim (hr ⟨z,hz,r⟩)
    have wh := right_white_evol x i a p before allw p (by omega)
    exact ⟨fun _ k hk _ => allw _ (by omega),
      fun _ => ⟨wh _ (by omega),wh _ (by omega)⟩⟩

/-- A marked pulse forces the very next black date to be unmarked. This
includes two adjacent black dates (q=0). -/
theorem next_pulse_unmarked (x : Int → Bool) (i : Int) (b q : Nat)
    (right : evol x (b+1) (i+1)=true)
    (between : ∀ j, j<q → evol x (b+1+j) i=false)
    (next_black : evol x (b+1+q) i=true) : evol x (b+1+q+1) (i+1)=false := by
  have h := black_stays_evol x i (b+1) q between right q (by omega)
  rw [wr_evol_succ_eq,show i+1-1=i by omega,next_black,h]
  rfl

/-- The white suffix is controlled by three fifths of the age left over
after charging for the prefix. Both lengths are charged jointly. -/
theorem marked_trade (a p q : Nat) (pos : 0<p)
    (before : ∀ j, j<p → cell (a+j) 0=false)
    (black : cell (a+p) 0=true) (after : ∀ j, j<q → cell (a+p+1+j) 0=false)
    (right : cell (a+p+1) 1=true) : 3*p+5*q≤3*a+7 := by
  have pre (j : Nat) (hj : j<p) : evol seed (a+j) 0 = false := by
    rw [evol_seed]; exact before j hj
  have post (j : Nat) (hj : j<q) : evol seed (a+p+1+j) 0 = false := by
    rw [evol_seed]; exact after j hj
  have hb : evol seed (a+p) 0=true := by rw [evol_seed]; exact black
  have hr : evol seed (a+p+1) (0+1)=true := by rw [evol_seed]; exact right
  have left : ∀ z : Int, z<0 → seed z=false := fun _ h => decide_eq_false (by omega)
  have head : seed 0=true := by decide
  by_cases enough : p+2≤a
  · let s := (a-p-2)/5
    have row := pulse_row seed 0 a p q pos pre hb post hr
    have h := row_erosion seed 0 0 a (p+q+1) (p-1) s head left
      (fun k hk => row k (by omega)) (by dsimp [s]; omega) (by dsimp [s]; omega)
    dsimp [s] at h
    omega
  · have h := marked_pulse_linear left head a p q pos (by omega) pre hb post hr
    omega

/-- The white prefix alone leaves a three-logarithm margin in this branch. -/
theorem marked_prefix_log (a p : Nat) (age : 4096≤a) (pos : 0<p)
    (before : ∀ j, j<p → cell (a+j) 0=false)
    (black : cell (a+p) 0=true) (right : cell (a+p+1) 1=true) :
    p+3*a.log2≤a+14 := by
  have row := pulse_row seed 0 a p 0 pos
    (fun j hj => by rw [evol_seed]; exact before j hj) (by rw [evol_seed]; exact black)
    (fun _ h => by omega) (by rw [evol_seed]; exact right)
  let c := (a.log2-4)/2
  have hk : 12≤a.log2 := (Nat.le_log2 (by omega)).2 (by simpa using age)
  have hc : 4≤c := by dsimp [c]; omega
  have hp := (Nat.le_log2 (show a≠0 by omega)).1 (show 4+(c+c)≤a.log2 by dsimp [c]; omega)
  rw [Nat.pow_add,Nat.pow_add] at hp
  have h3 := three_mul_lt_pow hc
  have hpow : 2^c≤2^c*2^c := by
    have hh := Nat.mul_le_mul_left (2^c) (Nat.two_pow_pos c)
    simpa using hh
  have gap := singleton_horizontal a a c hc hp (by omega)
  have short : p+6*c<a := by
    refine Classical.byContradiction fun bad => ?_
    apply gap
    intro k hk hka
    have hw := row (a-k) (by omega)
    change evol seed a (0-(a:Int)+(k:Int))=false
    rw [show 0-(a:Int)+(k:Int)=0-((a-k:Nat):Int) by omega,hw]
    exact decide_eq_false (by omega)
  dsimp [c] at short
  omega

/-- The entire interrupted window, including the unique black date, obeys
the same logarithmic margin as an uninterrupted white run. -/
theorem marked_pulse_log (a p q : Nat) (age : 4096≤a) (pos : 0<p)
    (before : ∀ j, j<p → cell (a+j) 0=false)
    (black : cell (a+p) 0=true) (after : ∀ j, j<q → cell (a+p+1+j) 0=false)
    (right : cell (a+p+1) 1=true) :
    5*(p+q+1)+6*a.log2≤5*a+40 := by
  have ht := marked_trade a p q pos before black after right
  have hp := marked_prefix_log a p age pos before black right
  omega

end Ruliology.CellularAutomata.Rule30MarkedWhiteWindows
