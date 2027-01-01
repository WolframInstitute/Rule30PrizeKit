module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30FiniteBlackRuns
public import Ruliology.CellularAutomata.Rule30DrivenLeft
public import Ruliology.CellularAutomata.Rule30NineBlackWall

/-!
# Rule 30: columns of isolated black cells at least ten white cells apart, periodic or not

`Rule30NineBlackWall` turns the columns whose black runs all have length at least 9 into a
statement about the left half alone. This module does the same for the opposite class: columns
that are white except for single black cells (*pulses*) with at least ten white cells between
consecutive ones. Nothing is periodic.

Say `c` is *sparse* (`Sparse c`) if `c 0` is black, every black cell of `c` is followed by at
least ten white cells, and `c` has infinitely many black cells.

* `exists_after`: **the right half is captured.** If column `i` of any configuration is sparse
  from time `t0`, then at some pulse the three cells right of it read white, white, black one
  step later (`After`). A pulse is *bad* if the four cells right of it read `111x` or `1101`;
  after a pulse that is not bad, column `i + 1` is black from the third step until the next
  pulse, which is at least nine steps, and `Rule30FiniteBlackRuns.nine_black` gives `After`
  there. Three consecutive pulses cannot all be bad (`entry`): a certificate on the eight cells
  right of the column, with the ninth free at every step and every gap length at least 10
  allowed, checked by `decide`.
* `right_of_law`: **the law.** From such a pulse on, at every white cell of column `i`, column
  `i + 1` is black exactly if the two cells of column `i` before it are white: it reads white,
  white, and then black until the next pulse, whatever the right half is.
* `law_of_evol`: so `c (k + 1) = left k xor (c k || !(c (k - 1) || c (k - 2)))`, where `left` is
  column `i - 1`.
* `evol_of_law`: **conversely**, a sparse `c` and a left start whose driven left half
  `Rule30DrivenLeft.L c s` returns `c` through that law give a configuration whose column `0` is
  `c` for ever (with the right half `101` and white beyond).
* `sparse_column_iff`: **the equivalence.** Some configuration that is white far to the left has
  a column that is sparse from some time on, if and only if some left start that is white far to
  the left, driven by some sparse wall `c`, satisfies the law at every step.

So "every column of every configuration with a leftmost black cell that has infinitely many
black cells has, infinitely often, a black cell with another black cell among the ten cells
after it" is equivalent to a statement about a half line beside a white wall whose column `-1`
reads `1` except `0 1 0 0` from the step before each pulse to two steps after it. Whether the
class is empty is open, and nothing here decides it. For an eventually periodic sparse column the
law makes column `i + 1` periodic at the white cells, which is the hypothesis of the kit's masked
form of Jen's theorem. For rows with a leftmost black cell,
`Rule30SevenLong.seven_long_no_period` excludes periodic gap sequences with all gaps at least
ten in every column. The kit excludes periodic pulse trains of the single cell with long gaps
by other certificates (`Rule30White17Runs`, `Rule30MixedGapClocks`).

The threshold 10 is what `nine_black` gives: with ten white cells the latched column `i + 1` is
black for nine steps before the next pulse. The reduction is from Trevor Cappallo's and Claude's
(Anthropic) notes of November 2026.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30SparsePulseWall

open Rule30Jen Rule30Realization Rule30DrivenLeft Rule30FiniteBlackRuns
open Rule30BlackRuns (stepRow)
open Rule30NineBlackWall (glue LeftFinite evol_eq_L evol_white_left)

/-! ### Sparse sequences -/

/-- `c` starts with a black cell, every black cell is followed by at least ten white cells, and
there are infinitely many black cells. -/
def Sparse (c : Nat → Bool) : Prop :=
  c 0 = true ∧ (∀ t, c t = true → ∀ s, 1 ≤ s → s ≤ 10 → c (t + s) = false) ∧
    ∀ t, ∃ t', t ≤ t' ∧ c t' = true

theorem Sparse.shift {c : Nat → Bool} (h : Sparse c) {T : Nat} (hT : c T = true) :
    Sparse (fun k => c (T + k)) := by
  refine ⟨hT, fun t ht s h1 h2 => ?_, fun t => ?_⟩
  · have := h.2.1 (T + t) ht s h1 h2
    rwa [Nat.add_assoc] at this
  · obtain ⟨t', h1, h2⟩ := h.2.2 (T + t)
    exact ⟨t' - T, by omega, by show c (T + (t' - T)) = true; rw [show T + (t' - T) = t' by omega]; exact h2⟩

/-- The first black cell after `a`. -/
theorem first_pulse (c : Nat → Bool) (a : Nat) (h : ∃ t', a + 1 ≤ t' ∧ c t' = true) :
    ∃ p, a < p ∧ c p = true ∧ ∀ j, a < j → j < p → c j = false := by
  obtain ⟨t', h1, h2⟩ := h
  have key : ∀ n, (∀ j, a < j → j ≤ a + n → c j = false) ∨
      ∃ p, a < p ∧ c p = true ∧ ∀ j, a < j → j < p → c j = false := by
    intro n
    induction n with
    | zero => exact Or.inl (fun j h1 h2 => by omega)
    | succ n ih =>
      rcases ih with hw | hp
      · cases hc : c (a + n + 1) with
        | true => exact Or.inr ⟨a + n + 1, by omega, hc, fun j h1 h2 => hw j h1 (by omega)⟩
        | false =>
          refine Or.inl (fun j h1 h2 => ?_)
          rcases Nat.lt_or_ge j (a + n + 1) with hlt | hge
          · exact hw j h1 (by omega)
          · rw [show j = a + n + 1 by omega]; exact hc
      · exact Or.inr hp
  rcases key (t' - a) with hw | hp
  · have := hw t' (by omega) (by omega)
    rw [h2] at this; exact absurd this (by decide)
  · exact hp

/-! ### Local steps -/

theorem evol_step (x : Int → Bool) (t : Nat) (p q r : Int) (hq : q = p + 1) (hr : r = p + 2) :
    evol x (t + 1) q = rule (evol x t p) (evol x t q) (evol x t r) := by
  subst hq; subst hr
  show rule (evol x t (p + 1 - 1)) (evol x t (p + 1)) (evol x t (p + 1 + 1)) = _
  rw [show p + 1 - 1 = p by omega, show p + 1 + 1 = p + 2 by omega]

/-- The state one step after a pulse at time `a` in column `i`: the three cells right of the
column read white, white, black. -/
def After (x : Int → Bool) (i : Int) (a : Nat) : Prop :=
  evol x (a + 1) (i + 1) = false ∧ evol x (a + 1) (i + 2) = false ∧ evol x (a + 1) (i + 3) = true

theorem after_of_start (x : Int → Bool) (i : Int) (a : Nat) (h0 : evol x a i = true)
    (h1 : evol x a (i + 1) = true) (h2 : evol x a (i + 2) = false) (h3 : evol x a (i + 3) = true) :
    After x i a := by
  refine ⟨?_, ?_, ?_⟩
  · rw [evol_step x a i (i + 1) (i + 2) (by omega) (by omega), h0, h1, h2]; rfl
  · rw [evol_step x a (i + 1) (i + 2) (i + 3) (by omega) (by omega), h1, h2, h3]; rfl
  · rw [evol_step x a (i + 2) (i + 3) (i + 4) (by omega) (by omega), h2, h3]
    cases evol x a (i + 4) <;> rfl

theorem after_two (x : Int → Bool) (i : Int) (a : Nat) (h : After x i a)
    (h1 : evol x (a + 1) i = false) :
    evol x (a + 2) (i + 1) = false ∧ evol x (a + 2) (i + 2) = true := by
  have e1 : evol x (a + 2) (i + 1) =
      rule (evol x (a + 1) i) (evol x (a + 1) (i + 1)) (evol x (a + 1) (i + 2)) :=
    evol_step x (a + 1) i (i + 1) (i + 2) (by omega) (by omega)
  have e2 : evol x (a + 2) (i + 2) =
      rule (evol x (a + 1) (i + 1)) (evol x (a + 1) (i + 2)) (evol x (a + 1) (i + 3)) :=
    evol_step x (a + 1) (i + 1) (i + 2) (i + 3) (by omega) (by omega)
  rw [e1, e2, h1, h.1, h.2.1, h.2.2]
  exact ⟨rfl, rfl⟩

theorem after_three (x : Int → Bool) (i : Int) (a : Nat) (h : After x i a)
    (h1 : evol x (a + 1) i = false) (h2 : evol x (a + 2) i = false) :
    evol x (a + 3) (i + 1) = true := by
  obtain ⟨u2, v2⟩ := after_two x i a h h1
  have e : evol x (a + 3) (i + 1) =
      rule (evol x (a + 2) i) (evol x (a + 2) (i + 1)) (evol x (a + 2) (i + 2)) :=
    evol_step x (a + 2) i (i + 1) (i + 2) (by omega) (by omega)
  rw [e, h2, u2, v2]; rfl

/-- Under a white cell, a black cell of the next column stays black. -/
theorem latch (x : Int → Bool) (i : Int) (a : Nat) (h3 : evol x (a + 3) (i + 1) = true) :
    ∀ m, (∀ j, 3 ≤ j → j < 3 + m → evol x (a + j) i = false) →
      evol x (a + (3 + m)) (i + 1) = true
  | 0, _ => h3
  | m + 1, hw => by
    have ih := latch x i a h3 m (fun j h1 h2 => hw j h1 (by omega))
    have e : evol x (a + (3 + (m + 1))) (i + 1) =
        rule (evol x (a + (3 + m)) i) (evol x (a + (3 + m)) (i + 1))
          (evol x (a + (3 + m)) (i + 2)) :=
      evol_step x (a + (3 + m)) i (i + 1) (i + 2) (by omega) (by omega)
    rw [e, hw (3 + m) (by omega) (by omega), ih]
    cases evol x (a + (3 + m)) (i + 2) <;> rfl

/-- Nine black cells of column `i + 1` before the next pulse give `After` there. -/
theorem after_next (x : Int → Bool) (i : Int) (a n : Nat) (hn : 10 ≤ n)
    (hu : ∀ j, 3 ≤ j → j ≤ n + 1 → evol x (a + j) (i + 1) = true)
    (hp : evol x (a + n + 1) i = true) : After x i (a + n + 1) := by
  have h9 := nine_black x (a + n + 1 - 8) (i + 1) (fun s hs => by
    rw [show a + n + 1 - 8 + s = a + (n - 7 + s) by omega]
    exact hu (n - 7 + s) (by omega) (by omega))
  rw [show a + n + 1 - 8 + 9 = a + n + 1 + 1 by omega] at h9
  have hu' : evol x (a + n + 1) (i + 1) = true := hu (n + 1) (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [evol_step x (a + n + 1) i (i + 1) (i + 2) (by omega) (by omega), hp, hu']
    cases evol x (a + n + 1) (i + 2) <;> rfl
  · have := h9.1
    rwa [show i + 1 + 1 = i + 2 by omega] at this
  · have := h9.2
    rwa [show i + 1 + 2 = i + 3 by omega] at this

/-- After a pulse that is not bad, column `i + 1` is black at the third step. -/
theorem good_three (x : Int → Bool) (i : Int) (a : Nat) (hp : evol x a i = true)
    (h1 : evol x (a + 1) i = false) (h2 : evol x (a + 2) i = false)
    (hg : (evol x a (i + 1) && evol x a (i + 2) && (evol x a (i + 3) || evol x a (i + 4))) = false) :
    evol x (a + 3) (i + 1) = true := by
  have e3 : evol x (a + 3) (i + 1) =
      rule (evol x (a + 2) i) (evol x (a + 2) (i + 1)) (evol x (a + 2) (i + 2)) :=
    evol_step x (a + 2) i (i + 1) (i + 2) (by omega) (by omega)
  have e2u : evol x (a + 2) (i + 1) =
      rule (evol x (a + 1) i) (evol x (a + 1) (i + 1)) (evol x (a + 1) (i + 2)) :=
    evol_step x (a + 1) i (i + 1) (i + 2) (by omega) (by omega)
  have e2v : evol x (a + 2) (i + 2) =
      rule (evol x (a + 1) (i + 1)) (evol x (a + 1) (i + 2)) (evol x (a + 1) (i + 3)) :=
    evol_step x (a + 1) (i + 1) (i + 2) (i + 3) (by omega) (by omega)
  rw [e3, h2, e2u, e2v, h1, evol_step x a i (i + 1) (i + 2) (by omega) (by omega),
    evol_step x a (i + 1) (i + 2) (i + 3) (by omega) (by omega),
    evol_step x a (i + 2) (i + 3) (i + 4) (by omega) (by omega), hp]
  revert hg
  cases evol x a (i + 1) <;> cases evol x a (i + 2) <;> cases evol x a (i + 3) <;>
    cases evol x a (i + 4) <;> decide

/-! ### The eight cells right of the column -/

/-- The cells at columns `i + 1, …, i + 8` at time `a`. -/
def win (x : Int → Bool) (i : Int) (a : Nat) : List Bool := rowAt x a (i + 1) 8

theorem rowAt_snoc (x : Int → Bool) (t : Nat) : ∀ (n : Nat) (p : Int),
    rowAt x t p (n + 1) = rowAt x t p n ++ [evol x t (p + n)]
  | 0, p => by
    show [evol x t p] = [evol x t (p + 0)]
    rw [Int.add_zero]
  | n + 1, p => by
    have ih := rowAt_snoc x t n (p + 1)
    show evol x t p :: rowAt x t (p + 1) (n + 1) =
      evol x t p :: (rowAt x t (p + 1) n ++ [evol x t (p + ((n + 1 : Nat) : Int))])
    rw [ih, show p + 1 + (n : Int) = p + ((n + 1 : Nat) : Int) by omega]

/-- One step of the window, with the ninth cell as a free input. -/
def step8 (a : Bool) (w : List Bool) (f : Bool) : List Bool := stepRow a (w ++ [f])

theorem win_succ (x : Int → Bool) (i : Int) (a : Nat) :
    win x i (a + 1) = step8 (evol x a i) (win x i a) (evol x a (i + 9)) := by
  have h := stepRow_rowAt x a 8 (i + 1)
  rw [show i + 1 - 1 = i by omega, rowAt_snoc x a 8 (i + 1),
    show i + 1 + ((8 : Nat) : Int) = i + 9 by omega] at h
  exact h.symm

theorem length_win (x : Int → Bool) (i : Int) (a : Nat) : (win x i a).length = 8 :=
  length_rowAt x a 8 (i + 1)

/-- The `k` low bits of `n`, lowest first. -/
def bits : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, n => decide (n % 2 = 1) :: bits k (n / 2)

/-- The number whose low bits are `l`, lowest first. -/
def code : List Bool → Nat
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * code l

theorem bits_code : ∀ l : List Bool, bits l.length (code l) = l
  | [] => rfl
  | b :: l => by
    have ih := bits_code l
    cases b
    · simp [bits, code, ih]
    · have h1 : (1 + 2 * code l) % 2 = 1 := by omega
      have h2 : (1 + 2 * code l) / 2 = code l := by omega
      simp [bits, code, h1, h2, ih]

theorem code_lt : ∀ l : List Bool, code l < 2 ^ l.length
  | [] => by simp [code]
  | b :: l => by
    have ih := code_lt l
    have : 2 ^ (b :: l).length = 2 * 2 ^ l.length := by simp [Nat.pow_succ, Nat.mul_comm]
    rw [this]
    cases b <;> simp [code] <;> omega

/-- A set of windows as a number: bit `code w` is set if `w` is in the set. -/
def InMask (m : Nat) (w : List Bool) : Prop := m.testBit (code w) = true

/-- A pulse is bad if the four cells right of it read `111x` or `1101`. -/
def badB : List Bool → Bool
  | u :: v :: w :: z :: _ => u && v && (w || z)
  | _ => false

/-- Every step from a window of `m`, under the centre cell `a` and either free cell, lands in
`m'`. -/
def stepOK (a : Bool) (m m' : Nat) : Bool :=
  (List.range (2 ^ 8)).all fun n => !m.testBit n ||
    (m'.testBit (code (step8 a (bits 8 n) false)) && m'.testBit (code (step8 a (bits 8 n) true)))

theorem bits_code8 {w : List Bool} (hw : w.length = 8) : bits 8 (code w) = w := by
  rw [← hw]; exact bits_code w

theorem code_lt8 {w : List Bool} (hw : w.length = 8) : code w ∈ List.range (2 ^ 8) := by
  have := code_lt w
  rw [hw] at this
  exact List.mem_range.mpr this

theorem stepOK_sound {a : Bool} {m m' : Nat} (h : stepOK a m m' = true) {w : List Bool}
    (hw : w.length = 8) (hm : InMask m w) (f : Bool) : InMask m' (step8 a w f) := by
  have h' := List.all_eq_true.mp h (code w) (code_lt8 hw)
  rw [bits_code8 hw, show m.testBit (code w) = true from hm] at h'
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h'
  cases f
  · exact h'.1
  · exact h'.2

/-- A chain of twelve sets: the windows at a pulse, then one, two, …, ten steps later, then
eleven or more steps later. -/
def chainOK (l : List Nat) : Bool :=
  stepOK true (l.getD 0 0) (l.getD 1 0) &&
    (List.range 10).all (fun d => stepOK false (l.getD (d + 1) 0) (l.getD (d + 2) 0)) &&
    stepOK false (l.getD 11 0) (l.getD 11 0)

/-- From a pulse at time `a` with its window in the first set of a chain: `d` steps later, with
white cells in between, the window is in set `min d 11`. -/
theorem round (x : Int → Bool) (i : Int) (l : List Nat) (hl : chainOK l = true) (a : Nat)
    (hp : evol x a i = true) (h0 : InMask (l.getD 0 0) (win x i a)) :
    ∀ e, (∀ j, 1 ≤ j → j < e + 1 → evol x (a + j) i = false) →
      InMask (l.getD (min (e + 1) 11) 0) (win x i (a + (e + 1))) := by
  simp only [chainOK, Bool.and_eq_true] at hl
  obtain ⟨⟨hl1, hl2⟩, hl3⟩ := hl
  intro e
  induction e with
  | zero =>
    intro _
    have := stepOK_sound hl1 (length_win x i a) h0 (evol x a (i + 9))
    rw [← hp, ← win_succ] at this
    exact this
  | succ e ih =>
    intro hw
    have ih' := ih (fun j h1 h2 => hw j h1 (by omega))
    have hc := hw (e + 1) (by omega) (by omega)
    have hs : win x i (a + (e + 1 + 1)) =
        step8 false (win x i (a + (e + 1))) (evol x (a + (e + 1)) (i + 9)) := by
      rw [← hc]; exact win_succ x i (a + (e + 1))
    rw [hs]
    rcases Nat.lt_or_ge e 10 with hlt | hge
    · have h2 := List.all_eq_true.mp hl2 e (List.mem_range.mpr hlt)
      rw [show min (e + 1) 11 = e + 1 by omega] at ih'
      rw [show min (e + 1 + 1) 11 = e + 2 by omega]
      exact stepOK_sound h2 (length_win x i _) ih' _
    · rw [show min (e + 1) 11 = 11 by omega] at ih'
      rw [show min (e + 1 + 1) 11 = 11 by omega]
      exact stepOK_sound hl3 (length_win x i _) ih' _

/-! ### The certificate: three consecutive pulses are not all bad -/

/-- After a bad pulse: all bad windows, then their images. -/
def chain1 : List Nat := [61741645934367546088063851379317772976648605236227113295106520417677827147904,
  454086624460063511464984254936031011189294057512006452399816239276032590081,
  7691195729672136978523236520623350809103441148951825339416692553123723481089,
  113190365655618025626485078259048825498994215726188271856258371650557317185,
  3745883144810763387461323966757036251535570333052536398087828409171174754305,
  18219839089058793693867569591003351516909683974191026981758657788051628491265,
  76102631505282109125465455839436379106074905763630396896083088861393446273569,
  76105502682313148175008347886609500440735973463900855236044484850235501847075,
  76116103117675436590088052687082260828535163503117042441767037603707032707627,
  18276611411952937305053625374864484913857967436274161817393779879945148310059,
  76173526513369020762820766712007831191498074106713339441919955740343562412585,
  18276598471178533858870434668427853747088765287991455918359891028037870297643]

/-- After a second bad pulse in a row. -/
def chain2 : List Nat := [3618502802146104440561913179585755482600587640687961580844707707111446937600,
  26959946667150639796128516811462819523601075901899201747370209444096,
  1766875709721718177233860397094418861019096089355461618116876862629085184,
  1725541898989309599919900001494942291546345706956231488559141724618752,
  3618668430683792083390922461751767740132372945855548408199923533040851091456,
  113190365523980868639674358480211818819208501760188434465750856934266765824,
  61628509056482407941801735692444291892535209134269536059898015172936803549184,
  18092513997250552083894972234768583811055519314227941830485632659106851979778,
  72384190779000396137018443645997263596098951514766312227820009488385979712040,
  220926653008922199364188169285628646313211194305379528338091679764455458,
  14356764732300103350195034086997640765899392493039400197036428572695207944,
  14544906974919832778722035170444076332013589888602389299518685455138938691616]

theorem chain1_ok : chainOK chain1 = true := by decide +kernel

theorem chain2_ok : chainOK chain2 = true := by decide +kernel

theorem bad_in : (allLists 8).all (fun w => !badB w || (chain1.getD 0 0).testBit (code w)) = true := by
  decide +kernel

theorem link : (List.range (2 ^ 8)).all (fun n =>
    !((chain1.getD 11 0).testBit n && badB (bits 8 n)) || (chain2.getD 0 0).testBit n) = true := by
  decide +kernel

theorem dead : (List.range (2 ^ 8)).all (fun n =>
    !((chain2.getD 11 0).testBit n && badB (bits 8 n))) = true := by
  decide +kernel

/-- A pulse of a sparse column and the next one are at least eleven steps apart. -/
theorem gap_ge {c : Nat → Bool} (h : Sparse c) {T p : Nat} (hT : c T = true) (hTp : T < p)
    (hp : c p = true) : T + 11 ≤ p := by
  rcases Nat.lt_or_ge p (T + 11) with hlt | hge
  · have := h.2.1 T hT (p - T) (by omega) (by omega)
    rw [show T + (p - T) = p by omega, hp] at this
    exact absurd this (by decide)
  · exact hge

/-- **Three consecutive pulses are not all bad**, for every right half. -/
theorem entry (x : Int → Bool) (i : Int) (t0 : Nat) (hS : Sparse (fun k => evol x (t0 + k) i)) :
    ∃ T, evol x (t0 + T) i = true ∧ badB (win x i (t0 + T)) = false := by
  cases hb0 : badB (win x i (t0 + 0)) with
  | false => exact ⟨0, hS.1, hb0⟩
  | true =>
    obtain ⟨p, hp0, hp, hpw⟩ := first_pulse (fun k => evol x (t0 + k) i) 0 (hS.2.2 (0 + 1))
    have hp11 := gap_ge hS hS.1 hp0 hp
    have m0 : InMask (chain1.getD 0 0) (win x i (t0 + 0)) := by
      have := List.all_eq_true.mp bad_in (win x i (t0 + 0))
        (by have := mem_allLists (win x i (t0 + 0)); rwa [length_win] at this)
      rw [hb0] at this
      simp only [Bool.not_true, Bool.false_or] at this
      exact this
    have r1 := round x i chain1 chain1_ok (t0 + 0) hS.1 m0 (p - 1)
      (fun j h1 h2 => hpw j (by omega) (by omega))
    rw [show min (p - 1 + 1) 11 = 11 by omega, show t0 + 0 + (p - 1 + 1) = t0 + p by omega] at r1
    cases hb1 : badB (win x i (t0 + p)) with
    | false => exact ⟨p, hp, hb1⟩
    | true =>
      obtain ⟨q, hq0, hq, hqw⟩ := first_pulse (fun k => evol x (t0 + k) i) p (hS.2.2 (p + 1))
      have hq11 := gap_ge hS hp hq0 hq
      have m1 : InMask (chain2.getD 0 0) (win x i (t0 + p)) := by
        have := List.all_eq_true.mp link (code (win x i (t0 + p))) (code_lt8 (length_win x i _))
        rw [bits_code8 (length_win x i _), hb1, show (chain1.getD 11 0).testBit
          (code (win x i (t0 + p))) = true from r1] at this
        simp only [Bool.and_self, Bool.not_true, Bool.false_or] at this
        exact this
      have r2 := round x i chain2 chain2_ok (t0 + p) hp m1 (q - p - 1)
        (fun j h1 h2 => by
          have := hqw (p + j) (by omega) (by omega)
          rwa [← Nat.add_assoc] at this)
      rw [show min (q - p - 1 + 1) 11 = 11 by omega,
        show t0 + p + (q - p - 1 + 1) = t0 + q by omega] at r2
      cases hb2 : badB (win x i (t0 + q)) with
      | false => exact ⟨q, hq, hb2⟩
      | true =>
        have := List.all_eq_true.mp dead (code (win x i (t0 + q))) (code_lt8 (length_win x i _))
        rw [bits_code8 (length_win x i _), hb2, show (chain2.getD 11 0).testBit
          (code (win x i (t0 + q))) = true from r2] at this
        exact absurd this (by decide)

/-- **The right half is captured.** A sparse column has a pulse with `After`. -/
theorem exists_after (x : Int → Bool) (i : Int) (t0 : Nat)
    (hS : Sparse (fun k => evol x (t0 + k) i)) :
    ∃ T, evol x (t0 + T) i = true ∧ After x i (t0 + T) := by
  obtain ⟨T, hT, hg⟩ := entry x i t0 hS
  obtain ⟨q, hq0, hq, hqw⟩ := first_pulse (fun k => evol x (t0 + k) i) T (hS.2.2 (T + 1))
  have hq11 := gap_ge hS hT hq0 hq
  have hwh : ∀ j, 1 ≤ j → j ≤ q - T - 1 → evol x (t0 + T + j) i = false := fun j h1 h2 => by
    have := hqw (T + j) (by omega) (by omega)
    rwa [← Nat.add_assoc] at this
  have hg' : (evol x (t0 + T) (i + 1) && evol x (t0 + T) (i + 1 + 1) &&
      (evol x (t0 + T) (i + 1 + 1 + 1) || evol x (t0 + T) (i + 1 + 1 + 1 + 1))) = false := hg
  rw [show i + 1 + 1 = i + 2 by omega, show i + 2 + 1 = i + 3 by omega,
    show i + 3 + 1 = i + 4 by omega] at hg'
  have h3 := good_three x i (t0 + T) hT (hwh 1 (by omega) (by omega)) (hwh 2 (by omega) (by omega))
    hg'
  have hu : ∀ j, 3 ≤ j → j ≤ q - T - 1 + 1 → evol x (t0 + T + j) (i + 1) = true := fun j h1 h2 => by
    have := latch x i (t0 + T) h3 (j - 3) (fun j' h1' h2' => hwh j' (by omega) (by omega))
    rwa [show 3 + (j - 3) = j by omega] at this
  have hA := after_next x i (t0 + T) (q - T - 1) (by omega) hu
    (by rw [show t0 + T + (q - T - 1) + 1 = t0 + q by omega]; exact hq)
  rw [show t0 + T + (q - T - 1) + 1 = t0 + q by omega] at hA
  exact ⟨q, hq, hA⟩

/-! ### The law of column `i + 1` -/

/-- From a pulse with `After`, every later time has a last pulse with `After`. Only the cells of
column `i` up to time `t` are used. -/
theorem last_pulse (x : Int → Bool) (i : Int) (t0 : Nat) (c : Nat → Bool) (hS : Sparse c)
    (hI : After x i t0) : ∀ t, (∀ k, k ≤ t → evol x (t0 + k) i = c k) →
      ∃ T, T ≤ t ∧ c T = true ∧ (∀ j, T < j → j ≤ t → c j = false) ∧ After x i (t0 + T)
  | 0, _ => ⟨0, Nat.le_refl 0, hS.1, fun j h1 h2 => by omega, hI⟩
  | t + 1, hcol => by
    obtain ⟨T, hT, hcT, hw, hA⟩ := last_pulse x i t0 c hS hI t (fun k hk => hcol k (by omega))
    cases hc : c (t + 1) with
    | false =>
      refine ⟨T, by omega, hcT, fun j h1 h2 => ?_, hA⟩
      rcases Nat.lt_or_ge j (t + 1) with hlt | hge
      · exact hw j h1 (by omega)
      · rw [show j = t + 1 by omega]; exact hc
    | true =>
      have hn := gap_ge hS hcT (by omega) hc
      have hcol' : ∀ j, T + j ≤ t + 1 → evol x (t0 + T + j) i = c (T + j) := fun j hj => by
        rw [Nat.add_assoc]; exact hcol (T + j) hj
      have hwh : ∀ j, 1 ≤ j → j ≤ t - T → evol x (t0 + T + j) i = false := fun j h1 h2 => by
        rw [hcol' j (by omega)]; exact hw (T + j) (by omega) (by omega)
      have h3 := after_three x i (t0 + T) hA (hwh 1 (by omega) (by omega))
        (hwh 2 (by omega) (by omega))
      have hu : ∀ j, 3 ≤ j → j ≤ t - T + 1 → evol x (t0 + T + j) (i + 1) = true :=
        fun j h1 h2 => by
          have := latch x i (t0 + T) h3 (j - 3) (fun j' h1' h2' => hwh j' (by omega) (by omega))
          rwa [show 3 + (j - 3) = j by omega] at this
      have hA' := after_next x i (t0 + T) (t - T) (by omega) hu
        (by rw [show t0 + T + (t - T) + 1 = t0 + (t + 1) by omega, hcol (t + 1) (Nat.le_refl _)]; exact hc)
      rw [show t0 + T + (t - T) + 1 = t0 + (t + 1) by omega] at hA'
      exact ⟨t + 1, Nat.le_refl _, hc, fun j h1 h2 => by omega, hA'⟩

/-- **The law of column `i + 1`**, for every right half: at a white cell of column `i` it is
black exactly if the two cells of column `i` before it are white. -/
theorem right_of_law (x : Int → Bool) (i : Int) (t0 : Nat) (c : Nat → Bool) (hS : Sparse c)
    (hI : After x i t0) (t : Nat) (hcol : ∀ k, k ≤ t → evol x (t0 + k) i = c k)
    (ht : c t = false) : evol x (t0 + t) (i + 1) = !(c (t - 1) || c (t - 2)) := by
  obtain ⟨T, hT, hcT, hw, hA⟩ := last_pulse x i t0 c hS hI t hcol
  have hTt : T < t := by
    rcases Nat.lt_or_ge T t with h | h
    · exact h
    · have : T = t := by omega
      rw [this, ht] at hcT; exact absurd hcT (by decide)
  have hwh : ∀ j, 1 ≤ j → j ≤ t - T → evol x (t0 + T + j) i = false := fun j h1 h2 => by
    rw [Nat.add_assoc, hcol (T + j) (by omega)]; exact hw (T + j) (by omega) (by omega)
  rcases Nat.lt_or_ge (t - T) 3 with hlt | hge
  · rcases Nat.lt_or_ge (t - T) 2 with h1 | h2
    · have e : t = T + 1 := by omega
      subst e
      rw [show T + 1 - 1 = T by omega, hcT, ← Nat.add_assoc]
      exact hA.1
    · have e : t = T + 2 := by omega
      subst e
      rw [show T + 2 - 2 = T by omega, hcT, ← Nat.add_assoc,
        (after_two x i (t0 + T) hA (hwh 1 (by omega) (by omega))).1]
      cases c (T + 2 - 1) <;> rfl
  · have h3 := after_three x i (t0 + T) hA (hwh 1 (by omega) (by omega))
      (hwh 2 (by omega) (by omega))
    have := latch x i (t0 + T) h3 (t - T - 3) (fun j' h1' h2' => hwh j' (by omega) (by omega))
    rw [show t0 + T + (3 + (t - T - 3)) = t0 + t by omega] at this
    rw [this, hw (t - 1) (by omega) (by omega), hw (t - 2) (by omega) (by omega)]
    rfl

/-- **The law.** If column `i` is sparse from time `t0` and `After` holds there, its next cell is
its left neighbour `xor` (itself or the negation of (one of its two previous cells)). -/
theorem law_of_evol (x : Int → Bool) (i : Int) (t0 : Nat)
    (hS : Sparse (fun k => evol x (t0 + k) i)) (hI : After x i t0) (k : Nat) :
    evol x (t0 + (k + 1)) i = xor (evol x (t0 + k) (i - 1))
      (evol x (t0 + k) i || !(evol x (t0 + (k - 1)) i || evol x (t0 + (k - 2)) i)) := by
  show rule (evol x (t0 + k) (i - 1)) (evol x (t0 + k) i) (evol x (t0 + k) (i + 1)) = _
  cases hc : evol x (t0 + k) i with
  | true => cases evol x (t0 + k) (i - 1) <;> cases evol x (t0 + k) (i + 1) <;> rfl
  | false =>
    rw [right_of_law x i t0 (fun k => evol x (t0 + k) i) hS hI k (fun _ _ => rfl) hc]
    rfl

/-! ### From the law to a configuration -/

/-- The right half `101`, white beyond. -/
def r3 (p : Int) : Bool := decide (p = 1 ∨ p = 3)

/-- **The converse.** Let `c` be sparse and let the left half driven by `c` from the start `s`
return `c` through the law. Then the configuration `s`, `c 0`, `101` evolves, at and left of
column `0`, as that driven left half. -/
theorem evol_of_law (c : Nat → Bool) (s : Int → Bool) (h : Sparse c)
    (hlaw : ∀ t, c (t + 1) = xor (L c s t (-1)) (c t || !(c (t - 1) || c (t - 2)))) :
    ∀ (t t' : Nat), t' ≤ t → ∀ p : Int, p ≤ 0 → evol (glue s (c 0) r3) t' p = L c s t' p
  | 0, t', ht', p, hp => by
    have : t' = 0 := by omega
    subst this
    rcases Int.lt_or_eq_of_le hp with hlt | heq
    · rw [L_zero hlt]; show glue s (c 0) r3 p = s p; simp [glue, hlt]
    · subst heq; rw [L_col0]; show glue s (c 0) r3 0 = c 0; simp [glue]
  | t + 1, t', ht', p, hp => by
    have ih := evol_of_law c s h hlaw t
    rcases Nat.lt_or_ge t' (t + 1) with hlt | hge
    · exact ih t' (by omega) p hp
    · have : t' = t + 1 := by omega
      subst this
      show rule (evol (glue s (c 0) r3) t (p - 1)) (evol (glue s (c 0) r3) t p)
        (evol (glue s (c 0) r3) t (p + 1)) = _
      rcases Int.lt_or_eq_of_le hp with hneg | hzero
      · rw [ih t (Nat.le_refl t) (p - 1) (by omega), ih t (Nat.le_refl t) p hp,
          ih t (Nat.le_refl t) (p + 1) (by omega), L_succ hneg]
      · subst hzero
        rw [ih t (Nat.le_refl t) (0 - 1) (by omega), ih t (Nat.le_refl t) 0 (by omega), L_col0,
          L_col0, hlaw t, show (0 : Int) - 1 = -1 by omega]
        cases hc : c t with
        | true => cases L c s t (-1) <;> cases evol (glue s (c 0) r3) t (0 + 1) <;> rfl
        | false =>
          have hcol : ∀ k, k ≤ t → evol (glue s (c 0) r3) (0 + k) 0 = c k := fun k hk => by
            rw [Nat.zero_add, ih k hk 0 (by omega), L_col0]
          have hI : After (glue s (c 0) r3) 0 0 :=
            after_of_start (glue s (c 0) r3) 0 0 (by show glue s (c 0) r3 0 = true; simp [glue, h.1])
              (by show glue s (c 0) r3 (0 + 1) = true; simp [glue, r3])
              (by show glue s (c 0) r3 (0 + 2) = false; simp [glue, r3])
              (by show glue s (c 0) r3 (0 + 3) = true; simp [glue, r3])
          have key := right_of_law (glue s (c 0) r3) 0 0 c h hI t hcol hc
          rw [Nat.zero_add] at key
          rw [key]
          cases L c s t (-1) <;> rfl

/-! ### The equivalence -/

/-- Some column of some configuration that is white far to the left is sparse from some time
on. -/
def SparseColumn : Prop :=
  ∃ (x : Int → Bool) (i : Int) (t0 : Nat), LeftFinite x ∧ Sparse (fun k => evol x (t0 + k) i)

/-- Some left start that is white far to the left, driven by a sparse wall `c`, returns `c`
through the law: column `-1` of the driven left half is
`c (t + 1) xor (c t || !(c (t - 1) || c (t - 2)))`. -/
def SparseWall : Prop :=
  ∃ (c : Nat → Bool) (s : Int → Bool), LeftFinite s ∧ Sparse c ∧
    ∀ t, c (t + 1) = xor (L c s t (-1)) (c t || !(c (t - 1) || c (t - 2)))

/-- **The equivalence.** A sparse column exists if and only if a sparse wall with a left half
that follows it exists. -/
theorem sparse_column_iff : SparseColumn ↔ SparseWall := by
  constructor
  · rintro ⟨x, i, t0, ⟨lo, hlo⟩, hS⟩
    obtain ⟨T, hT, hA⟩ := exists_after x i t0 hS
    have hS' : Sparse (fun k => evol x (t0 + T + k) i) := by
      have := hS.shift hT
      have e : (fun k => (fun k => evol x (t0 + k) i) (T + k)) =
          (fun k => evol x (t0 + T + k) i) := funext (fun k => by rw [Nat.add_assoc])
      rwa [e] at this
    refine ⟨fun k => evol x (t0 + T + k) i, fun p => evol x (t0 + T) (i + p),
      ⟨lo - (t0 + T : Nat) - i, fun p hp => ?_⟩, hS', fun t => ?_⟩
    · exact evol_white_left x lo hlo (t0 + T) (i + p) (by omega)
    · have := law_of_evol x i (t0 + T) hS' hA t
      rw [← evol_eq_L x i (t0 + T) t (-1) (by omega), show i + (-1 : Int) = i - 1 by omega]
      exact this
  · rintro ⟨c, s, ⟨lo, hlo⟩, hS, hlaw⟩
    have hcol : ∀ k, evol (glue s (c 0) r3) (0 + k) 0 = c k := fun k => by
      rw [Nat.zero_add, evol_of_law c s hS hlaw k k (Nat.le_refl k) 0 (by omega), L_col0]
    refine ⟨glue s (c 0) r3, 0, 0, ⟨min lo 0, fun p hp => ?_⟩, ?_⟩
    · have hp0 : p < 0 := by omega
      show glue s (c 0) r3 p = false
      simp only [glue, hp0, ↓reduceIte]
      exact hlo p (by omega)
    · have e : (fun k => evol (glue s (c 0) r3) (0 + k) 0) = c := funext hcol
      rw [e]; exact hS

end Rule30SparsePulseWall
end Ruliology.CellularAutomata
