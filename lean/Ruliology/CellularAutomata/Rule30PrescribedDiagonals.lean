module

public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30HealingBound
public import Ruliology.CellularAutomata.Rule30OneColumnCapacity

/-!
# Repeating columns beside a prescribed left diagonal

Prescribe the colors `y` of `j + 1` cells of a left diagonal `k ↦ (t + k, i - k)` that starts on a column. Few words can stand in the
column beside it, whatever the first row is.

* `words_length`, `words_mem`: at most `(50/27) · (94/25)^j` words of `2 j + 1` cells, out of `2 · 4^j`.
* `few_words`: at most `(50/27) · (94/25)^j · P · 2^(P-2j-1)` words of length `P ≥ 2 j + 1` can be repeated in a column, from any tick on,
  if a later diagonal that starts on the column has these colors. `almost_every_diagonal`: for `j = (P-1)/2` this is a vanishing share
  of the `2^P` words. The bound is at least `2^P` for `2 ≤ P ≤ 164`.
* `no_white_diagonal`: a repeated word outside this set breaks every later white diagonal that starts on the column, in every column of
  every configuration.
* `exception`: `01101000010111` is repeated beside a diagonal that is white for ever, so the set is not always empty.

Proof. The column `c` and the mask `column or right neighbor` determine the left side (`side`). The diagonal cell `k` columns to the left is
`c (2 k)` xor something older (`side_flip`), so the prescribed colors fix every second cell of the column. The masks branch through the
three states of `Rule30OneColumnCapacity`. With the weights 50, 34, 27 two ticks multiply the number of pairs (column, mask) by at most
`94/25 < 4` (`double_weight`).

`Rule30FreeRightWords` bounds the center words beside a completely fixed left half. Here one diagonal is fixed and the rest of the left
side is free, so the tick at which the repetition begins does not matter.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PrescribedDiagonals

open Rule30Jen (rule allLists mem_allLists length_allLists length_le_of_subset)
open Rule30Realization (evol rule_left)
open Rule30HealingBound (IsR30Z)
open Rule30OneColumnCapacity (Tag allowed route route_sound)

/-- Cell `(t, -s)`, solved sideways from the column `c` and the mask `m` (`column or right neighbor`). -/
def side (c m : Nat → Bool) : Nat → Nat → Bool
  | 0, t => c t
  | 1, t => c (t+1) ^^ m t
  | s+2, t => side c m (s+1) (t+1) ^^ (side c m (s+1) t || side c m s t)

theorem side_hist {h : Nat → Int → Bool} (hh : IsR30Z h) : ∀ s t, side (fun t => h t 0) (fun t => h t 0 || h t 1) s t = h t (-(s:Int))
  | 0, t => by simp [side]
  | 1, t => by
    have := rule_left (h t (0-1)) (h t 0) (h t (0+1))
    rw [← hh t 0] at this; simp only [side]; simpa using this.symm
  | s+2, t => by
    have e := rule_left (h t (-((s+1:Nat):Int)-1)) (h t (-((s+1:Nat):Int))) (h t (-((s+1:Nat):Int)+1))
    rw [← hh t] at e
    rw [side, side_hist hh (s+1) (t+1), side_hist hh (s+1) t, side_hist hh s t]
    have a : -((s+1:Nat):Int)-1 = -((s+2:Nat):Int) := by omega
    have b : -((s+1:Nat):Int)+1 = -(s:Int) := by omega
    rw [a, b] at e; exact e.symm

/-- `side s t` uses the column only up to tick `t + s`, and the mask only before it. -/
theorem side_same {c c' m m' : Nat → Bool} {n : Nat} (hc : ∀ t, t < n → c t = c' t) (hm : ∀ t, t < n → m t = m' t) :
    ∀ s t, t + s < n → side c m s t = side c' m' s t
  | 0, t, h => hc t h
  | 1, t, h => by simp only [side]; rw [hc (t+1) h, hm t (by omega)]
  | s+2, t, h => by
    simp only [side]
    rw [side_same hc hm (s+1) (t+1) (by omega), side_same hc hm (s+1) t (by omega), side_same hc hm s t (by omega)]

/-- The newest cell of the column enters by xor. -/
theorem side_flip {c c' m m' : Nat → Bool} {n : Nat} (hc : ∀ t, t < n → c t = c' t) (hm : ∀ t, t < n → m t = m' t) :
    ∀ s t, t + s = n → (side c m s t ^^ c n) = (side c' m' s t ^^ c' n)
  | 0, t, h => by obtain rfl : t = n := h; simp [side]
  | 1, t, h => by
    obtain rfl : t+1 = n := h
    simp only [side]; rw [hm t (by omega)]; cases c (t+1) <;> cases c' (t+1) <;> cases m' t <;> rfl
  | s+2, t, h => by
    have ih := side_flip hc hm (s+1) (t+1) (by omega)
    simp only [side]
    rw [side_same hc hm (s+1) t (by omega), side_same hc hm s t (by omega)]
    revert ih
    cases side c m (s+1) (t+1) <;> cases side c' m' (s+1) (t+1) <;> cases c n <;> cases c' n <;>
      cases (side c' m' (s+1) t || side c' m' s t) <;> simp

/-! ### The tree of columns and masks -/

/-- One tick: the possible values of the mask `column or right neighbor`, and what is known next. The states and their steps are those
of `Rule30OneColumnCapacity.route`, which reads `right neighbor and not column`. -/
def branch (g : Tag) (c : Bool) : List (Bool × Tag) := [false, true].filterMap fun o => (route g c o).map fun n => (c || o, n)

theorem branch_ok {g : Tag} {r : Bool} (h : allowed g r) (c s : Bool) :
    ∃ b ∈ branch g c, b.1 = (c || r) ∧ allowed b.2 (rule c r s) := by
  obtain ⟨n, one, two⟩ := route_sound g c r (rule c r s) h fun e => by subst e; cases c <;> cases s <;> rfl
  refine ⟨(c || (r && !c), n), List.mem_filterMap.mpr ⟨r && !c, by cases r <;> cases c <;> simp, by rw [one]; rfl⟩, ?_, two⟩
  cases c <;> cases r <;> rfl

structure St where
  cs : List Bool
  ms : List Bool
  tag : Tag

def St.step (st : St) (d : Bool) : List St := (branch st.tag d).map fun b => ⟨st.cs ++ [d], st.ms ++ [b.1], b.2⟩

/-- The color at tick `2 k` that puts the color `v` on the diagonal, `k` cells to the left at tick `k`. -/
def St.force (v : Bool) (k : Nat) (st : St) : Bool := v ^^ side (fun t => st.cs.getD t false) (fun t => st.ms.getD t false) k k

def St.double (v : Bool) (k : Nat) (st : St) : List St := (st.step (st.force v k)).flatMap fun u => u.step false ++ u.step true

/-- All histories of column and mask before tick `2 j` with the colors `y` on the diagonal. -/
def tree (y : Nat → Bool) : Nat → List St
  | 0 => [⟨[], [], .both⟩]
  | j+1 => (tree y j).flatMap (St.double (y j) j)

/-! ### Counting -/

/-- The weights of the three states. -/
def wt : Tag → Nat
  | .both => 50
  | .white => 34
  | .black => 27

def weight (l : List St) : Nat := (l.map fun st => wt st.tag).sum

theorem weight_append (a b : List St) : weight (a ++ b) = weight a + weight b := by simp [weight]

theorem double_weight (v : Bool) (k : Nat) (st : St) : 25 * weight (st.double v k) ≤ 94 * wt st.tag := by
  obtain ⟨cs, ms, g⟩ := st
  unfold St.double
  generalize St.force v k _ = d
  cases g <;> cases d <;> simp [St.step, branch, route, weight, wt]

theorem tree_weight (y : Nat → Bool) : ∀ j, 25^j * weight (tree y j) ≤ 50 * 94^j
  | 0 => by simp [tree, weight, wt]
  | j+1 => by
    have key : ∀ l : List St, 25 * weight (l.flatMap (St.double (y j) j)) ≤ 94 * weight l := by
      intro l; induction l with
      | nil => simp [weight]
      | cons a l ih =>
        have := double_weight (y j) j a
        rw [List.flatMap_cons, weight_append]
        have e : weight (a :: l) = wt a.tag + weight l := by simp [weight]
        rw [e]; omega
    have h1 := Nat.mul_le_mul_left (25^j) (key (tree y j))
    have h2 := Nat.mul_le_mul_left 94 (tree_weight y j)
    calc 25^(j+1) * weight (tree y (j+1)) = 25^j * (25 * weight ((tree y j).flatMap (St.double (y j) j))) := by
          rw [Nat.pow_succ, Nat.mul_assoc]; rfl
      _ ≤ 25^j * (94 * weight (tree y j)) := h1
      _ = 94 * (25^j * weight (tree y j)) := by rw [Nat.mul_left_comm]
      _ ≤ 94 * (50 * 94^j) := h2
      _ = 50 * 94^(j+1) := by rw [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm 94 (94^j)]

theorem length_weight (l : List St) : 27 * l.length ≤ weight l := by
  induction l with
  | nil => simp [weight]
  | cons a l ih =>
    have e : weight (a :: l) = wt a.tag + weight l := by simp [weight]
    have : 27 ≤ wt a.tag := by cases a.tag <;> simp [wt]
    rw [e, List.length_cons]; omega

theorem tree_length (y : Nat → Bool) (j : Nat) : 25^j * (27 * (tree y j).length) ≤ 50 * 94^j :=
  Nat.le_trans (Nat.mul_le_mul_left _ (length_weight _)) (tree_weight y j)

/-! ### Every history is in the tree -/

/-- The first `n` colors of a sequence. -/
local macro "pre" f:term:max n:term:max : term => `((List.range $n).map $f)

theorem pre_succ (f : Nat → Bool) (n : Nat) : pre f (n+1) = pre f n ++ [f n] := by simp [List.range_succ]
theorem pre_length (f : Nat → Bool) (n : Nat) : (pre f n).length = n := by simp
theorem pre_getD (f : Nat → Bool) {n t : Nat} (h : t < n) : (pre f n).getD t false = f t := by simp [List.getD, h]
theorem pre_end (f : Nat → Bool) (n : Nat) : (pre f n).getD n false = false := by simp [List.getD]

variable {h : Nat → Int → Bool}

def col (h : Nat → Int → Bool) (t : Nat) : Bool := h t 0
def mask (h : Nat → Int → Bool) (t : Nat) : Bool := h t 0 || h t 1

theorem step_mem (hh : IsR30Z h) {n : Nat} {st : St} (hc : st.cs = pre (col h) n) (hm : st.ms = pre (mask h) n) (hg : allowed st.tag (h n 1)) :
    ∃ u ∈ st.step (col h n), u.cs = pre (col h) (n+1) ∧ u.ms = pre (mask h) (n+1) ∧ allowed u.tag (h (n+1) 1) := by
  obtain ⟨b, mem, one, two⟩ := branch_ok hg (h n 0) (h n 2)
  refine ⟨⟨st.cs ++ [col h n], st.ms ++ [b.1], b.2⟩, List.mem_map.mpr ⟨b, mem, rfl⟩, ?_, ?_, ?_⟩
  · rw [pre_succ, hc]
  · rw [pre_succ, hm, one]; rfl
  · rw [hh n 1]; exact two

theorem force_eq (hh : IsR30Z h) {k : Nat} {st : St} (hc : st.cs = pre (col h) (2*k)) (hm : st.ms = pre (mask h) (2*k)) :
    st.force (h k (-(k:Int))) k = col h (2*k) := by
  have flip := side_flip (c := col h) (m := mask h) (c' := fun t => st.cs.getD t false) (m' := fun t => st.ms.getD t false) (n := 2*k)
    (fun t ht => by simp only [hc]; exact (pre_getD _ ht).symm) (fun t ht => by simp only [hm]; exact (pre_getD _ ht).symm) k k (by omega)
  have real : side (col h) (mask h) k k = h k (-(k:Int)) := side_hist hh k k
  have last : st.cs.getD (2*k) false = false := by rw [hc]; exact pre_end _ _
  simp only [last, real, Bool.xor_false] at flip
  unfold St.force; rw [← flip]
  cases h k (-(k:Int)) <;> cases col h (2*k) <;> rfl

theorem tree_mem (hh : IsR30Z h) {y : Nat → Bool} : ∀ j, (∀ k, k < j → h k (-(k:Int)) = y k) →
    ∃ st ∈ tree y j, st.cs = pre (col h) (2*j) ∧ st.ms = pre (mask h) (2*j) ∧ allowed st.tag (h (2*j) 1)
  | 0, _ => ⟨⟨[], [], .both⟩, by simp [tree], by simp, by simp, trivial⟩
  | j+1, hy => by
    obtain ⟨st, mem, hc, hm, hg⟩ := tree_mem hh j fun k hk => hy k (by omega)
    obtain ⟨u, um, uc, umm, ug⟩ := step_mem hh hc hm hg
    obtain ⟨v, vm, vc, vmm, vg⟩ := step_mem hh uc umm ug
    refine ⟨v, List.mem_flatMap.mpr ⟨st, mem, List.mem_flatMap.mpr ⟨u, ?_, ?_⟩⟩, vc, vmm, vg⟩
    · rw [← hy j (by omega), force_eq hh hc hm]; exact um
    · cases e : col h (2*j+1) <;> rw [e] at vm
      · exact List.mem_append_left _ vm
      · exact List.mem_append_right _ vm

/-- The words of `2 j + 1` cells that a column can read while the left diagonal from its first cell reads `y`. -/
def words (y : Nat → Bool) (j : Nat) : List (List Bool) := (tree y j).map fun st => st.cs ++ [st.force (y j) j]

theorem words_mem (hh : IsR30Z h) {y : Nat → Bool} {j : Nat} (hy : ∀ k, k ≤ j → h k (-(k:Int)) = y k) :
    pre (col h) (2*j+1) ∈ words y j := by
  obtain ⟨st, mem, hc, hm, _⟩ := tree_mem hh j fun k hk => hy k (by omega)
  refine List.mem_map.mpr ⟨st, mem, ?_⟩
  rw [← hy j (Nat.le_refl j), force_eq hh hc hm, hc, pre_succ]

/-- **Few words.** Among the `2 · 4^j` words of `2 j + 1` cells at most `(50/27) · (94/25)^j` can stand beside a prescribed left diagonal. -/
theorem words_length (y : Nat → Bool) (j : Nat) : 25^j * (27 * (words y j).length) ≤ 50 * 94^j := by
  rw [words, List.length_map]; exact tree_length y j

/-! ### Repeating words -/

theorem flatMap_length_const {α β : Type} {f : α → List β} {n : Nat} :
    ∀ {l : List α}, (∀ a ∈ l, (f a).length = n) → (l.flatMap f).length = l.length * n
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.length_append, h a (List.mem_cons_self ..), flatMap_length_const fun b hb => h b (List.mem_cons_of_mem _ hb),
      List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- Column `0` repeats `w` from tick `T` on. -/
def Repeats (h : Nat → Int → Bool) (T : Nat) (w : List Bool) : Prop := ∀ n, h (T+n) 0 = w.getD (n % w.length) false

/-- Some history repeats `w` in column `0` and, later, reads `y` along `j + 1` cells of a left diagonal that starts on the column. -/
def Carries (y : Nat → Bool) (j : Nat) (w : List Bool) : Prop :=
  ∃ h : Nat → Int → Bool, IsR30Z h ∧ ∃ T t, T ≤ t ∧ Repeats h T w ∧ ∀ k, k ≤ j → h (t+k) (-(k:Int)) = y k

/-- `w` from the letter `s` on. -/
def turn (w : List Bool) (s : Nat) : List Bool := (List.range w.length).map fun n => w.getD ((s+n) % w.length) false

theorem turn_length (w : List Bool) (s : Nat) : (turn w s).length = w.length := by simp [turn]

theorem turn_getD (w : List Bool) (s : Nat) {n : Nat} (h : n < w.length) : (turn w s).getD n false = w.getD ((s+n) % w.length) false := by
  simp [turn, List.getD, h]

theorem ext_getD {a b : List Bool} (h : a.length = b.length) (e : ∀ n, n < a.length → a.getD n false = b.getD n false) : a = b :=
  List.ext_getElem h fun n h1 h2 => by simpa [List.getD, h1, h2] using e n h1

theorem turn_back {w : List Bool} {s : Nat} (hs : s < w.length) : turn (turn w s) (w.length - s) = w := by
  refine ext_getD (by rw [turn_length, turn_length]) fun n hn => ?_
  rw [turn_length, turn_length] at hn
  rw [turn_getD _ _ (by rw [turn_length]; exact hn), turn_length, turn_getD _ _ (Nat.mod_lt _ (by omega)), Nat.add_mod_mod]
  have : s + (w.length - s + n) = n + w.length := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hn]

/-- The candidates of length `P`: a word of `words`, continued in any way, and turned. -/
def list (y : Nat → Bool) (j P : Nat) : List (List Bool) :=
  (List.range P).flatMap fun s => (words y j).flatMap fun u => (allLists (P-(2*j+1))).map fun v => turn (u ++ v) (P-s)

theorem list_length (y : Nat → Bool) (j P : Nat) : (list y j P).length = P * ((words y j).length * 2^(P-(2*j+1))) := by
  unfold list
  rw [flatMap_length_const (n := (words y j).length * 2^(P-(2*j+1))), List.length_range]
  intro s _
  exact flatMap_length_const fun u _ => by rw [List.length_map, length_allLists]

theorem list_mem {y : Nat → Bool} {j : Nat} {w : List Bool} (long : 2*j+1 ≤ w.length) (carries : Carries y j w) : w ∈ list y j w.length := by
  obtain ⟨h, hh, T, t, le, rep, diag⟩ := carries
  have later : IsR30Z fun n => h (t+n) := fun n p => hh (t+n) p
  have mem := words_mem later diag
  let s := (t-T) % w.length
  have hs : s < w.length := Nat.mod_lt _ (by omega)
  have start : pre (col fun n => h (t+n)) (2*j+1) = (turn w s).take (2*j+1) := by
    refine ext_getD (by simp [turn_length]; omega) fun n hn => ?_
    rw [pre_length] at hn
    rw [pre_getD _ hn]
    have a : ((turn w s).take (2*j+1)).getD n false = (turn w s).getD n false := by simp [List.getD, hn]
    rw [a, turn_getD _ _ (by omega)]
    have b := rep (t-T+n)
    rw [show T+(t-T+n) = t+n by omega] at b
    show h (t+n) 0 = _
    rw [b, Nat.mod_add_mod]
  rw [start] at mem
  refine List.mem_flatMap.mpr ⟨s, List.mem_range.mpr hs, List.mem_flatMap.mpr ⟨_, mem,
    List.mem_map.mpr ⟨(turn w s).drop (2*j+1), ?_, ?_⟩⟩⟩
  · have := mem_allLists ((turn w s).drop (2*j+1)); rwa [List.length_drop, turn_length] at this
  · rw [List.take_append_drop, turn_back hs]

/-- **Almost every repeating word forbids a prescribed diagonal.** Of the `2^P` words of `P ≥ 2 j + 1` cells, at most
`(50/27) · (94/25)^j · P · 2^(P-2j-1)` can repeat in a column of some history of rule 30 in which a left diagonal starts on the
column and reads `y` for `j + 1` cells. -/
theorem few_words (y : Nat → Bool) {j P : Nat} (long : 2*j+1 ≤ P) {l : List (List Bool)} (nd : l.Nodup)
    (all : ∀ w ∈ l, w.length = P ∧ Carries y j w) : 27 * 25^j * l.length ≤ 50 * 94^j * (P * 2^(P-(2*j+1))) := by
  have sub := length_le_of_subset (l₂ := list y j P) nd fun w hw => by
    obtain ⟨len, c⟩ := all w hw
    have := list_mem (by omega) c; rwa [len] at this
  rw [list_length] at sub
  have few := words_length y j
  calc 27 * 25^j * l.length ≤ 27 * 25^j * (P * ((words y j).length * 2^(P-(2*j+1)))) := Nat.mul_le_mul_left _ sub
    _ = (25^j * (27 * (words y j).length)) * (P * 2^(P-(2*j+1))) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ few

/-- If no history repeats `w` beside a white diagonal of `j + 1` cells, then in every column of every configuration that repeats `w`
from tick `T`, every left diagonal that starts on the column at a tick `t ≥ T` has a black cell among its first `j + 1`. By `few_words`
only few words of each length lack this property. -/
theorem no_white_diagonal {w : List Bool} {j : Nat} (typical : ¬ Carries (fun _ => false) j w) {x : Int → Bool} {i : Int} {T : Nat}
    (rep : ∀ n, evol x (T+n) i = w.getD (n % w.length) false) {t : Nat} (ht : T ≤ t) : ∃ k, k ≤ j ∧ evol x (t+k) (i-(k:Int)) = true := by
  refine Classical.byContradiction fun no => typical ⟨fun t p => evol x t (i+p), fun t p => ?_, T, t, ht, fun n => ?_, fun k hk => ?_⟩
  · show rule _ _ _ = rule _ _ _
    rw [show i+p-1 = i+(p-1) by omega, show i+p+1 = i+(p+1) by omega]
  · show evol x (T+n) (i+0) = _
    rw [Int.add_zero]; exact rep n
  · show evol x (t+k) (i+(-(k:Int))) = false
    cases e : evol x (t+k) (i+(-(k:Int)))
    · rfl
    · exact absurd ⟨k, hk, by rw [Int.sub_eq_add_neg]; exact e⟩ no

/-- A column that is met by long white diagonals again and again does not settle into a typical word. -/
theorem never_repeats {w : List Bool} {j : Nat} (typical : ¬ Carries (fun _ => false) j w) {x : Int → Bool} {i : Int}
    (white : ∀ T, ∃ t, T ≤ t ∧ ∀ k, k ≤ j → evol x (t+k) (i-(k:Int)) = false) (T : Nat) :
    ¬ ∀ n, evol x (T+n) i = w.getD (n % w.length) false := fun rep => by
  obtain ⟨t, ht, all⟩ := white T
  obtain ⟨k, hk, one⟩ := no_white_diagonal typical rep ht
  rw [all k hk] at one; cases one

/-! ### A vanishing share -/

private theorem succ_le_two_pow (a : Nat) : a + 1 ≤ 2^a := Nat.lt_two_pow_self

/-- `(94/100)^j` beats every constant times `j`. -/
theorem powers (C : Nat) : ∃ J, ∀ j, J ≤ j → C * (j+1) * 94^j < 100^j := by
  refine ⟨12*(2*(24*C+1)+2), fun j hj => ?_⟩
  obtain ⟨a, b, r, hb, hr, e⟩ : ∃ a b r, b < 2 ∧ r < 12 ∧ j = 12*(2*a+b)+r := ⟨j/12/2, j/12%2, j%12, by omega, by omega, by omega⟩
  have ha : 24*C+1 ≤ a := by omega
  have base : ∀ q, 2^q * 94^(12*q) ≤ 100^(12*q) := fun q => by
    rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]; exact Nat.pow_le_pow_left (by decide) q
  have one : C * (j+1) < 2^(2*a+b) := by
    have h1 : j + 1 ≤ 24*(a+1) := by omega
    have h2 : 24*C < 2^a := Nat.lt_of_lt_of_le (by omega) (Nat.le_of_lt (Nat.lt_two_pow_self (n := a)))
    calc C * (j+1) ≤ C * (24*(a+1)) := Nat.mul_le_mul_left _ h1
      _ = 24*C*(a+1) := by rw [← Nat.mul_assoc, Nat.mul_comm C 24]
      _ ≤ 24*C*2^a := Nat.mul_le_mul_left _ (succ_le_two_pow a)
      _ < 2^a*2^a := Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos a)
      _ = 2^(2*a) := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ 2^(2*a+b) := Nat.pow_le_pow_right (by decide) (by omega)
  have pos : 0 < 94^j := Nat.pow_pos (by decide)
  calc C * (j+1) * 94^j < 2^(2*a+b) * 94^j := Nat.mul_lt_mul_of_pos_right one pos
    _ = 2^(2*a+b) * 94^(12*(2*a+b)) * 94^r := by rw [Nat.mul_assoc, ← Nat.pow_add, ← e]
    _ ≤ 100^(12*(2*a+b)) * 100^r := Nat.mul_le_mul (base _) (Nat.pow_le_pow_left (by decide) r)
    _ = 100^j := by rw [← Nat.pow_add, ← e]

/-- The bound of `few_words` with `j = (P-1)/2` is a vanishing share of `2^P`. -/
theorem share (m : Nat) : ∃ P₀, ∀ P, P₀ ≤ P → ∀ n,
    27 * 25^((P-1)/2) * n ≤ 50 * 94^((P-1)/2) * (P * 2^(P-(2*((P-1)/2)+1))) → m * n < 2^P := by
  obtain ⟨J, small⟩ := powers (100*m)
  refine ⟨2*J+1, fun P hP n h => ?_⟩
  generalize ej : (P-1)/2 = j at h
  have hj := small j (by omega)
  have hP2 : P ≤ 2*(j+1) := by omega
  have split : 2^P = 2 * 4^j * 2^(P-(2*j+1)) := by
    rw [show (4:Nat) = 2^2 from rfl, ← Nat.pow_mul, ← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  have hundred : 100^j = 25^j * 4^j := by rw [← Nat.mul_pow]
  have pos : 0 < 27 * 25^j := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  refine Nat.lt_of_mul_lt_mul_left (a := 27 * 25^j) ?_
  have two : 0 < 2^(P-(2*j+1)) := Nat.two_pow_pos _
  calc 27 * 25^j * (m * n) = m * (27 * 25^j * n) := Nat.mul_left_comm ..
    _ ≤ m * (50 * 94^j * (P * 2^(P-(2*j+1)))) := Nat.mul_le_mul_left _ h
    _ ≤ m * (50 * 94^j * (2*(j+1) * 2^(P-(2*j+1)))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hP2))
    _ = 100*m*(j+1)*94^j * 2^(P-(2*j+1)) := by
      rw [show 100*m = m*50*2 by omega]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ < 100^j * 2^(P-(2*j+1)) := Nat.mul_lt_mul_of_pos_right hj two
    _ ≤ 27 * 25^j * 2^P := by
      rw [hundred, split]
      calc 25^j*4^j*2^(P-(2*j+1)) = 1 * (25^j*4^j*2^(P-(2*j+1))) := (Nat.one_mul _).symm
        _ ≤ 54 * (25^j*4^j*2^(P-(2*j+1))) := Nat.mul_le_mul_right _ (by decide)
        _ = 27 * 25^j * (2*4^j*2^(P-(2*j+1))) := by
          rw [show 54 = 27*2 from rfl]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- The same for any history and any colors `y`: words that are repeated beside a diagonal with these colors over half their length. -/
theorem almost_every_diagonal (m : Nat) : ∃ P₀, ∀ P, P₀ ≤ P → ∀ (y : Nat → Bool) (l : List (List Bool)), l.Nodup →
    (∀ w ∈ l, w.length = P ∧ Carries y ((P-1)/2) w) → m * l.length < 2^P := by
  obtain ⟨P₀, h⟩ := share m
  exact ⟨P₀+1, fun P hP y l nd all => h P (by omega) _ (few_words y (by omega) nd all)⟩

/-! ### A real exception -/

/-- The tile: left diagonal `a` (mod 14), `b` cells to the left (mod 4). Diagonals `0` and `7` are white. -/
def tile (a b : Nat) : Bool :=
  (([[false,false,false,false], [true,true,false,true], [true,true,true,true], [false,true,false,false], [true,false,true,false],
    [false,false,true,true], [false,true,true,false]] : List (List Bool)).getD (a%7) []).getD ((b+2*(a/7))%4) false

theorem tile_rule : ∀ a, a < 14 → ∀ b, b < 4 →
    tile ((a+2)%14) b = rule (tile a ((b+1)%4)) (tile ((a+1)%14) b) (tile ((a+2)%14) ((b+3)%4)) := by
  decide

def tiled (t : Nat) (p : Int) : Bool := tile (((t:Int)+p)%14).toNat ((-p)%4).toNat

theorem tiled_hist : IsR30Z tiled := fun t p => by
  have h := tile_rule (((t:Int)+(p-1))%14).toNat (by omega) ((-p)%4).toNat (by omega)
  unfold tiled
  rw [show ((((t+1:Nat):Int)+p)%14).toNat = ((((t:Int)+(p-1))%14).toNat+2)%14 by omega,
    show (((t:Int)+p)%14).toNat = ((((t:Int)+(p-1))%14).toNat+1)%14 by omega,
    show (((t:Int)+(p+1))%14).toNat = ((((t:Int)+(p-1))%14).toNat+2)%14 by omega,
    show ((-(p-1))%4).toNat = (((-p)%4).toNat+1)%4 by omega, show ((-(p+1))%4).toNat = (((-p)%4).toNat+3)%4 by omega]
  exact h

def tileWord : List Bool := [false,true,true,false,true,false,false,false,false,true,false,true,true,true]

theorem tile_word : ∀ a, a < 14 → tile a 0 = tileWord.getD a false := by decide
theorem tile_white : ∀ b, b < 4 → tile 0 b = false := by decide

/-- **"Almost every" can not become "every" here.** The word `01101000010111` is repeated beside a left diagonal that is white for ever. -/
theorem exception (j : Nat) : Carries (fun _ => false) j tileWord := by
  refine ⟨tiled, tiled_hist, 0, 0, Nat.le_refl _, fun n => ?_, fun k _ => ?_⟩
  · unfold tiled
    rw [show (((0+n:Nat):Int)+0)%14 = ((n%14:Nat):Int) by omega, Int.toNat_natCast]
    exact tile_word _ (Nat.mod_lt _ (by decide))
  · unfold tiled
    rw [show (((0+k:Nat):Int)+-(k:Int))%14 = 0 by omega]
    exact tile_white _ (by omega)

end Ruliology.CellularAutomata.Rule30PrescribedDiagonals
