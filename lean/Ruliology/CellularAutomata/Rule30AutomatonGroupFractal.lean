module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# The Rule 30 automaton group: wreath recursion, branching, and finite-level action bounds

The signed automaton group `G_30 = ⟨a, b, c⟩` acting on the infinite binary tree `{0, 1}^*`
governs the moving west-frame diagonals of any Rule 30 evolution `Rule30Realization.evol`:

* **Physical bridge (`evol_west_diagonal_eq_act`):** For every initial configuration `x : Int → Bool`,
  column `j : Int`, time `t : Nat`, and depth `n : Nat`, the moving diagonal
  `westDiag x j t n = [evol x t (j + t), ..., evol x t (j + t - (n - 1))]` evolves from `t` to
  `t + 1` by the generator `genOfPair (evol x t (j + t + 1)) (evol x t (j + t + 2)) ∈ {a, b, c}`.
* **Signed group action and level parity (`act_append`, `signed_inverse`, `parity_append`,
  `group_alternating`, `level_two`):** Every signed word acts invertibly on every finite prefix,
  has even level-`k` swap parity for every `k ≥ 3`, and has level-`2` parity equal to word-length
  parity.
* **Wreath recursion, self-replication, and branching (`basic_wreath`,
  `branching_witnesses`, `self_replication`, `normal_product`):** Every signed word is the
  `0`-section of a word fixing the first level (`proj_0(Stab(1)) ⊇ G_30`), and the normal closure
  `Normal` of `z2` and `v` contains `Normal × Normal` acting on the two subtrees (`M × M ≤ M`).
  Whether `Normal` has finite index, as a regular branch structure would need, is not addressed.
* **Pure and addressed bit-flip towers (`initial_flips`, `pure_flip_tower`,
  `addressed_flip_tower`, `exact_ab_flip`, `released_in_ab`):** Every pure bit flip at depth `≥ 2`
  and every addressed flip `addressedFlip path (n + 2)` lies in `Normal`, and an explicit 52-letter
  signed `{a, b}` word realizes the exact bit-6 flip on the zero 4-bit cylinder at every depth.
* **Portrait parity cocycle and finite-level action bounds (`quartet`, `kernel_quartet`,
  `level_action_bound`, `fixed_parity_action_bound`):** Every depth-2 portrait quartet shares
  the global parity `parity 2 w`, so `2 ^ (3 * 2 ^ n + 1)` words cover every action of `G_30` on
  bit strings of length `≤ n + 2`, for every `n : Nat`, and `2 ^ (3 * 2 ^ n)` words do so at fixed
  level-2 parity. By the formula expressing the Hausdorff dimension of a closed subgroup of the
  tree's automorphism group as a lower limit of level-count ratios, this gives
  `dim_H(closure(G_30)) ≤ 3/4`; that consequence is not formalized here.
* **Kernel propagation and level-action accumulation (`lower_step`, `lower_propagation`,
  `accumulate`, `normal_from_anchor`):** Any certified level-`n` kernel family of size `c` in
  `Normal` propagates to `c ^ (2 ^ d)` distinct kernel actions at level `n + d` and accumulates
  to `2 ^ (m * (2 ^ d - 1))` distinct actions across levels. No anchor family is constructed
  here, so these statements apply to any supplied `LowerFamily`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30AutomatonGroupFractal

open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Realization (evol)

/-! ## Section 1: Signed Automaton Group `G_30` and Physical Rule 30 Bridge -/

/-- The three Rule 30 automaton-group generators `a, b, c` and their inverses `ai, bi, ci`.
Words act right-to-left. -/
inductive State
  | a | b | c | ai | bi | ci
  deriving DecidableEq

open State

/-- Formal inverse of a generator letter. -/
def inverse : State → State
  | a => ai | ai => a
  | b => bi | bi => b
  | c => ci | ci => c

/-- Root swap bit of a generator letter. -/
def swaps : State → Bool
  | a | ai => false
  | _ => true

/-- Section (subtree restriction) of a generator letter on input bit `d`. -/
def descend : State → Bool → State
  | a, false | b, false => a
  | c, false => b
  | a, true | b, true | c, true => c
  | ai, false | bi, true => ai
  | ci, true => bi
  | ai, true | bi, false | ci, false => ci

/-- Root output bit of a signed word on input bit `d`. -/
def output : List State → Bool → Bool
  | [], d => d
  | s :: word, d => output word d ^^ swaps s

/-- Subtree section of a signed word on input bit `d`. -/
def below : List State → Bool → List State
  | [], _ => []
  | s :: word, d => descend s (output word d) :: below word d

/-- Exact action of a signed word on a low-to-high finite bit string. -/
def act (word : List State) : List Bool → List Bool
  | [] => []
  | d :: rest => output word d :: act (below word d) rest

/-- Select the Rule 30 generator `a, b, c` corresponding to the eastern pair `(cBit, rBit)`. -/
def genOfPair (cBit rBit : Bool) : State :=
  if cBit then c else if rBit then b else a

/-- Moving west-frame diagonal of length `n` at `(j, t)`:
`[evol x t (j + t), evol x t (j + t - 1), ..., evol x t (j + t - (n - 1))]`. -/
def westDiag (x : Int → Bool) (j : Int) (t : Nat) : Nat → List Bool
  | 0 => []
  | n + 1 => evol x t (j + (t : Int)) :: westDiag x (j - 1) t n

private theorem westDiag_step_aux (x : Int → Bool) (t : Nat) :
    ∀ (n : Nat) (j : Int),
      westDiag x j (t + 1) n =
        act [genOfPair (evol x t (j + (t : Int) + 1)) (evol x t (j + (t : Int) + 2))]
          (westDiag x j t n)
  | 0, _ => rfl
  | n + 1, j => by
    simp only [westDiag, act, output, below]
    have hhead : evol x (t + 1) (j + ((t + 1 : Nat) : Int)) =
        (evol x t (j + (t : Int)) ^^
          swaps (genOfPair (evol x t (j + (t : Int) + 1)) (evol x t (j + (t : Int) + 2)))) := by
      have hp : j + ((t + 1 : Nat) : Int) = j + (t : Int) + 1 := by omega
      rw [hp]
      change rule (evol x t (j + (t : Int) + 1 - 1)) (evol x t (j + (t : Int) + 1))
          (evol x t (j + (t : Int) + 1 + 1)) = _
      have h1 : j + (t : Int) + 1 - 1 = j + (t : Int) := by omega
      have h2 : j + (t : Int) + 1 + 1 = j + (t : Int) + 2 := by omega
      rw [h1, h2]
      cases evol x t (j + (t : Int) + 1) <;> cases evol x t (j + (t : Int) + 2) <;>
        cases evol x t (j + (t : Int)) <;> rfl
    have hdesc : descend (genOfPair (evol x t (j + (t : Int) + 1)) (evol x t (j + (t : Int) + 2)))
        (evol x t (j + (t : Int))) =
        genOfPair (evol x t (j - 1 + (t : Int) + 1)) (evol x t (j - 1 + (t : Int) + 2)) := by
      have ha : j - 1 + (t : Int) + 1 = j + (t : Int) := by omega
      have hb : j - 1 + (t : Int) + 2 = j + (t : Int) + 1 := by omega
      rw [ha, hb]
      cases evol x t (j + (t : Int) + 1) <;> cases evol x t (j + (t : Int) + 2) <;>
        cases evol x t (j + (t : Int)) <;> rfl
    rw [hhead, hdesc, westDiag_step_aux x t n (j - 1)]

/-- **Physical Rule 30 bridge:** For every initial configuration `x : Int → Bool`, column `j : Int`,
time `t : Nat`, and depth `n : Nat`, one Rule 30 step on the moving west-frame diagonal equals the
automaton-group action of `genOfPair (evol x t (j + t + 1)) (evol x t (j + t + 2))`. -/
theorem evol_west_diagonal_eq_act (x : Int → Bool) (j : Int) (t n : Nat) :
    westDiag x j (t + 1) n =
      act [genOfPair (evol x t (j + (t : Int) + 1)) (evol x t (j + (t : Int) + 2))]
        (westDiag x j t n) :=
  westDiag_step_aux x t n j

theorem output_append (u v : List State) (d : Bool) :
    output (u ++ v) d = output u (output v d) := by
  induction u with
  | nil => rfl
  | cons s u ih => simp only [List.cons_append, output, ih]

theorem below_append (u v : List State) (d : Bool) :
    below (u ++ v) d = below u (output v d) ++ below v d := by
  induction u with
  | nil => rfl
  | cons s u ih => simp only [List.cons_append, below, ih, output_append]

theorem output_true (w : List State) : output w true = !(output w false) := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    simp only [output, ih]
    cases output w false <;> cases swaps s <;> rfl

/-- Composition of signed words matches functional composition of their tree actions. -/
theorem act_append (u v : List State) (x : List Bool) : act (u ++ v) x = act u (act v x) := by
  induction x generalizing u v with
  | nil => rfl
  | cons d x ih => simp only [act, output_append, below_append, ih]

private theorem inverse_head (s : State) (d : Bool) : output [inverse s, s] d = d := by
  cases s <;> cases d <;> rfl

private theorem inverse_below (s : State) (d : Bool) :
    below [inverse s, s] d = [inverse (descend s d), descend s d] := by
  cases s <;> cases d <;> rfl

/-- Every signed generator acts as a true inverse on all finite bit strings. -/
theorem signed_inverse (s : State) (x : List Bool) : act [inverse s] (act [s] x) = x := by
  have pair (s : State) (x : List Bool) : act [inverse s, s] x = x := by
    induction x generalizing s with
    | nil => rfl
    | cons d x ih => rw [act, inverse_head, inverse_below, ih]
  exact (act_append [inverse s] [s] x).symm.trans (pair s x)

/-! ## Section 2: Level-Swap Parity and the Alternating Theorem -/

/-- XOR parity of all portrait swaps of `w` at level `k`. -/
def parity : Nat → List State → Bool
  | 0, w => output w false
  | k + 1, w => parity k (below w false) ^^ parity k (below w true)

private theorem xor_shuffle (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Level-`k` swap parity is a group character under word concatenation. -/
theorem parity_append (k : Nat) (u v : List State) :
    parity k (u ++ v) = (parity k u ^^ parity k v) := by
  induction k generalizing u v with
  | zero =>
    rw [parity, parity, parity, output_append]
    cases h : output v false with
    | false => exact (Bool.xor_false _).symm
    | true => rw [output_true]; cases output u false <;> rfl
  | succ k ih =>
    rw [parity, parity, parity, below_append, below_append, ih, ih, xor_shuffle]
    cases h : output v false with
    | false => rw [output_true, h]; rfl
    | true =>
      rw [output_true, h]
      simp only [Bool.not_true]
      cases parity k (below u false) <;> cases parity k (below u true) <;> rfl

/-- Boolean `k`-cube XOR sum of `f`. -/
def cubeXor : Nat → (List Bool → Bool) → Bool
  | 0, f => f []
  | k + 1, f => cubeXor k (fun x => f (false :: x)) ^^ cubeXor k (fun x => f (true :: x))

theorem parity_truth_table (k : Nat) (w : List State) :
    parity k w = cubeXor k (fun x => (act w (x ++ [false]))[k]?.getD false) := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    simp only [parity, cubeXor, ih, List.cons_append, act, List.getElem?_cons_succ]

private theorem parity_nil (k : Nat) : parity k [] = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (parity k [] ^^ parity k []) = false
    rw [ih]; rfl

private theorem parity_single (k : Nat) (h : 3 ≤ k) (s : State) : parity k [s] = false := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  clear h
  induction j generalizing s with
  | zero => cases s <;> decide
  | succ j ih =>
    change (parity (j + 3) [descend s false] ^^ parity (j + 3) [descend s true]) = false
    rw [ih, ih]; rfl

/-- **Alternating theorem:** Every signed word in `G_30` has even swap parity at every level `k ≥ 3`. -/
theorem group_alternating (k : Nat) (h : 3 ≤ k) (w : List State) : parity k w = false := by
  induction w with
  | nil => exact parity_nil _
  | cons s w ih =>
    change parity k ([s] ++ w) = false
    rw [parity_append, parity_single k h, ih]; rfl

/-- At level `2`, all six signed letters have odd parity, so `parity 2 w = decide (w.length % 2 = 1)`. -/
theorem level_two (w : List State) : parity 2 w = decide (w.length % 2 = 1) := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    have h : parity 2 [s] = true := by cases s <;> decide
    change parity 2 ([s] ++ w) = decide ((w.length + 1) % 2 = 1)
    rw [parity_append, h, ih]
    by_cases p : w.length % 2 = 1
    · simp [p, show (w.length + 1) % 2 ≠ 1 by omega]
    · simp [p, show (w.length + 1) % 2 = 1 by omega]

/-! ## Section 3: Wreath Recursion, Self-Replication, and Branching -/

/-- Equality of tree actions across all finite bit strings. -/
def SameAct (u v : List State) : Prop := ∀ x, act u x = act v x

/-- Formal word inverse. -/
def undo : List State → List State
  | [] => []
  | g :: gs => undo gs ++ [inverse g]

private theorem inverse_inverse (s : State) : inverse (inverse s) = s := by cases s <;> rfl

theorem undo_append (u v : List State) : undo (u ++ v) = undo v ++ undo u := by
  induction u with
  | nil => simp [undo]
  | cons g gs ih => simp only [List.cons_append, undo, ih, List.append_assoc]

theorem undo_involutive (u : List State) : undo (undo u) = u := by
  induction u with
  | nil => rfl
  | cons g gs ih => simp only [undo, undo_append, List.nil_append, inverse_inverse, ih, List.cons_append]

theorem act_nil (x : List Bool) : act [] x = x := by
  induction x with
  | nil => rfl
  | cons d ds ih => exact congrArg (d :: ·) ih

theorem undo_left (u : List State) (x : List Bool) : act (undo u) (act u x) = x := by
  induction u with
  | nil => simp only [undo, act_nil]
  | cons g gs ih =>
    change act (undo gs ++ [inverse g]) (act ([g] ++ gs) x) = x
    rw [act_append, act_append, signed_inverse, ih]

theorem undo_right (u : List State) (x : List Bool) : act u (act (undo u) x) = x := by
  simpa only [undo_involutive] using undo_left (undo u) x

/-- Free-group adjacent-inverse cancellation. -/
def pushReduce (s : State) : List State → List State
  | [] => [s]
  | t :: ts => if t = inverse s then ts else s :: t :: ts

/-- Free reduction of a signed word. -/
def reduceWord : List State → List State
  | [] => []
  | s :: ss => pushReduce s (reduceWord ss)

private theorem push_act (s : State) (w : List State) (x : List Bool) :
    act (pushReduce s w) x = act (s :: w) x := by
  cases w with
  | nil => rfl
  | cons t ts =>
    by_cases cancel : t = inverse s
    · subst t
      rw [pushReduce, ite_eq_left rfl]
      change act ts x = act ([s] ++ ([inverse s] ++ ts)) x
      rw [act_append, act_append]
      have inv := signed_inverse (inverse s) (act ts x)
      rw [inverse_inverse] at inv
      exact inv.symm
    · rw [pushReduce, ite_eq_right cancel]

theorem reduced_action (w : List State) (x : List Bool) :
    act (reduceWord w) x = act w x := by
  induction w with
  | nil => rfl
  | cons s ss ih =>
    rw [reduceWord, push_act]
    change act ([s] ++ reduceWord ss) x = act ([s] ++ ss) x
    rw [act_append, act_append, ih]

/-- Exact wreath-product relation `w = σ^swap (l, r)` on the infinite binary tree. -/
def Wreath (w : List State) (swap : Bool) (l r : List State) : Prop :=
  ∀ d x, act w (d :: x) = (d ^^ swap) :: act (if d then r else l) x

/-- Group conjugation `u v u⁻¹`. -/
def conjugate (u v : List State) : List State := u ++ v ++ undo u

/-- Group commutator `u⁻¹ v⁻¹ u v`. -/
def commutator (u v : List State) : List State := undo u ++ undo v ++ u ++ v

def sigma : List State := [b, ai]
def s1 : List State := [c, bi]
def s1left : List State := conjugate sigma s1
def z1 : List State := commutator s1 sigma
def z2 : List State := commutator (conjugate [a] sigma) sigma
def vSeedWord : List State := commutator (conjugate [a] z1) sigma
def rightV : List State := conjugate [b] z2 ++ conjugate [c] z2
def leftV : List State := conjugate sigma rightV
def leftZ : List State := commutator vSeedWord s1left
def rightZ : List State := commutator vSeedWord s1

private def identities : List (List State) :=
  [[],
   [a, bi, a, bi],
   [a, ci, a, ci, a, ci, b, ai, c, bi],
   [c, ai, b, ai, c, bi],
   [b, ai, b, ai],
   [c, c, ai, c, ai, c, ai, c, ai, ci],
   [a, a, ci, a, ci, ai, b, a, ci, a, ci, bi, a, bi, a, a, ci, b, ai, c, bi, ai, b, b, ci, a, bi, c, ai, ai],
   [c, b, ai, b, ai, ci],
   [b, b, ai, b, ai, bi],
   [c, a, bi, ci, a, a, bi, a, bi, ai, c, a, bi, ci],
   [c, b, ai, ci, a, b, ai, bi, a, a, bi, ai, c, a, bi, ci, a, a, bi, ai, b, b, ai, ai],
   [c, bi, c, ai, c, ai, c, bi, c, ai, c, ai],
   [b, ci, a, ci, a, ci, b, ci, a, ci, a, ci],
   [b, ai, b, ai, b, ai, b, ai],
   [a, bi, a, bi, a, bi, a, bi],
   [a, a, bi, ai, c, a, bi, ci, a, bi, c, b, ai, ci, b, b, ai, ai],
   [a, ci, b, ci, b, ai],
   [c, ai, c, bi, c, bi, a, ci]]

private def identityEdge (w : List State) : Bool :=
  !(output w false) && identities.contains (reduceWord (below w false)) &&
    identities.contains (reduceWord (below w true))

private theorem closed_identities : identities.all identityEdge = true := by decide +kernel

private theorem certificate_identity (w : List State) (inCert : w ∈ identities) (x : List Bool) :
    act w x = x := by
  induction x generalizing w with
  | nil => rfl
  | cons d xs ih =>
    have edge := List.all_eq_true.mp closed_identities w inCert
    simp only [identityEdge, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at edge
    have out : output w d = d := by
      cases d
      · exact edge.1.1
      · rw [output_true, edge.1.1]; rfl
    have step : reduceWord (below w d) ∈ identities := by
      cases d
      · exact edge.1.2
      · exact edge.2
    have tail := ih _ step
    rw [reduced_action] at tail
    change output w d :: act (below w d) xs = d :: xs
    rw [out, tail]

private def checkedWreath (w : List State) (swap : Bool) (l r : List State) : Bool :=
  (output w false == swap) && identities.contains (reduceWord (below w false ++ undo l)) &&
    identities.contains (reduceWord (below w true ++ undo r))

private theorem wreath_sound {w : List State} {swap : Bool} {l r : List State}
    (ok : checkedWreath w swap l r = true) : Wreath w swap l r := by
  simp only [checkedWreath, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at ok
  intro d x
  have out : output w d = (d ^^ swap) := by
    cases d
    · rw [ok.1.1]; cases swap <;> rfl
    · rw [output_true, ok.1.1]; cases swap <;> rfl
  have found : reduceWord (below w d ++ undo (if d then r else l)) ∈ identities := by
    cases d
    · exact ok.1.2
    · exact ok.2
  have tail := certificate_identity _ found (act (if d then r else l) x)
  rw [reduced_action, act_append, undo_left] at tail
  change output w d :: act (below w d) x = _
  rw [out, tail]

/-- Root flip `sigma` and elementary two-level bit flips `s1`, `s1left`, `z1`, `z2` as exact
infinite-tree wreath actions. -/
theorem basic_wreath :
    Wreath sigma true [] [] ∧ Wreath s1 false [] sigma ∧
    Wreath s1left false sigma [] ∧ Wreath z1 false sigma sigma ∧
    Wreath z2 false z1 z1 :=
  ⟨wreath_sound (by decide +kernel), wreath_sound (by decide +kernel),
   wreath_sound (by decide +kernel), wreath_sound (by decide +kernel),
   wreath_sound (by decide +kernel)⟩

/-- Left and right subtree embeddings of `z2` and `vSeedWord` at all depths. -/
theorem branching_witnesses :
    Wreath rightV false [] vSeedWord ∧ Wreath leftV false vSeedWord [] ∧
    Wreath leftZ false z2 [] ∧ Wreath rightZ false [] z2 :=
  ⟨wreath_sound (by decide +kernel), wreath_sound (by decide +kernel),
   wreath_sound (by decide +kernel), wreath_sound (by decide +kernel)⟩

private theorem fixed_mul {u l r w p q : List State}
    (hu : Wreath u false l r) (hw : Wreath w false p q) :
    Wreath (u ++ w) false (l ++ p) (r ++ q) := by
  intro d x
  rw [act_append, hw]
  simp only [Bool.xor_false]
  rw [hu]
  cases d <;> simp [act_append]

private theorem fixed_inverse {u l r : List State} (h : Wreath u false l r) :
    Wreath (undo u) false (undo l) (undo r) := by
  intro d x
  let branch := if d then r else l
  have same : act u (d :: act (undo branch) x) = d :: x := by
    rw [h]
    change (d ^^ false) :: act branch (act (undo branch) x) = _
    rw [undo_right, Bool.xor_false]
  have reverse := congrArg (act (undo u)) same
  rw [undo_left] at reverse
  cases d <;> exact reverse.symm

private theorem fixed_conj {u l r w p q : List State}
    (hu : Wreath u false l r) (hw : Wreath w false p q) :
    Wreath (conjugate u w) false (conjugate l p) (conjugate r q) := by
  simpa only [conjugate, List.append_assoc] using fixed_mul hu (fixed_mul hw (fixed_inverse hu))

private theorem change_branches {u l r p q : List State}
    (h : Wreath u false l r) (e : SameAct l p) (f : SameAct r q) :
    Wreath u false p q := by
  intro d x
  rw [h]
  cases d
  · exact congrArg (false :: ·) (e x)
  · exact congrArg (true :: ·) (f x)

private theorem no_op_conj (w : List State) : SameAct (conjugate w []) [] := by
  intro x
  simp only [conjugate, List.append_nil, act_append, undo_right, act_nil]

private theorem left_a : Wreath [a] false [a] [c] := by
  intro d x; cases d <;> rfl

private theorem sigma_action (d : Bool) (x : List Bool) :
    act sigma (d :: x) = (!d) :: x := by
  have h := basic_wreath.1 d x
  cases d <;> simpa [act_nil] using h

private theorem sigma_inverse_action (d : Bool) (x : List Bool) :
    act (undo sigma) (d :: x) = (!d) :: x := by
  have h := undo_left sigma ((!d) :: x)
  rw [sigma_action, Bool.not_not] at h
  exact h

private theorem left_b : Wreath (sigma ++ [c]) false [b] [c] := by
  intro d x
  rw [act_append]
  cases d
  · change act sigma (true :: act [b] x) = _; rw [sigma_action]; rfl
  · change act sigma (false :: act [c] x) = _; rw [sigma_action]; rfl

private theorem left_c : Wreath ([c] ++ sigma) false [c] [b] := by
  intro d x
  rw [act_append, sigma_action]
  cases d <;> rfl

/-- Left-projection lift of each generator letter into `Stab(1)`. -/
def liftLetter : State → List State
  | a => [a]
  | b => sigma ++ [c]
  | c => [c] ++ sigma
  | ai => undo [a]
  | bi => undo (sigma ++ [c])
  | ci => undo ([c] ++ sigma)

/-- Companion right-subtree projection of `liftLetter`. -/
def spillLetter : State → List State
  | a | b => [c]
  | c => [b]
  | ai | bi => [ci]
  | ci => [bi]

private theorem letter_lift (s : State) : Wreath (liftLetter s) false [s] (spillLetter s) := by
  cases s
  · exact left_a
  · exact left_b
  · exact left_c
  · exact fixed_inverse left_a
  · exact fixed_inverse left_b
  · exact fixed_inverse left_c

/-- **Self-replication (`proj_0(Stab(1)) ⊇ G_30`):** Every signed word `w` is the exact
left-subtree section of the root-fixing word `w.flatMap liftLetter`. -/
theorem self_replication (w : List State) :
    Wreath (w.flatMap liftLetter) false w (w.flatMap spillLetter) := by
  induction w with
  | nil => intro d x; simp [act_nil]
  | cons s w ih => exact fixed_mul (letter_lift s) ih

/-- Normal closure `M = ⟨z2, vSeedWord⟩^{G_30}` taken up to equality of tree actions. -/
inductive Normal : List State → Prop
  | unit : Normal []
  | zSeed : Normal z2
  | vSeed : Normal vSeedWord
  | mul : Normal u → Normal w → Normal (u ++ w)
  | inv : Normal u → Normal (undo u)
  | conjugate : ∀ g, Normal u → Normal (conjugate g u)
  | equal : Normal u → SameAct u w → Normal w

private theorem normal_leftV : Normal leftV :=
  Normal.conjugate sigma
    (Normal.mul (Normal.conjugate [b] Normal.zSeed) (Normal.conjugate [c] Normal.zSeed))

private theorem normal_leftZ : Normal leftZ := by
  have h := Normal.mul (Normal.inv Normal.vSeed) (Normal.conjugate (undo s1left) Normal.vSeed)
  simpa only [leftZ, commutator, conjugate, undo_involutive, List.append_assoc] using h

private theorem left_embedding {w : List State} (h : Normal w) :
    ∃ u, Normal u ∧ Wreath u false w [] := by
  induction h with
  | unit => exact ⟨[], Normal.unit, self_replication []⟩
  | zSeed => exact ⟨leftZ, normal_leftZ, branching_witnesses.2.2.1⟩
  | vSeed => exact ⟨leftV, normal_leftV, branching_witnesses.2.1⟩
  | mul _ _ ia ib =>
    obtain ⟨u, inU, leftU⟩ := ia
    obtain ⟨v, inV, leftV⟩ := ib
    exact ⟨u ++ v, Normal.mul inU inV, fixed_mul leftU leftV⟩
  | inv _ ih =>
    obtain ⟨u, inU, leftU⟩ := ih
    exact ⟨undo u, Normal.inv inU, fixed_inverse leftU⟩
  | conjugate g _ ih =>
    obtain ⟨u, inU, leftU⟩ := ih
    let s := g.flatMap liftLetter
    exact ⟨conjugate s u, Normal.conjugate s inU,
      change_branches (fixed_conj (self_replication g) leftU) (fun _ => rfl) (no_op_conj _)⟩
  | equal _ eq ih =>
    obtain ⟨u, inU, leftU⟩ := ih
    exact ⟨u, inU, change_branches leftU eq (fun _ => rfl)⟩

private theorem mirror {u w : List State} (h : Wreath u false w []) :
    Wreath (conjugate sigma u) false [] w := by
  intro d x
  simp only [conjugate, act_append, sigma_inverse_action]
  rw [h, Bool.xor_false, sigma_action, Bool.not_not]
  cases d <;> rfl

/-- **Branching (`M × M ≤ M`):** For any two elements `u, w ∈ Normal`, there exists
`g ∈ Normal` acting simultaneously as `u` on the `0`-subtree and `w` on the `1`-subtree. -/
theorem normal_product {u w : List State} (hU : Normal u) (hW : Normal w) :
    ∃ g, Normal g ∧ Wreath g false u w := by
  obtain ⟨l, inL, liftL⟩ := left_embedding hU
  obtain ⟨r, inR, liftR⟩ := left_embedding hW
  refine ⟨l ++ conjugate sigma r, Normal.mul inL (Normal.conjugate sigma inR), ?_⟩
  simpa only [List.append_nil, List.nil_append] using fixed_mul liftL (mirror liftR)

/-! ## Section 4: Pure and Addressed Bit-Flip Towers & 52-Letter Cylinder Flip -/

/-- Flip the bit at low-to-high position `i` (fixing shorter strings). -/
def flipBit : Nat → List Bool → List Bool
  | 0, d :: ds => (!d) :: ds
  | i + 1, d :: ds => d :: flipBit i ds
  | _, [] => []

/-- Restrict `flipBit i` to bit strings beginning with prefix `path`. -/
def addressedFlip : List Bool → Nat → List Bool → List Bool
  | [], i, x => flipBit i x
  | _, _, [] => []
  | p :: ps, i, d :: ds => d :: (if d = p then addressedFlip ps i ds else ds)

private theorem flip_succ (u w : List State) (i : Nat)
    (branch : Wreath u false w w) (flip : ∀ x, act w x = flipBit i x) :
    ∀ x, act u x = flipBit (i + 1) x := by
  intro x
  cases x with
  | nil => rfl
  | cons d ds =>
    rw [branch, Bool.xor_false]
    cases d
    · exact congrArg (false :: ·) (flip ds)
    · exact congrArg (true :: ·) (flip ds)

/-- The first three pure bit flips are realized by `sigma`, `z1`, and `z2`. -/
theorem initial_flips :
    (∀ x, act sigma x = flipBit 0 x) ∧
    (∀ x, act z1 x = flipBit 1 x) ∧
    (∀ x, act z2 x = flipBit 2 x) := by
  have low (x : List Bool) : act sigma x = flipBit 0 x := by
    cases x
    · rfl
    · exact sigma_action _ _
  have mid := flip_succ _ _ 0 basic_wreath.2.2.2.1 low
  exact ⟨low, mid, flip_succ _ _ 1 basic_wreath.2.2.2.2 mid⟩

/-- **Infinite pure bit-flip tower:** Every pure bit flip at position `n + 2` belongs to `Normal`. -/
theorem pure_flip_tower (n : Nat) :
    ∃ w, Normal w ∧ ∀ x, act w x = flipBit (n + 2) x := by
  induction n with
  | zero => exact ⟨z2, Normal.zSeed, initial_flips.2.2⟩
  | succ n ih =>
    obtain ⟨w, inM, flip⟩ := ih
    obtain ⟨u, alsoInM, branch⟩ := normal_product inM inM
    exact ⟨u, alsoInM, flip_succ _ _ (n + 2) branch flip⟩

/-- **Addressed bit-flip tower:** Every cylinder-supported flip `addressedFlip path (n + 2)`
belongs to `Normal`. -/
theorem addressed_flip_tower (path : List Bool) (n : Nat) :
    ∃ w, Normal w ∧ ∀ x, act w x = addressedFlip path (n + 2) x := by
  induction path with
  | nil => exact pure_flip_tower n
  | cons d ds ih =>
    obtain ⟨w, inM, flip⟩ := ih
    cases d
    · obtain ⟨u, liftM, branch⟩ := normal_product inM Normal.unit
      refine ⟨u, liftM, ?_⟩
      intro x
      cases x with
      | nil => rfl
      | cons b tail =>
        rw [branch, Bool.xor_false]
        cases b <;> simp [addressedFlip, flip, act_nil]
    · obtain ⟨u, liftM, branch⟩ := normal_product Normal.unit inM
      refine ⟨u, liftM, ?_⟩
      intro x
      cases x with
      | nil => rfl
      | cons b tail =>
        rw [branch, Bool.xor_false]
        cases b <;> simp [addressedFlip, flip, act_nil]

def parseLetter (s : Char) : State :=
  match s with
  | 'a' => a | 'b' => b | 'c' => c | 'A' => ai | 'B' => bi | _ => ci

/-- Explicit 52-letter signed `{a, b}` word realizing the bit-6 flip on the zero 4-bit cylinder. -/
def wordAB52 : List State :=
  "aaaBABaabAAAbaaaBABaabAAAbABaaaBAAbabABaaaBAAbabAAAA".toList.map parseLetter

private def ab52Rows : List (Nat × List State) :=
  [(7, "aaaBABaabAAAbaaaBABaabAAAbABaaaBAAbabABaaaBAAbabAAAA"),
   (6, "aaCCaaCCaaaCCaaCCAccAAccAccAAccAAA"), (0, "ccAAccAAcccAAccAACaaCCaaCaaCCaaCCC"),
   (5, "aaBCaaBCaaaBCaaBCAcbAAcbAcbAAcbAAA"), (0, "cBcBccBcBCbCbbCbCC"),
   (0, "cbAAcbAAcbCbCCaaBCaaBcBcBC"), (0, "bCbCbcbAAcbAABcBcaaBCaaBCB"),
   (4, "aCaCaaCaCAcAccAcAA"), (0, ""), (0, "cAcAcaBaBCaCabAbAC"),
   (0, "aBaBacAcAAbAbaCaCA"), (3, "aBaaBAbbAA"), (0, "aBcaBCbAcbAC"),
   (2, "cAcA"), (2, "aCaC"), (0, "bCbC"), (0, "cBcB"), (1, "bA"), (1, "aB"), (0, "aBaB"), (0, "bAbA")].map
      (fun (r, w) => (r, w.toList.map parseLetter))

private def ab52Next (r : Nat) (d : Bool) : Nat := if decide (3 < r) && d then 0 else r - 1
private def ab52Emitted (r : Nat) (d : Bool) : Bool := d ^^ decide (r = 1)

private def ab52Target (r : Nat) : List Bool → List Bool
  | [] => []
  | d :: xs => ab52Emitted r d :: ab52Target (ab52Next r d) xs

private def ab52Edge (row : Nat × List State) (d : Bool) : Bool :=
  (output row.2 d == ab52Emitted row.1 d) && ab52Rows.contains (ab52Next row.1 d, reduceWord (below row.2 d))

private theorem ab52_finite_check :
    ab52Rows.all (fun row => ab52Edge row false && ab52Edge row true) = true := by
  decide +kernel

private theorem ab52_all_depth (x : List Bool) (r : Nat) (w : List State) (hit : (r, w) ∈ ab52Rows) :
    act w x = ab52Target r x := by
  induction x generalizing r w with
  | nil => rfl
  | cons d x ih =>
    have both := List.all_eq_true.mp ab52_finite_check (r, w) hit
    simp only [Bool.and_eq_true] at both
    have good : ab52Edge (r, w) d = true := by cases d; exact both.1; exact both.2
    simp only [ab52Edge, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at good
    rw [act, ab52Target, good.1, ← reduced_action]
    exact congrArg (ab52Emitted r d :: ·) (ih _ _ good.2)

private theorem ab52_zero_fixed (x : List Bool) : ab52Target 0 x = x := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [ab52Target, ab52Emitted, ab52Next, ih]

private theorem ab52_plain_three (x : List Bool) : ab52Target 3 x = flipBit 2 x := by
  cases x with
  | nil => rfl
  | cons b x =>
    cases x with
    | nil => simp [ab52Target, ab52Emitted, flipBit]
    | cons d x =>
      cases x with
      | nil => simp [ab52Target, ab52Emitted, ab52Next, flipBit]
      | cons e x => simp [ab52Target, ab52Emitted, ab52Next, flipBit, ab52_zero_fixed]

private theorem ab52_target_address (k : Nat) (x : List Bool) :
    ab52Target (k + 3) x = addressedFlip (List.replicate k false) 2 x := by
  induction k generalizing x with
  | zero => exact ab52_plain_three x
  | succ k ih =>
    cases x with
    | nil => rfl
    | cons d ds =>
      have more : 3 < k + 1 + 3 := by omega
      have different : k + 1 + 3 ≠ 1 := by omega
      cases d
      · simp [ab52Target, ab52Emitted, ab52Next, more, different, List.replicate_succ, addressedFlip,
          show k + 1 + 3 - 1 = k + 3 by omega, ih]
      · simp [ab52Target, ab52Emitted, ab52Next, more, different, List.replicate_succ, addressedFlip,
          ab52_zero_fixed]

/-- **Exact 52-letter addressed cylinder flip:** `wordAB52` acts as the pure bit-6 flip on the
all-zero 4-bit cylinder at every depth of the binary tree. -/
theorem exact_ab_flip (x : List Bool) :
    act wordAB52 x = addressedFlip [false, false, false, false] 2 x := by
  have start : (7, wordAB52) ∈ ab52Rows := by decide +kernel
  exact (ab52_all_depth x 7 wordAB52 start).trans (ab52_target_address 4 x)

/-- `wordAB52` has length 52 and uses only the signed `{a, b}` alphabet. -/
theorem released_in_ab :
    wordAB52.length = 52 ∧ ∀ s ∈ wordAB52, s = a ∨ s = b ∨ s = ai ∨ s = bi := by
  decide +kernel

/-! ## Section 5: 4-Tuple Portrait Parity Cocycle & Finite-Level Action Bounds -/

/-- Section of `w` at vertex `address`. -/
def subword (w : List State) : List Bool → List State
  | [] => w
  | d :: bs => subword (below w d) bs

/-- Portrait swap bit of `w` at vertex `address`. -/
def portrait (w : List State) (address : List Bool) : Bool :=
  output (subword w address) false

private theorem below_length (w : List State) (b : Bool) : (below w b).length = w.length := by
  induction w with
  | nil => rfl
  | cons s ws ih => simp only [below, List.length_cons, ih]

private theorem section_length (w : List State) (address : List Bool) :
    (subword w address).length = w.length := by
  induction address generalizing w with
  | nil => rfl
  | cons b bs ih => exact (ih (below w b)).trans (below_length w b)

private theorem section_append (w : List State) (x y : List Bool) :
    subword w (x ++ y) = subword (subword w x) y := by
  induction x generalizing w with
  | nil => rfl
  | cons b bs ih => exact ih (below w b)

private theorem below_parity (w : List State) (d : Bool) :
    parity 2 (below w d) = parity 2 w := by
  rw [level_two, level_two, below_length]

/-- **4-tuple portrait parity cocycle:** The XOR of the four portrait swaps at depth 2 below any
vertex `x` equals the global word parity `parity 2 w`. -/
theorem quartet (w : List State) (x : List Bool) :
    ((portrait w (x ++ [false, false]) ^^ portrait w (x ++ [false, true])) ^^
      (portrait w (x ++ [true, false]) ^^ portrait w (x ++ [true, true]))) = parity 2 w := by
  simp only [portrait, section_append]
  change parity 2 (subword w x) = parity 2 w
  rw [level_two, level_two, section_length]

private theorem fourth_bool (a b c d : Bool) :
    d = (((a ^^ b) ^^ (c ^^ d)) ^^ ((a ^^ b) ^^ c)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Three independent bits of a depth-2 portrait quartet. -/
def freeQuartet (w : List State) : List Bool :=
  [portrait w [false, false], portrait w [false, true], portrait w [true, false]]

/-- Recursive `3 * 2 ^ n`-bit free portrait code at level `n + 2`. -/
def freeLevel : Nat → List State → List Bool
  | 0, w => freeQuartet w
  | n + 1, w => freeLevel n (below w false) ++ freeLevel n (below w true)

private theorem freeLevel_length (n : Nat) (w : List State) :
    (freeLevel n w).length = 3 * 2 ^ n := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [freeLevel, List.length_append, ih, Nat.pow_succ]; omega

private theorem two_bit_agreement {u v : List State}
    (sameParity : parity 2 u = parity 2 v) (sameCode : freeQuartet u = freeQuartet v)
    (x : List Bool) (fit : x.length = 2) : portrait u x = portrait v x := by
  have firstThree : portrait u [false, false] = portrait v [false, false] ∧
      portrait u [false, true] = portrait v [false, true] ∧
      portrait u [true, false] = portrait v [true, false] := by
    simpa only [freeQuartet, List.cons.injEq, and_true] using sameCode
  obtain ⟨a, b, c⟩ := firstThree
  have last (w : List State) : portrait w [true, true] =
      (parity 2 w ^^ ((portrait w [false, false] ^^ portrait w [false, true]) ^^
        portrait w [true, false])) := by
    have law := quartet w []
    simp only [List.nil_append] at law
    rw [← law]
    exact fourth_bool _ _ _ _
  have d : portrait u [true, true] = portrait v [true, true] := by
    rw [last, last, sameParity, a, b, c]
  match x with
  | [] => cases fit
  | [_] => cases fit
  | p :: q :: tail =>
    have empty : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at fit; omega)
    subst tail
    cases p <;> cases q
    · exact a
    · exact b
    · exact c
    · exact d

private theorem freeLevel_agreement (n : Nat) (u v : List State)
    (sameParity : parity 2 u = parity 2 v) (sameCode : freeLevel n u = freeLevel n v)
    (x : List Bool) (fit : x.length = n + 2) : portrait u x = portrait v x := by
  induction n generalizing u v x with
  | zero => exact two_bit_agreement sameParity sameCode x fit
  | succ n ih =>
    have split := List.append_inj sameCode
      ((freeLevel_length n (below u false)).trans (freeLevel_length n (below v false)).symm)
    cases x with
    | nil => simp at fit
    | cons b bs =>
      have shorter : bs.length = n + 2 := by simp only [List.length_cons] at fit; omega
      have descended : parity 2 (below u b) = parity 2 (below v b) :=
        (below_parity u b).trans (sameParity.trans (below_parity v b).symm)
      cases b
      · exact ih _ _ descended split.1 bs shorter
      · exact ih _ _ descended split.2 bs shorter

def portraitBody : Nat → List State → List Bool
  | 0, _ => []
  | n + 1, w => portraitBody n w ++ freeLevel n w

private theorem portraitBody_length (n : Nat) (w : List State) :
    (portraitBody n w).length = 3 * (2 ^ n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [portraitBody, List.length_append, ih, freeLevel_length, Nat.pow_succ]
    have positive : 0 < (2 : Nat) ^ n := Nat.pow_pos (by decide)
    omega

private theorem portraitBody_agreement {n d : Nat} (fit : d < n) {u v : List State}
    (same : portraitBody n u = portraitBody n v) : freeLevel d u = freeLevel d v := by
  induction n with
  | zero => omega
  | succ n ih =>
    have parts := List.append_inj same ((portraitBody_length n u).trans (portraitBody_length n v).symm)
    by_cases final : d = n
    · rw [final]; exact parts.2
    · exact ih (by omega) parts.1

def portraitHeader (w : List State) : List Bool :=
  [portrait w [], portrait w [false], portrait w [true]]

/-- Lossless `3 * 2 ^ n`-bit portrait payload determining `act w` on all strings of length `≤ n + 2`
once `parity 2 w` is fixed. -/
def payload (n : Nat) (w : List State) : List Bool := portraitHeader w ++ portraitBody n w

theorem payload_length (n : Nat) (w : List State) : (payload n w).length = 3 * 2 ^ n := by
  rw [payload, List.length_append, portraitBody_length]
  have positive : 0 < (2 : Nat) ^ n := Nat.pow_pos (by decide)
  change 3 + 3 * (2 ^ n - 1) = 3 * 2 ^ n
  omega

private theorem reconstruction {u v : List State} {x : List Bool}
    (agree : ∀ p : List Bool, p.length < x.length → portrait u p = portrait v p) :
    act u x = act v x := by
  induction x generalizing u v with
  | nil => rfl
  | cons bit rest ih =>
    have head := agree [] (by simp)
    change output u false = output v false at head
    have out : output u bit = output v bit := by
      cases bit
      · exact head
      · rw [output_true, output_true, head]
    simp only [act, out, List.cons.injEq, true_and]
    apply ih
    intro p fit
    exact agree (bit :: p) (by simp only [List.length_cons]; omega)

private theorem payload_portrait {n : Nat} {u v : List State}
    (sameParity : parity 2 u = parity 2 v) (same : payload n u = payload n v)
    (x : List Bool) (fit : x.length < n + 2) : portrait u x = portrait v x := by
  have heads : (portraitHeader u).length = (portraitHeader v).length := rfl
  obtain ⟨head, bod⟩ := List.append_inj same heads
  have small : portrait u [] = portrait v [] ∧ portrait u [false] = portrait v [false] ∧
      portrait u [true] = portrait v [true] := by
    simpa only [portraitHeader, List.cons.injEq, and_true] using head
  by_cases high : 2 ≤ x.length
  · have lv := portraitBody_agreement (d := x.length - 2) (by omega) bod
    exact freeLevel_agreement _ u v sameParity lv x (by omega)
  · match x with
    | [] => exact small.1
    | [d] => cases d; exact small.2.1; exact small.2.2
    | p :: q :: tail => simp at high

theorem payload_action {n : Nat} {u v : List State}
    (sameParity : parity 2 u = parity 2 v) (same : payload n u = payload n v)
    (x : List Bool) (fit : x.length ≤ n + 2) : act u x = act v x := by
  apply reconstruction
  intro p small
  exact payload_portrait sameParity same p (by omega)

/-- Every word fixing level `k ≥ 3` has even parity in every quartet of its swap portrait. -/
theorem kernel_quartet (k : Nat) (large : 3 ≤ k) (w : List State)
    (fixes : ∀ x : List Bool, x.length = k → act w x = x) (p : List Bool) :
    ((portrait w (p ++ [false, false]) ^^ portrait w (p ++ [false, true])) ^^
      (portrait w (p ++ [true, false]) ^^ portrait w (p ++ [true, true]))) = false := by
  have fixesPrefix {j : Nat} (small : j ≤ k) :
      ∀ x : List Bool, x.length = j → act w x = x := by
    intro x size
    have take_action (u : List State) (a b : List Bool) :
        (act u (a ++ b)).take a.length = act u a := by
      induction a generalizing u with
      | nil => rfl
      | cons d tail ih => simp only [List.cons_append, act, List.length_cons, List.take_succ_cons, ih]
    let tail := List.replicate (k - j) false
    have ext : (x ++ tail).length = k := by simp only [tail, List.length_append, List.length_replicate, size]; omega
    have agree := congrArg (List.take x.length) (fixes _ ext)
    rwa [take_action, List.take_left] at agree
  have p2 : parity 2 w = false := by
    rw [parity_truth_table]
    have same (b c : Bool) : act w [b, c, false] = [b, c, false] := fixesPrefix (by omega) _ rfl
    simp only [cubeXor, List.cons_append, List.nil_append, same]
    rfl
  rw [quartet, p2]

private def bitStrings : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (bitStrings n).map (false :: ·) ++ (bitStrings n).map (true :: ·)

private theorem bitStrings_length (n : Nat) : (bitStrings n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [bitStrings, List.length_append, List.length_map, ih, Nat.pow_succ]; omega

private theorem mem_bitStrings (x : List Bool) : x ∈ bitStrings x.length := by
  induction x with
  | nil => exact List.mem_cons_self ..
  | cons b bs ih =>
    cases b
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨bs, ih, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨bs, ih, rfl⟩)

private noncomputable def representative (n : Nat) (code : List Bool) : List State := by
  classical
  exact if h : ∃ u, parity 2 u :: payload n u = code then Classical.choose h else []

private theorem rep_code (n : Nat) (w : List State) :
    let u := representative n (parity 2 w :: payload n w)
    parity 2 u :: payload n u = parity 2 w :: payload n w := by
  classical
  have h : ∃ a, parity 2 a :: payload n a = parity 2 w :: payload n w := ⟨w, rfl⟩
  unfold representative
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- **Finite-level action bound:** A list of `2 ^ (3 * 2 ^ n + 1)` words covers every action of
`G_30` on bit strings of length `≤ n + 2`. Since `(3 * 2 ^ n + 1) / (2 ^ (n + 2) - 1) → 3 / 4`, this
bounds the Hausdorff dimension of the closure by `3 / 4`; the dimension is not formalized here. -/
theorem level_action_bound (n : Nat) :
    ∃ cover : List (List State), cover.length = 2 ^ (3 * 2 ^ n + 1) ∧
      ∀ w : List State, ∃ u ∈ cover, ∀ x : List Bool, x.length ≤ n + 2 → act u x = act w x := by
  refine ⟨(bitStrings (3 * 2 ^ n + 1)).map (representative n),
    by rw [List.length_map, bitStrings_length], ?_⟩
  intro w
  let code := parity 2 w :: payload n w
  have length : code.length = 3 * 2 ^ n + 1 := by simp only [code, List.length_cons, payload_length]
  have hit : code ∈ bitStrings (3 * 2 ^ n + 1) := length ▸ mem_bitStrings code
  have agree := List.cons.inj (rep_code n w)
  exact ⟨representative n code, List.mem_map.mpr ⟨code, hit, rfl⟩, payload_action agree.1 agree.2⟩

/-- At fixed level-2 parity `b`, a cover of size `2 ^ (3 * 2 ^ n)` captures every action on
bit strings of length `≤ n + 2`. -/
theorem fixed_parity_action_bound (n : Nat) (b : Bool) :
    ∃ cover : List (List State), cover.length = 2 ^ (3 * 2 ^ n) ∧
      ∀ w : List State, parity 2 w = b →
        ∃ u ∈ cover, ∀ x : List Bool, x.length ≤ n + 2 → act u x = act w x := by
  refine ⟨(bitStrings (3 * 2 ^ n)).map (fun c => representative n (b :: c)),
    by rw [List.length_map, bitStrings_length], ?_⟩
  intro w even
  let data := payload n w
  have hit : data ∈ bitStrings (3 * 2 ^ n) := payload_length n w ▸ mem_bitStrings data
  have same := rep_code n w
  rw [even] at same
  have agree := List.cons.inj same
  exact ⟨representative n (b :: data), List.mem_map.mpr ⟨data, hit, rfl⟩,
    payload_action (agree.1.trans even.symm) agree.2⟩

/-! ## Section 6: Kernel Propagation and Level-Action Accumulation -/

/-- Level-`n` congruence kernel: words acting trivially on all bit strings of length `≤ n`. -/
def Kernel (n : Nat) (w : List State) : Prop :=
  ∀ x : List Bool, x.length ≤ n → act w x = x

/-- A certified family of `c` elements of `Normal` in `Kernel n` with pairwise distinct actions at level `n + 1`. -/
structure LowerFamily (n c : Nat) where
  word : Fin c → List State
  normal : ∀ a, Normal (word a)
  kernel : ∀ a, Kernel n (word a)
  distinct : ∀ a b, (∀ x : List Bool, x.length ≤ n + 1 → act (word a) x = act (word b) x) → a = b

/-- A family of `c` elements satisfying `P` with pairwise distinct actions on strings of length `≤ n`. -/
structure Actions (P : List State → Prop) (n c : Nat) where
  word : Fin c → List State
  member : ∀ i, P (word i)
  distinct : ∀ i j, (∀ x : List Bool, x.length ≤ n → act (word i) x = act (word j) x) → i = j

/-- A kernel action family of size `c` at level `n` with distinct actions at level `n + 1`. -/
structure KernelActions (P : List State → Prop) (n c : Nat) extends Actions P (n + 1) c where
  fixes : ∀ i, Kernel n (word i)

private def branchLo {c : Nat} (i : Fin (c * c)) (positive : 0 < c) : Fin c :=
  ⟨i.val % c, Nat.mod_lt _ positive⟩

private def branchHi {c : Nat} (i : Fin (c * c)) (positive : 0 < c) : Fin c :=
  ⟨i.val / c, (Nat.div_lt_iff_lt_mul positive).mpr i.isLt⟩

private theorem branches_encode {c : Nat} {i j : Fin (c * c)} (positive : 0 < c)
    (lo : branchLo i positive = branchLo j positive) (hi : branchHi i positive = branchHi j positive) : i = j := by
  apply Fin.ext
  have low : i.val % c = j.val % c := congrArg Fin.val lo
  have high : i.val / c = j.val / c := congrArg Fin.val hi
  calc
    i.val = i.val % c + c * (i.val / c) := (Nat.mod_add_div i.val c).symm
    _ = j.val % c + c * (j.val / c) := by rw [low, high]
    _ = j.val := Nat.mod_add_div j.val c

/-- One branching step squares a level-`n` kernel family in `Normal` to `c * c` distinct actions at level `n + 1`. -/
theorem lower_step (n c : Nat) (positive : 0 < c) (base : LowerFamily n c) :
    Nonempty (LowerFamily (n + 1) (c * c)) := by
  classical
  have existsPair (i : Fin (c * c)) :=
    normal_product (base.normal (branchLo i positive)) (base.normal (branchHi i positive))
  let words := fun i => Classical.choose (existsPair i)
  have branches (i : Fin (c * c)) := Classical.choose_spec (existsPair i)
  refine ⟨⟨words, fun i => (branches i).1, ?_, ?_⟩⟩
  · intro i x fit
    cases x with
    | nil => rfl
    | cons d ds =>
      have small : ds.length ≤ n := by simp only [List.length_cons] at fit; omega
      have br := (branches i).2 d ds
      rw [Bool.xor_false] at br
      cases d
      · change act (words i) (false :: ds) = false :: act (base.word (branchLo i positive)) ds at br
        rw [br, base.kernel _ ds small]
      · change act (words i) (true :: ds) = true :: act (base.word (branchHi i positive)) ds at br
        rw [br, base.kernel _ ds small]
  · intro i j same
    apply branches_encode positive
    · apply base.distinct
      intro x fit
      have matchRoot := same (false :: x) (by simp only [List.length_cons]; omega)
      have first := (branches i).2 false x
      have second := (branches j).2 false x
      change act (words i) (false :: x) = false :: act (base.word (branchLo i positive)) x at first
      change act (words j) (false :: x) = false :: act (base.word (branchLo j positive)) x at second
      rw [first, second] at matchRoot
      exact (List.cons.inj matchRoot).2
    · apply base.distinct
      intro x fit
      have matchRoot := same (true :: x) (by simp only [List.length_cons]; omega)
      have first := (branches i).2 true x
      have second := (branches j).2 true x
      change act (words i) (true :: x) = true :: act (base.word (branchHi i positive)) x at first
      change act (words j) (true :: x) = true :: act (base.word (branchHi j positive)) x at second
      rw [first, second] at matchRoot
      exact (List.cons.inj matchRoot).2

/-- **Kernel propagation:** Any certified level-`n` kernel family of size `c` in `Normal` propagates
to `c ^ (2 ^ d)` distinct kernel actions at every level `n + d`. -/
theorem lower_propagation (n c : Nat) (positive : 0 < c) (base : LowerFamily n c) (d : Nat) :
    Nonempty (LowerFamily (n + d) (c ^ 2 ^ d)) := by
  induction d with
  | zero => simpa only [Nat.add_zero, Nat.pow_zero, Nat.pow_one] using Nonempty.intro base
  | succ d ih =>
    obtain ⟨prior⟩ := ih
    have positive' : 0 < c ^ 2 ^ d := Nat.pow_pos positive
    have next := lower_step (n + d) (c ^ 2 ^ d) positive' prior
    simpa only [Nat.add_assoc, Nat.pow_succ, show (2 : Nat) ^ d * 2 = 2 ^ d + 2 ^ d by omega,
      Nat.pow_add] using next

def leftIdx {a b : Nat} (pos : 0 < b) (i : Fin (a * b)) : Fin a :=
  ⟨i.val / b, (Nat.div_lt_iff_lt_mul pos).mpr i.isLt⟩

def rightIdx {a b : Nat} (pos : 0 < b) (i : Fin (a * b)) : Fin b :=
  ⟨i.val % b, Nat.mod_lt _ pos⟩

private theorem pair_inj {a b : Nat} (pos : 0 < b) {i j : Fin (a * b)}
    (l : leftIdx pos i = leftIdx pos j) (r : rightIdx pos i = rightIdx pos j) : i = j := by
  apply Fin.ext
  have h : i.val / b = j.val / b := congrArg Fin.val l
  have k : i.val % b = j.val % b := congrArg Fin.val r
  calc
    i.val = i.val % b + b * (i.val / b) := (Nat.mod_add_div i.val b).symm
    _ = j.val % b + b * (j.val / b) := by rw [h, k]
    _ = j.val := Nat.mod_add_div j.val b

/-- Products of level-`n` representatives with distinct level-`n` kernel actions give `a * b`
distinct actions at level `n + 1`. -/
def multiplyActions {P : List State → Prop} {n a b : Nat} (pos : 0 < b)
    (closed : ∀ {u v}, P u → P v → P (u ++ v)) (earlier : Actions P n a)
    (layer : KernelActions P n b) : Actions P (n + 1) (a * b) where
  word i := earlier.word (leftIdx pos i) ++ layer.word (rightIdx pos i)
  member i := closed (earlier.member _) (layer.member _)
  distinct i j same := by
    have lp : leftIdx pos i = leftIdx pos j := by
      apply earlier.distinct
      intro x fit
      have eq := same x (by omega)
      rw [act_append, act_append, layer.fixes _ x fit, layer.fixes _ x fit] at eq
      exact eq
    apply pair_inj pos lp
    apply layer.distinct
    intro x fit
    have eq := same x fit
    rw [act_append, act_append, lp] at eq
    have recover := congrArg (act (undo (earlier.word (leftIdx pos j)))) eq
    rwa [undo_left, undo_left] at recover

/-- **Level-action accumulation:** A tower of kernel families of sizes `2 ^ (m * 2 ^ d)` at levels
`base + d` accumulates to `2 ^ (m * (2 ^ d - 1))` distinct actions at level `base + d`. -/
theorem accumulate (P : List State → Prop) (empty : P [])
    (closed : ∀ {u v}, P u → P v → P (u ++ v)) (base m : Nat)
    (kernelTower : ∀ d, Nonempty (KernelActions P (base + d) (2 ^ (m * 2 ^ d)))) (d : Nat) :
    Nonempty (Actions P (base + d) (2 ^ (m * (2 ^ d - 1)))) := by
  induction d with
  | zero =>
    change Nonempty (Actions P base 1)
    exact ⟨⟨fun _ => [], fun _ => empty, fun _ _ _ => Fin.eq_of_val_eq (by omega)⟩⟩
  | succ d ih =>
    obtain ⟨old⟩ := ih
    obtain ⟨layer⟩ := kernelTower d
    have nextLevel := Nonempty.intro (multiplyActions (Nat.pow_pos (by decide)) closed old layer)
    have size : 2 ^ (m * (2 ^ d - 1)) * 2 ^ (m * 2 ^ d) = 2 ^ (m * (2 ^ (d + 1) - 1)) := by
      rw [← Nat.pow_add, ← Nat.mul_add]
      congr 2
      have positive : 0 < (2 : Nat) ^ d := Nat.two_pow_pos _
      rw [Nat.pow_succ]
      omega
    simpa only [size, Nat.add_succ] using nextLevel

/-- **Normal-subgroup anchor accumulation:** Any level-`base` kernel anchor of size `2 ^ c` in
`Normal` yields `2 ^ (c * (2 ^ d - 1))` distinct actions of `Normal` at level `base + d`. -/
theorem normal_from_anchor (base c : Nat) (anchor : LowerFamily base (2 ^ c)) (d : Nat) :
    Nonempty (Actions Normal (base + d) (2 ^ (c * (2 ^ d - 1)))) := by
  apply accumulate Normal Normal.unit Normal.mul base c _ d
  intro k
  obtain ⟨layer⟩ := lower_propagation base (2 ^ c) (Nat.two_pow_pos _) anchor k
  have hk : KernelActions Normal (base + k) ((2 ^ c) ^ 2 ^ k) :=
    ⟨⟨layer.word, layer.normal, layer.distinct⟩, layer.kernel⟩
  simpa only [Nat.pow_mul] using Nonempty.intro hk

end Ruliology.CellularAutomata.Rule30AutomatonGroupFractal
