module

public import Ruliology.CellularAutomata.Rule30LiftedShortSeeds

/-!
# A length bound for lifted Rule 30 at every arity

A cell at a single space-time location, read on each member of a family of finite
rows, gives one binary labeling of that family. We say the indexed family is
shattered if every labeling occurs this way.

* `missing_face` excludes a common translate of the four rows obtained by fixing
  any one of three adjacent bits to black, varying the other two and leaving
  everything else white.
* `common_black_bound` shows that a shattered family on `m ≥ 3` cells sharing a
  black site has strictly fewer than `2^(m-1)` members. Initial sites may depend
  arbitrarily on the index of the row.
* `complete_length` gives `k + 2 ≤ w.length` for every complete word on the white
  background in `k ≥ 2` variables. The order, multiplicity and presence of
  variables need no hypotheses. `simple_lower_bound` uses the kit's `Simple`.
* `Windows.lifted_root_bound` formalizes the general product of root window images
  with the periodic shallow tables. `Windows.product_bound_count` gives its
  numerical bound without constructing the product. The root argument is
  independent of the four-row length proof.

Castronuovo, Dennunzio and Margara (arXiv:2610.34096, end of Section 2) use
restriction of inputs for monotonicity in the arity. The key here is to find
a forbidden restriction within a prescribed width. We use the two-variable
exclusions of `Rule30LiftedShortSeeds` (PR #651), which treats short simple
words through arity four. Completeness of the bracketed words at every arity
would make the length bound sharp. We do not prove that conjecture.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LiftedArity

open Rule30Realization Rule30LiftedShortSeeds Rule30LiftedShortSeeds.Letter
open Rule30LiftedSaturation (row)

set_option autoImplicit false

/-- Read the same Rule 30 cell on each of the first `n` finite rows coded by `X`.
The right endpoint of each initial row is at position zero. -/
def Shatters (n : Nat) (X : Nat → Nat) : Prop :=
  ∀ g : Nat → Bool, ∃ (t : Nat) (p : Int), ∀ u, u < n → evol (row (X u)) t p = g u

theorem shatters_evalW (w : List Letter) (k : Nat) :
    Shatters (2 ^ k) (evalW w) ↔ Complete w k := Iff.rfl

theorem Shatters.distinct {n : Nat} {X : Nat → Nat} (h : Shatters n X)
    {u v : Nat} (hu : u < n) (hv : v < n) (he : X u = X v) : u = v := by
  obtain ⟨t, p, hp⟩ := h (fun z => decide (u = z))
  have e := hp u hu
  rw [he, hp v hv, decide_eq_true rfl] at e
  exact of_decide_eq_true e

/-- Restrict the labeling task to any distinct rows present in the family. -/
theorem Shatters.restrict {n m : Nat} {X Y : Nat → Nat} (h : Shatters n X)
    (hi : ∀ u, u < m → ∀ v, v < m → Y u = Y v → u = v)
    (hs : ∀ u, u < m → ∃ v, v < n ∧ X v = Y u) : Shatters m Y := by
  intro g
  classical
  let G := fun v => decide (∃ u, u < m ∧ X v = Y u ∧ g u = true)
  obtain ⟨t, p, hp⟩ := h G
  refine ⟨t, p, ?_⟩
  intro u hu
  obtain ⟨v, hv, e⟩ := hs u hu
  rw [← e, hp v hv]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hG
    obtain ⟨w, hw, ew, hg⟩ := of_decide_eq_true hG
    rw [hi u hu w hw (e.symm.trans ew)]
    exact hg
  · intro hg
    exact decide_eq_true ⟨u, hu, e, hg⟩

private theorem move (x t : Nat) (p : Int) :
    evol (row (2 * x)) t p = evol (row x) t (p + 1) := by
  induction t generalizing p with
  | zero =>
    by_cases hp : p < 0
    · obtain ⟨i, rfl⟩ : ∃ i : Nat, p = -((i + 1 : Nat) : Int) := ⟨(-p - 1).toNat, by omega⟩
      rw [evol, evol, Rule30LiftedSaturation.row_neg, testBit_two_mul_succ,
        show -((i + 1 : Nat) : Int) + 1 = -(i : Int) by omega, Rule30LiftedSaturation.row_neg]
    · by_cases h : p = 0
      · subst p
        rw [evol, evol, Rule30LiftedSaturation.row_white x _ (by decide)]
        exact testBit_two_mul_zero x
      · rw [evol, evol, Rule30LiftedSaturation.row_white _ _ (by omega),
          Rule30LiftedSaturation.row_white _ _ (by omega)]
  | succ t ih =>
    rw [evol, evol, ih, ih, ih, show p - 1 + 1 = p + 1 - 1 by omega]

private theorem unshift {n : Nat} {X : Nat → Nat} (s : Nat)
    (h : Shatters n (fun u => 2 ^ s * X u)) : Shatters n X := by
  induction s with
  | zero => simpa only [Nat.pow_zero, Nat.one_mul] using h
  | succ s ih =>
    apply ih
    intro g
    obtain ⟨t, p, hp⟩ := h g
    refine ⟨t, p + 1, ?_⟩
    intro u hu
    have e := hp u hu
    change evol (row (2 ^ (s + 1) * X u)) t p = g u at e
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ s) 2, Nat.mul_assoc, move] at e
    exact e

private theorem face_words (a : Nat) (ha : a < 3) :
    ∃ w : List Letter, ¬ Complete w 2 ∧
      (∀ u, u < 4 → evalW w u < 8 ∧ (evalW w u).testBit a = true) ∧
      (∀ u, u < 4 → ∀ v, v < 4 → evalW w u = evalW w v → u = v) := by
  have cases3 : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases cases3 with rfl | rfl | rfl
  · exact ⟨[.var 0, .var 1, .one], nc_ab1, by decide, by decide⟩
  · exact ⟨[.var 0, .one, .var 1], nc_a1b, by decide, by decide⟩
  · exact ⟨[.one, .var 0, .var 1], nc_1ab, by decide, by decide⟩

/-- In every translated three-site interval, prescribe one site to be black.
Some choice of the other two bits, with white exterior, must be missing. -/
theorem missing_face {n : Nat} {X : Nat → Nat} (h : Shatters n X)
    (s a : Nat) (ha : a < 3) :
    ∃ z, z < 8 ∧ z.testBit a = true ∧ ∀ v, v < n → X v ≠ 2 ^ s * z := by
  obtain ⟨w, hw, hz, hi⟩ := face_words a ha
  apply Classical.byContradiction
  intro hn
  apply hw
  apply (shatters_evalW w 2).mp
  apply unshift s
  apply h.restrict
  · intro u hu v hv e
    exact hi u hu v hv (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos s) e)
  · intro u hu
    apply Classical.byContradiction
    intro hnone
    exact hn ⟨evalW w u, (hz u hu).1, (hz u hu).2, fun v hv he => hnone ⟨v, hv, he⟩⟩

private theorem absent {n m j : Nat} {X : Nat → Nat} (h : Shatters n X)
    (hm : 3 ≤ m) (hj : j < m) :
    ∃ z, z < 2 ^ m ∧ z.testBit j = true ∧ ∀ u, u < n → X u ≠ z := by
  let s := j - 2
  have hs : s + 3 ≤ m := by unfold s; omega
  have hjs : j ≥ s := by unfold s; omega
  obtain ⟨z, hz, hbit, hmiss⟩ := missing_face h s (j - s) (by unfold s; omega)
  refine ⟨2 ^ s * z, ?_, ?_, hmiss⟩
  · have hlt := Nat.mul_lt_mul_of_pos_left (show z < 2 ^ 3 from hz) (Nat.two_pow_pos s)
    rw [← Nat.pow_add] at hlt
    exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hs)
  · rw [Nat.mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, decide_eq_true hjs, hbit]
    rfl

/-- For any encoding in `m ≥ 3` sites with a common black site, the number of
indices that can be shattered is strictly less than half the number of words. -/
theorem common_black_bound {n m j : Nat} {X : Nat → Nat} (h : Shatters n X)
    (hm : 3 ≤ m) (hj : j < m) (hsize : ∀ u, u < n → X u < 2 ^ m)
    (hb : ∀ u, u < n → (X u).testBit j = true) : n < 2 ^ (m - 1) := by
  obtain ⟨z, hz, hbit, hmiss⟩ := absent h hm hj
  let l := (List.range n).map X
  let flip := fun x : Nat => x ^^^ 2 ^ j
  have hmem : ∀ x ∈ l, x < 2 ^ m ∧ x.testBit j = true ∧ z ≠ x := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    have hu' := List.mem_range.mp hu
    exact ⟨hsize u hu', hb u hu', Ne.symm (hmiss u hu')⟩
  have hflip : ∀ x ∈ l.map flip, x < 2 ^ m ∧ x.testBit j = false := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    refine ⟨Nat.xor_lt_two_pow (hmem x hx).1 (Nat.pow_lt_pow_right (by decide) hj), ?_⟩
    unfold flip
    rw [Nat.testBit_xor, Nat.testBit_two_pow, (hmem x hx).2.1, decide_eq_true rfl]
    rfl
  have hl : l.Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply (List.nodup_iff_pairwise_ne.mp List.nodup_range).imp_of_mem
    exact fun hu hv ne eq => ne (h.distinct (List.mem_range.mp hu) (List.mem_range.mp hv) eq)
  have hfl : (l.map flip).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply (List.nodup_iff_pairwise_ne.mp hl).imp_of_mem
    intro a b _ _ ne eq
    have e := congrArg flip eq
    simp only [flip, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at e
    exact ne e
  have hfull : (z :: (l ++ l.map flip)).Nodup := by
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, hl, hfl, ?_⟩
    · intro hz'
      rcases List.mem_append.mp hz' with hm₁ | hm₂
      · exact (hmem z hm₁).2.2 rfl
      · exact Bool.noConfusion (hbit.symm.trans (hflip z hm₂).2)
    · intro x hx y hy e
      subst y
      exact Bool.noConfusion ((hmem x hx).2.1.symm.trans (hflip x hy).2)
  have sub : z :: (l ++ l.map flip) ⊆ List.range (2 ^ m) := by
    intro x hx
    apply List.mem_range.mpr
    rcases List.mem_cons.mp hx with rfl | h'
    · exact hz
    · rcases List.mem_append.mp h' with hm₁ | hm₂
      · exact (hmem x hm₁).1
      · exact (hflip x hm₂).1
  have count := hfull.length_le_of_subset sub
  simp only [l, List.length_cons, List.length_append, List.length_map, List.length_range] at count
  have hp : 2 ^ m = 2 ^ (m - 1) * 2 :=
    calc 2 ^ m = 2 ^ (m - 1 + 1) := congrArg (fun a : Nat => 2 ^ a) (by omega)
         _ = _ := Nat.pow_succ _ _
  omega

private theorem fits (w : List Letter) (u : Nat) : evalR w u < 2 ^ w.length := by
  induction w with
  | nil => exact Nat.two_pow_pos 0
  | cons b r ih =>
    rw [evalR, List.length_cons, Nat.pow_succ]
    cases b.val u
    · change 0 + 2 * evalR r u < 2 ^ r.length * 2
      omega
    · change 1 + 2 * evalR r u < 2 ^ r.length * 2
      omega

private theorem fixed_at_zero (w : List Letter) (i u : Nat)
    (h : (evalW w 0).testBit i = true) : (evalW w u).testBit i = true := by
  rw [evalW, testBit_evalR] at h ⊢
  revert h
  cases w.reverse.getD i .zero <;> simp [Letter.val]

/-- Even with arbitrary Boolean preprocessing at the other sites, an initial
site fixed to black costs at least two positions beyond the number of variables. -/
theorem encoded_length {k : Nat} (hk : 2 ≤ k) {X : Nat → Nat}
    (h : Shatters (2 ^ k) X) {m j : Nat} (hj : j < m)
    (hs : ∀ u, u < 2 ^ k → X u < 2 ^ m)
    (hb : ∀ u, u < 2 ^ k → (X u).testBit j = true) : k + 2 ≤ m := by
  by_cases hlen : k + 2 ≤ m
  · exact hlen
  have hsmall : m ≤ k + 1 := by omega
  have bad := common_black_bound (m := k + 1) h (by omega) (Nat.lt_of_lt_of_le hj hsmall)
    (fun u hu => Nat.lt_of_lt_of_le (hs u hu) (Nat.pow_le_pow_right (by decide) hsmall)) hb
  exact False.elim ((Nat.lt_irrefl (2 ^ k)) bad)

/-- All arities, arbitrary words in constants and variables, white exterior. -/
theorem complete_length {k : Nat} (hk : 2 ≤ k) {w : List Letter}
    (hc : Complete w k) : k + 2 ≤ w.length := by
  have hs : ∀ u, evalW w u < 2 ^ w.length := by
    intro u
    have hh := fits w.reverse u
    rwa [List.length_reverse] at hh
  have hne : evalW w 0 ≠ 0 := fun e => not_complete_zero (Nat.two_pow_pos k) e hc
  exact encoded_length hk ((shatters_evalW w k).mpr hc)
    ((Nat.log2_lt hne).mpr (hs 0)) (fun u _ => hs u)
    (fun u _ => fixed_at_zero w _ u (Nat.testBit_log2 hne))

/-- In the terminology of the short-seeds module, for every `k ≥ 2`. -/
theorem simple_lower_bound {k : Nat} (hk : 2 ≤ k) {w : List Letter} (_hw : Simple k w)
    (hl : w.length ≤ k + 1) : ¬ Complete w k := by
  intro hc
  have := complete_length hk hc
  omega

/-! ## The product of root window images

The length obstruction needs only four rows. For larger words one can bound
the full set of truth tables. This is the root-group method described outside
Lean in `Rule30LiftedShortSeeds`, formalized for arbitrary supplied groups.
Each group has one base row. The members follow its orbit, then use `a` black
appends and `c` white appends. A certificate needs only these forward
equalities. Minimality or uniqueness of roots is unnecessary.

Truth tables are lists of bits in group order. Take `us` in `lifted_root_bound`
to be all assignments in that same order. For example, a free singleton has
its own base, all offsets zero, and a window of width one. Zero evaluations
are handled directly. -/

namespace Windows

open Rule30LiftedSaturation (orbit orbit_succ orbit_odd testBit_Phi_add_two
  Rd_row row_white evol_row evol_row_white)
open Rule30FiniteDiagonals (Rd_periodic_mul)

private theorem orbit_add (x t s : Nat) : orbit (orbit x t) s = orbit x (t + s) := by
  induction s with
  | zero => rfl
  | succ s ih => rw [orbit_succ, ih, Nat.add_succ, orbit_succ]

/-- At an output depth `d` at least `2*s`, a length-`w` window beginning
at depth `q` suffices for computing bit `q+d` after `s` steps. -/
theorem window_orbit (x q w s d : Nat) (h : 2 * s ≤ d) (hd : d < w) :
    (orbit ((x >>> q) % 2 ^ w) s).testBit d = (orbit x s).testBit (q + d) := by
  induction s generalizing d with
  | zero =>
    rw [orbit, orbit, Nat.testBit_mod_two_pow, decide_eq_true hd, Nat.testBit_shiftRight]
    rfl
  | succ s ih =>
    obtain ⟨i, rfl⟩ : ∃ i, d = i + 2 := ⟨d - 2, by omega⟩
    rw [orbit_succ, orbit_succ, testBit_Phi_add_two, ← Nat.add_assoc, testBit_Phi_add_two,
      ih (i+2) (by omega) (by omega), ih (i+1) (by omega) (by omega),
      ih i (by omega) (by omega)]
    rfl

private theorem period (x J d t : Nat) (hd : d < J) :
    (orbit x t).testBit d = (orbit x (t % 2 ^ J)).testBit d := by
  rw [← Rd_row, ← Rd_row]
  have he : t = t % 2 ^ J + ((t / 2 ^ J) * 2 ^ (J-d)) * 2 ^ d := by
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hd),
      Nat.mul_comm (t / 2 ^ J), Nat.mod_add_div]
  conv => lhs; rw [he]
  exact Rd_periodic_mul (row_white x) d _ _

def blackAppends (y : Nat) : Nat → Nat
  | 0 => y
  | a + 1 => A (blackAppends y a)

private theorem black_odd {y : Nat} (hy : y % 2 = 1) (a : Nat) :
    (blackAppends y a) % 2 = 1 := by
  cases a with
  | zero => exact hy
  | succ a =>
    rw [blackAppends, A]
    cases (blackAppends y a).testBit 1 <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega

private theorem black_deeper {y : Nat} (a : Nat) (hy : a = 0 ∨ y % 2 = 1) :
    Deeper a (blackAppends y a) y := by
  induction a with
  | zero => exact Deeper.refl y
  | succ a ih =>
    have odd := hy.resolve_left (Nat.succ_ne_zero a)
    rw [blackAppends, Nat.add_comm a 1]
    exact (deeper_A (black_odd odd a) rfl).trans (ih (Or.inr odd))

private theorem white_deeper (y c : Nat) : Deeper c (2 ^ c * y) y := by
  induction c with
  | zero => rw [Nat.pow_zero, Nat.one_mul]; exact Deeper.refl y
  | succ c ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ c) 2, Nat.mul_assoc, Nat.add_comm c 1]
    exact (deeper_two_mul rfl).trans ih

/-- An evaluated row and its numbers of white appends, black appends and steps. -/
structure Member where
  x : Nat
  c : Nat
  a : Nat
  b : Nat

/-- The window at depth `i` starts at `i-back`, at time `t+tau` of the base orbit. -/
structure Group where
  root : Nat
  tau : Nat
  back : Nat
  width : Nat
  members : List Member

/-- The certificate only needs arithmetic and a finite equality per member. -/
def Fits (J : Nat) (g : Group) (e : Member) : Prop :=
  e.x = 0 ∨ ((e.a = 0 ∨ g.root % 2 = 1) ∧
    e.x = 2 ^ e.c * blackAppends (orbit g.root e.b) e.a ∧
    e.c + e.a < J ∧ g.tau ≤ e.b ∧ g.back ≤ J ∧
    e.c + e.a + 2 * (e.b - g.tau) ≤ g.back ∧ g.back - (e.c + e.a) < g.width)

instance (J : Nat) (g : Group) (e : Member) : Decidable (Fits J g e) := by
  unfold Fits
  infer_instance

def valid (J : Nat) (gs : List Group) : Prop :=
  ∀ g ∈ gs, ∀ e ∈ g.members, Fits J g e

def answer (g : Group) (v : Nat) (e : Member) : Bool :=
  if e.x = 0 then false
  else (orbit v (e.b - g.tau)).testBit (g.back - (e.c + e.a))

def image (g : Group) : List (List Bool) :=
  ((List.range (2 ^ g.width)).map (fun v => g.members.map (answer g v))).eraseDups

private theorem entry {J : Nat} {g : Group} {e : Member} (h : Fits J g e)
    (t i : Nat) (hi : J ≤ i) :
    answer g (((orbit g.root (g.tau + t)) >>> (i - g.back)) % 2 ^ g.width) e =
      (orbit e.x t).testBit i := by
  unfold answer
  by_cases hx : e.x = 0
  · rw [ite_eq_left hx, hx, orbit_zero, Nat.zero_testBit]
  rw [ite_eq_right hx]
  obtain ⟨ha, he, hm, ht, hb, hlo, hhi⟩ := h.resolve_left hx
  have move : Deeper (e.c + e.a) e.x (orbit g.root e.b) := by
    rw [he]
    exact (white_deeper _ _).trans (black_deeper _ (ha.imp_right (fun odd => orbit_odd odd _)))
  have shifted : (orbit e.x t).testBit i =
      (orbit (orbit g.root e.b) t).testBit (i - (e.c + e.a)) := by
    have hh := move t (i - (e.c + e.a) - 1)
    rw [show e.c + e.a + (i - (e.c + e.a) - 1) + 1 = i by omega,
        show i - (e.c + e.a) - 1 + 1 = i - (e.c + e.a) by omega] at hh
    exact hh
  rw [window_orbit _ _ _ _ _ (by omega) hhi, shifted, orbit_add, orbit_add,
    show g.tau + t + (e.b - g.tau) = e.b + t by omega,
    show i - g.back + (g.back - (e.c + e.a)) = i - (e.c + e.a) by omega]

/-- Every member of a group uses the same finite window, including at different
time offsets. -/
theorem group_image {J : Nat} {g : Group} (h : ∀ e ∈ g.members, Fits J g e)
    (t i : Nat) (hi : J ≤ i) :
    g.members.map (fun e => (orbit e.x t).testBit i) ∈ image g := by
  apply List.mem_eraseDups.mpr
  exact List.mem_map.mpr ⟨((orbit g.root (g.tau + t)) >>> (i - g.back)) % 2 ^ g.width,
    List.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),
    List.map_congr_left (fun e he => entry (h e he) t i hi)⟩

def rows (gs : List Group) : List Nat :=
  gs.flatMap (fun g => g.members.map Member.x)

/-- Cartesian product, concatenating the bits in the fixed group order. -/
def product : List Group → List (List Bool)
  | [] => [[]]
  | g :: gs => (image g).flatMap (fun a => (product gs).map (fun b => a ++ b))

private theorem cat_length (l r : List (List Bool)) :
    (l.flatMap (fun a => r.map (fun b => a ++ b))).length = l.length * r.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

/-- The enumerated deep list has exactly the product of the per-group image sizes. -/
theorem product_size (gs : List Group) :
    (product gs).length = (gs.map (fun g => (image g).length)).prod := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [product, cat_length, ih, List.map_cons, List.prod_cons]

private theorem in_product {J : Nat} {gs : List Group} (h : valid J gs)
    (t i : Nat) (hi : J ≤ i) :
    (rows gs).map (fun x => (orbit x t).testBit i) ∈ product gs := by
  induction gs with
  | nil => exact List.mem_cons_self
  | cons g gs ih =>
    have ht : valid J gs := fun f hf => h f (List.mem_cons_of_mem _ hf)
    rw [product]
    apply List.mem_flatMap.mpr
    refine ⟨_, group_image (h g List.mem_cons_self) t i hi, List.mem_map.mpr ⟨_, ih ht, ?_⟩⟩
    rw [rows, rows, List.flatMap_cons, List.map_append, List.map_map]
    rfl

/-- Depths below `J` need just one dyadic period. -/
def shallow (J : Nat) (gs : List Group) : List (List Bool) :=
  ((List.range J).flatMap (fun i => (List.range (2 ^ J)).map
    (fun t => (rows gs).map (fun x => (orbit x t).testBit i)))).eraseDups

/-- Finite union of the white table, the shallow tables and the deep product.
The last deduplication takes care of overlaps between the three parts. -/
def bound (J : Nat) (gs : List Group) : List (List Bool) :=
  ((rows gs).map (fun _ => false) :: (shallow J gs ++ product gs)).eraseDups

/-- Universal inclusion for any supplied root groups and all space-time cells. -/
theorem root_bound {J : Nat} {gs : List Group} (h : valid J gs) (t : Nat) (p : Int) :
    (rows gs).map (fun x => evol (row x) t p) ∈ bound J gs := by
  apply List.mem_eraseDups.mpr
  apply List.mem_cons.mpr
  by_cases hp : p ≤ (t : Int)
  · right
    obtain ⟨i, rfl⟩ := exists_nat_sub hp
    have eq : (rows gs).map (fun x => evol (row x) t ((t : Int) - i)) =
        (rows gs).map (fun x => (orbit x t).testBit i) :=
      List.map_congr_left (fun x _ => evol_row x t i)
    rw [eq, List.mem_append]
    by_cases hi : J ≤ i
    · exact Or.inr (in_product h t i hi)
    · left
      have hlt := Nat.lt_of_not_ge hi
      apply List.mem_eraseDups.mpr
      apply List.mem_flatMap.mpr
      exact ⟨i, List.mem_range.mpr hlt, List.mem_map.mpr
        ⟨t % 2 ^ J, List.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),
          List.map_congr_left (fun x _ => (period x J i t hlt).symm)⟩⟩
  · left
    exact List.map_congr_left (fun x _ => evol_row_white x t p (int_lt_of_not_le hp))

/-- The bound for the ordinary lifted word, listing assignments in group order. -/
theorem lifted_root_bound {J : Nat} {gs : List Group} {w : List Letter} {us : List Nat}
    (h : valid J gs) (he : us.map (evalW w) = rows gs) (t : Nat) (p : Int) :
    us.map (lifted w t p) ∈ bound J gs := by
  have hh := root_bound h t p
  rw [← he, List.map_map] at hh
  exact hh

/-- Any collection of distinct realized tables has at most this finite size. -/
theorem root_bound_count {J : Nat} {gs : List Group} (h : valid J gs)
    {tables : List (List Bool)} (hd : tables.Nodup)
    (hreal : ∀ a ∈ tables, ∃ (t : Nat) (p : Int),
       a = (rows gs).map (fun x => evol (row x) t p)) :
    tables.length ≤ (bound J gs).length := by
  apply hd.length_le_of_subset
  intro a ha
  obtain ⟨t, p, rfl⟩ := hreal a ha
  exact root_bound h t p

/-- A count that needs only the separate group images and the shallow set.
No enumeration of the Cartesian product is required to use this bound. -/
theorem product_bound_count {J : Nat} {gs : List Group} (h : valid J gs)
    {tables : List (List Bool)} (hd : tables.Nodup)
    (hreal : ∀ a ∈ tables, ∃ (t : Nat) (p : Int),
       a = (rows gs).map (fun x => evol (row x) t p)) :
    tables.length ≤ (shallow J gs).length + (gs.map (fun g => (image g).length)).prod + 1 := by
  have sub : tables ⊆ (rows gs).map (fun _ => false) :: (shallow J gs ++ product gs) := by
    intro a ha
    obtain ⟨t, p, rfl⟩ := hreal a ha
    exact List.mem_eraseDups.mp (root_bound h t p)
  have hh := hd.length_le_of_subset sub
  rwa [List.length_cons, List.length_append, product_size] at hh

/-- A missed restriction already excludes completeness. The chosen assignments
may be just a subset of all inputs and need not be in numerical order. -/
theorem incomplete_of_missing {k J : Nat} {gs : List Group} {w : List Letter} {us : List Nat}
    (h : valid J gs) (he : us.map (evalW w) = rows gs)
    (hu : ∀ u ∈ us, u < 2 ^ k) (f : Nat → Bool) (hf : us.map f ∉ bound J gs) :
    ¬ Complete w k := by
  intro hc
  obtain ⟨t, p, hp⟩ := hc f
  apply hf
  rw [show us.map f = us.map (lifted w t p) from
    List.map_congr_left (fun u ha => (hp u (hu u ha)).symm)]
  exact lifted_root_bound h he t p

end Windows

end Ruliology.CellularAutomata.Rule30LiftedArity
