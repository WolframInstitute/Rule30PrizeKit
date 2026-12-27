module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Rule 30 is not a factor of an affine automaton over a finite group

Let `G` be a finite group, `phi` an endomorphism of the pointwise group `Int → G` and `cc` a
configuration, and let `F x = cc · phi x`. This covers every group cellular automaton
`x ↦ cc · phi x` with `phi` local and shift-commuting, but neither property is used. In particular
it covers the linear and affine automata over `Z/m` for every modulus `m`, even and composite
included, with any number of layers and any reach. Let `f` read the cells `-r .. r`
(`Local r f`), and suppose `blockCode f ∘ F = rule30 ∘ blockCode f`, where `rule30` is
`Rule30Jen.rule` on configurations. Onto is not assumed.

* `group_code_all_white`: then `blockCode f x` is all white for every `x`.
* `group_not_factor_of_black`: so Rule 30 is not a factor of `F` through any block code that reads
  black anywhere.

The group enters at one point only, the prefix pigeonhole `group_cancel`. The rest is proved for
any map `F` on configurations over a finite nonempty alphabet with edit cancellation
(`EditCancel`, below): `cancel_code_all_white` and `rule30_not_factor_of_black`.

How the proof runs. First, the image of `blockCode f` holds no row with a finite, nonzero number of
black cells (`no_finite_row_of_cancel`). Take such a row with first black cell `j` and last black
cell `k`. Pigeonhole on `2r`-blocks (`loop`, `loop_right`) gives `x` reading all white that agrees
far to the left with some `z` reading the row, and `p` reading all white that agrees far to the
right with some `q` reading the row. Write `M` shifted copies of `q`, and the same copies of `p`,
on intervals far left of where `x` and `z` differ. Edit cancellation chooses a nonempty set of the
copies whose writing `F ^ n` cannot see at the readout window of cell `j - n`. Rule 30's black
front from `j` then reaches `j - n` from `z` but not from `x`, so the corridor of cells
`j - 1 - s` at step `s` is white in the written row (`corridor`, `front`, `white`). By left
permutivity (`left_perm`) the copies of `q` and of `p` then read the same at the last black cell of
the last written copy, which they do not. For `F x = cc · phi x`, among `M + 1` prefixes of the
copies, with `M = |G| ^ (2 (2r + 1))`, two have the same image under `phi ^ n` on the window, and
the copies between them form the set (`group_cancel`).

Second, write any window `u` into the constant row of `a0`. If that row reads white and `u` reads
black, the image row is white off `[-2r, 2r]` and black at `0`. If it reads black, either every
window reads black, and `rule30` of the all-black row is all white, or a window reading white gives
a row that is black off `[-2r, 2r]` and white at `0`, whose `rule30` image is a finite row with a
black cell (`rule30_has_black`) in the image of the code. Both contradict the first part.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30NoGroupCover

/-! ## Iteration, groups, affine maps -/

section Basic

variable {α : Type} {β : Type}

/-- `iter F n x` is `F` applied `n` times to `x`. -/
def iter (F : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => F (iter F n x)

@[simp] theorem iter_zero (F : α → α) (x : α) : iter F 0 x = x := rfl

@[simp] theorem iter_succ (F : α → α) (n : Nat) (x : α) : iter F (n + 1) x = F (iter F n x) := rfl

theorem iter_factor (pi : α → β) (F : α → α) (R : β → β) (h : ∀ x, pi (F x) = R (pi x))
    (n : Nat) (x : α) : pi (iter F n x) = iter R n (pi x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iter_succ, h, ih]

end Basic

/-- Group laws for an explicit multiplication, unit and inverse. -/
structure IsGroup {G : Type} (mul : G → G → G) (one : G) (inv : G → G) : Prop where
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

section GroupMaps

variable {G : Type} {mul : G → G → G} {one : G} {inv : G → G}

theorem IsGroup.cancel_left (L : IsGroup mul one inv) {a x y : G} (h : mul a x = mul a y) :
    x = y := by
  have := congrArg (mul (inv a)) h
  rwa [← L.mul_assoc, ← L.mul_assoc, L.inv_mul, L.one_mul, L.one_mul] at this

theorem hom_one (L : IsGroup mul one inv) {phi : G → G}
    (hphi : ∀ x y, phi (mul x y) = mul (phi x) (phi y)) : phi one = one := by
  apply L.cancel_left (a := phi one)
  simp only [← hphi, L.mul_one]

theorem hom_inv (L : IsGroup mul one inv) {phi : G → G}
    (hphi : ∀ x y, phi (mul x y) = mul (phi x) (phi y)) (x : G) : phi (inv x) = inv (phi x) := by
  apply L.cancel_left (a := phi x)
  simp only [← hphi, L.mul_inv, hom_one L hphi]

theorem iter_hom {phi : G → G} (hphi : ∀ x y, phi (mul x y) = mul (phi x) (phi y)) (n : Nat) :
    ∀ x y, iter phi n (mul x y) = mul (iter phi n x) (iter phi n y) := by
  induction n with
  | zero => intro x y; rfl
  | succ n ih => intro x y; simp only [iter_succ, ih, hphi]

/-- The map `x ↦ a * phi x`. -/
def affine (mul : G → G → G) (phi : G → G) (a : G) : G → G := fun z => mul a (phi z)

theorem iter_affine (L : IsGroup mul one inv) {phi : G → G}
    (hphi : ∀ x y, phi (mul x y) = mul (phi x) (phi y)) (a : G) (n : Nat) (x : G) :
    iter (affine mul phi a) n x = mul (iter (affine mul phi a) n one) (iter phi n x) := by
  induction n with
  | zero => exact (L.one_mul x).symm
  | succ n ih =>
    simp only [iter_succ, affine]
    rw [ih, hphi, L.mul_assoc]

/-- Pointwise group laws on configurations `ι → G`. -/
theorem IsGroup.pi (L : IsGroup mul one inv) (ι : Type) :
    IsGroup (fun (x y : ι → G) i => mul (x i) (y i)) (fun _ => one) (fun x i => inv (x i)) where
  mul_assoc _ _ _ := funext fun _ => L.mul_assoc _ _ _
  one_mul _ := funext fun _ => L.one_mul _
  mul_one _ := funext fun _ => L.mul_one _
  inv_mul _ := funext fun _ => L.inv_mul _
  mul_inv _ := funext fun _ => L.mul_inv _

/-- The image under `phi ^ n` of the edit `S⁻¹ T`. -/
theorem iter_edit (L : IsGroup mul one inv) {phi : (Int → G) → (Int → G)}
    (hphi : ∀ x y, phi (fun i => mul (x i) (y i)) = fun i => mul (phi x i) (phi y i))
    (n : Nat) (S T a : Int → G) (ha : ∀ i, a i = mul (inv (S i)) (T i)) (c : Int) :
    iter phi n a c = mul (inv (iter phi n S c)) (iter phi n T c) := by
  have e : a = (fun (x y : Int → G) i => mul (x i) (y i)) (fun i => inv (S i)) T := funext ha
  rw [e, iter_hom (mul := fun (x y : Int → G) i => mul (x i) (y i)) hphi n]
  have h2 := hom_inv (L.pi Int)
    (iter_hom (mul := fun (x y : Int → G) i => mul (x i) (y i)) hphi n) S
  show mul (iter phi n (fun i => inv (S i)) c) _ = _
  rw [h2]

end GroupMaps

/-! ## Block codes, periodicity, pigeonhole, complete lists -/

section Codes

variable {A B : Type}

/-- The sliding block code with local rule `f`. -/
def blockCode (f : (Int → A) → B) (x : Int → A) (i : Int) : B := f (fun j => x (i + j))

/-- `f` reads only the cells `-r .. r`. -/
def Local (r : Nat) (f : (Int → A) → B) : Prop :=
  ∀ u v : Int → A, (∀ j : Int, -(r : Int) ≤ j → j ≤ r → u j = v j) → f u = f v

/-- If `x (m + P) = x m` on `[lo, hi)`, the chain `m, m + P, …, m + k P` stays equal while it ends
below `hi + P`. -/
theorem chain_eq {x : Int → A} {lo hi P : Int} (hP : 0 ≤ P)
    (hb : ∀ m, lo ≤ m → m < hi → x (m + P) = x m) :
    ∀ (k : Nat) (m : Int), lo ≤ m → m + (k : Int) * P < hi + P → x (m + (k : Int) * P) = x m := by
  intro k
  induction k with
  | zero => intro m _ _; simp
  | succ k ih =>
    intro m hm hlt
    have e : m + ((k + 1 : Nat) : Int) * P = (m + (k : Int) * P) + P := by
      rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul, Int.add_assoc]
    have hkP : 0 ≤ (k : Int) * P := Int.mul_nonneg (Int.natCast_nonneg k) hP
    rw [e] at hlt ⊢
    rw [hb _ (by omega) (by omega), ih m hm (by omega)]

/-- Two points of `[lo, hi + P)` in the same class mod `P` carry the same value. -/
theorem eq_of_dvd {x : Int → A} {lo hi P : Int} (hP : 0 < P)
    (hb : ∀ m, lo ≤ m → m < hi → x (m + P) = x m) {u v : Int}
    (hu1 : lo ≤ u) (hu2 : u < hi + P) (hv1 : lo ≤ v) (hv2 : v < hi + P)
    (huv : P ∣ v - u) : x u = x v := by
  have key : ∀ u v, lo ≤ u → v < hi + P → u ≤ v → P ∣ v - u → x v = x u := by
    intro u v hu hv hle hd
    obtain ⟨c, hc⟩ := hd
    have hc0 : 0 ≤ c := by
      apply Classical.byContradiction
      intro hneg
      have := Int.mul_neg_of_pos_of_neg hP (show c < 0 by omega)
      omega
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hc0
    have e : u + (k : Int) * P = v := by rw [Int.mul_comm]; omega
    have h := chain_eq (Int.le_of_lt hP) hb k u hu (by rw [e]; exact hv)
    rw [e] at h
    exact h
  rcases Int.le_total u v with h | h
  · exact (key u v hu1 hv2 h huv).symm
  · obtain ⟨c, hc⟩ := huv
    exact key v u hv1 hu2 h ⟨-c, by rw [Int.mul_neg]; omega⟩

theorem pigeon_le {γ : Type} (L : List γ) (g : Nat → γ) (hg : ∀ k, g k ∈ L) :
    ∃ i j, i < j ∧ j ≤ L.length ∧ g i = g j := by
  apply Classical.byContradiction
  intro hno
  have hinj : ∀ i j, i < j → j ≤ L.length → g i ≠ g j :=
    fun i j hij hj he => hno ⟨i, j, hij, hj, he⟩
  have hnd : ((List.range (L.length + 1)).map g).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem
      (fun _ hb h => hinj _ _ h (by have := List.mem_range.mp hb; omega)) List.pairwise_lt_range
  have := hnd.length_le_of_subset (fun a ha => by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
    exact hg k)
  simp at this
  omega

end Codes

section Lists

variable {G : Type}

/-- Extend `v` by the letter `a` in the last cell. -/
def ext {M : Nat} (a : G) (v : Fin M → G) : Fin (M + 1) → G :=
  fun i => if h : i.val < M then v ⟨i.val, h⟩ else a

/-- All maps `Fin M → G` with values in `univG`. -/
def funs (univG : List G) : (M : Nat) → List (Fin M → G)
  | 0 => [fun i => i.elim0]
  | M + 1 => (funs univG M).flatMap (fun v => univG.map (fun a => ext a v))

theorem mem_funs (univG : List G) (huG : ∀ g, g ∈ univG) : ∀ (M : Nat) (v : Fin M → G),
    v ∈ funs univG M
  | 0, v => by
    have : v = fun i => i.elim0 := funext fun i => i.elim0
    rw [this]; exact List.mem_singleton.2 rfl
  | M + 1, v => by
    rw [funs, List.mem_flatMap]
    refine ⟨fun i => v ⟨i.val, by have := i.isLt; omega⟩, mem_funs univG huG M _, ?_⟩
    rw [List.mem_map]
    refine ⟨v ⟨M, Nat.lt_succ_self M⟩, huG _, ?_⟩
    funext i
    simp only [ext]
    split
    · rfl
    · congr 1; apply Fin.ext; have := i.isLt; simp only; omega

end Lists

/-! ## Rule 30's facts: light cone, left permutivity, corridor, front -/

/-- Rule 30 on configurations, in the kit's convention (`Rule30Jen.rule`). -/
def rule30 (x : Int → Bool) (i : Int) : Bool := Rule30Jen.rule (x (i - 1)) (x i) (x (i + 1))

theorem rule30_apply (x : Int → Bool) (i : Int) :
    rule30 x i = xor (x (i - 1)) (x i || x (i + 1)) := rfl

/-- The light cone: cell `c` after `s` steps reads only the cells `c - s .. c + s`. -/
theorem cone : ∀ (s : Nat) (u v : Int → Bool) (c : Int),
    (∀ i, c - (s : Int) ≤ i → i ≤ c + (s : Int) → u i = v i) →
    iter rule30 s u c = iter rule30 s v c
  | 0, u, v, c, h => h c (by omega) (by omega)
  | s + 1, u, v, c, h => by
    simp only [iter_succ, rule30_apply]
    rw [cone s u v (c - 1) (fun i h1 h2 => h i (by omega) (by omega)),
      cone s u v c (fun i h1 h2 => h i (by omega) (by omega)),
      cone s u v (c + 1) (fun i h1 h2 => h i (by omega) (by omega))]

/-- Left permutivity: if `u` and `v` agree on `(c - s, c + s]`, cell `c` after `s` steps
differs exactly when cell `c - s` differs. -/
theorem left_perm : ∀ (s : Nat) (u v : Int → Bool) (c : Int),
    (∀ i, c - (s : Int) < i → i ≤ c + (s : Int) → u i = v i) →
    iter rule30 s u c = xor (iter rule30 s v c) (xor (u (c - (s : Int))) (v (c - (s : Int))))
  | 0, u, v, c, _ => by
    simp only [iter_zero, Int.natCast_zero, Int.sub_zero]
    cases u c <;> cases v c <;> rfl
  | s + 1, u, v, c, h => by
    simp only [iter_succ, rule30_apply]
    rw [left_perm s u v (c - 1) (fun i h1 h2 => h i (by omega) (by omega)),
      cone s u v c (fun i h1 h2 => h i (by omega) (by omega)),
      cone s u v (c + 1) (fun i h1 h2 => h i (by omega) (by omega))]
    have e : c - 1 - (s : Int) = c - ((s + 1 : Nat) : Int) := by omega
    rw [e]
    generalize iter rule30 s v (c - 1) = A
    generalize iter rule30 s v c = B
    generalize iter rule30 s v (c + 1) = C
    generalize u (c - ((s + 1 : Nat) : Int)) = D
    generalize v (c - ((s + 1 : Nat) : Int)) = E
    cases A <;> cases B <;> cases C <;> cases D <;> cases E <;> rfl

/-- The corridor: if `u` and `v` agree left of `j` and still differ at `j - n` after `n` steps,
then `u`'s cell `j - 1 - s` after `s` steps is white for every `s < n`. -/
theorem corridor : ∀ (n : Nat) (u v : Int → Bool) (j : Int),
    (∀ i, i < j → u i = v i) →
    iter rule30 n u (j - (n : Int)) ≠ iter rule30 n v (j - (n : Int)) →
    ∀ s : Nat, s < n → iter rule30 s u (j - 1 - (s : Int)) = false
  | 0, _, _, _, _, _ => fun s hs => absurd hs (Nat.not_lt_zero s)
  | n + 1, u, v, j, hagree, hne => by
    have h1 : iter rule30 n u (j - (n : Int) - 2) = iter rule30 n v (j - (n : Int) - 2) :=
      cone n u v _ (fun i h1 h2 => hagree i (by omega))
    have h2 : iter rule30 n u (j - (n : Int) - 1) = iter rule30 n v (j - (n : Int) - 1) :=
      cone n u v _ (fun i h1 h2 => hagree i (by omega))
    have e1 : j - ((n + 1 : Nat) : Int) - 1 = j - (n : Int) - 2 := by omega
    have e2 : j - ((n + 1 : Nat) : Int) = j - (n : Int) - 1 := by omega
    have e3 : j - ((n + 1 : Nat) : Int) + 1 = j - (n : Int) := by omega
    simp only [iter_succ, rule30_apply, e1, e3] at hne
    rw [e2] at hne
    rw [h1, h2] at hne
    have hA : iter rule30 n v (j - (n : Int) - 1) = false := by
      revert hne
      cases iter rule30 n v (j - (n : Int) - 1) <;> simp
    have hdiff : iter rule30 n u (j - (n : Int)) ≠ iter rule30 n v (j - (n : Int)) := by
      revert hne
      rw [hA]
      cases iter rule30 n u (j - (n : Int)) <;> cases iter rule30 n v (j - (n : Int)) <;> simp
    intro s hs
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | rfl
    · exact corridor n u v j hagree hdiff s hs
    · rw [show j - 1 - (s : Int) = j - (s : Int) - 1 by omega, h2]
      exact hA

/-- The front: a row that is white left of `j` and black at `j` keeps a black front moving left one
cell per step. -/
theorem front (y : Int → Bool) (j : Int) (hw : ∀ i, i < j → y i = false) (hb : y j = true) :
    ∀ n : Nat, (∀ i, i < j - (n : Int) → iter rule30 n y i = false) ∧
      iter rule30 n y (j - (n : Int)) = true
  | 0 => ⟨fun i hi => hw i (by omega), by simpa using hb⟩
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := front y j hw hb n
    refine ⟨fun i hi => ?_, ?_⟩
    · simp only [iter_succ, rule30_apply]
      rw [ih1 (i - 1) (by omega), ih1 i (by omega), ih1 (i + 1) (by omega)]
      rfl
    · simp only [iter_succ, rule30_apply]
      rw [ih1 _ (by omega), show j - ((n + 1 : Nat) : Int) + 1 = j - (n : Int) by omega, ih2]
      cases iter rule30 n y (j - ((n + 1 : Nat) : Int)) <;> rfl

/-- The white row stays white. -/
theorem white (y : Int → Bool) (hw : ∀ i, y i = false) :
    ∀ (n : Nat) (i : Int), iter rule30 n y i = false
  | 0, i => hw i
  | n + 1, i => by
    simp only [iter_succ, rule30_apply]
    rw [white y hw n (i - 1), white y hw n i, white y hw n (i + 1)]
    rfl

/-- If `rule30 v` is all white and `v` is black at `m`, then `v` is black at `m + 1`. -/
theorem black_step (v : Int → Bool) (hall : ∀ i, rule30 v i = false) (m : Int)
    (hm : v m = true) : v (m + 1) = true := by
  have h1 := hall (m + 1)
  have h2 := hall (m + 2)
  rw [rule30_apply, show m + 1 - 1 = m by omega, show m + 1 + 1 = m + 2 by omega] at h1
  rw [rule30_apply, show m + 2 - 1 = m + 1 by omega] at h2
  rw [hm] at h1
  revert h1 h2
  cases v (m + 1) <;> cases v (m + 2) <;> cases v (m + 2 + 1) <;> decide

/-- A row that is black at `lo` and white at some `w ≥ lo` has a black cell after one step. -/
theorem rule30_has_black (v : Int → Bool) (lo w : Int) (hlo : v lo = true) (hw : v w = false)
    (hle : lo ≤ w) : ∃ i, rule30 v i = true := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ i, rule30 v i = false := fun i => by
    cases h : rule30 v i
    · rfl
    · exact absurd ⟨i, h⟩ hno
  have hind : ∀ k : Nat, v (lo + k) = true := by
    intro k
    induction k with
    | zero => rw [Int.ofNat_zero, Int.add_zero]; exact hlo
    | succ k ih =>
      rw [show lo + ((k + 1 : Nat) : Int) = lo + (k : Int) + 1 by omega]
      exact black_step v hall _ ih
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ w - lo by omega)
  have := hind k
  rw [show lo + (k : Int) = w by omega, hw] at this
  exact absurd this (by decide)

/-- A least element of a set of integers bounded below. -/
theorem exists_least (P : Int → Prop) (lo : Int) (hlo : ∀ i, P i → lo ≤ i) (m : Nat)
    (hm : P (lo + (m : Int))) : ∃ j, P j ∧ ∀ i, i < j → ¬ P i := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    by_cases h : ∃ i, i < lo + (m : Int) ∧ P i
    · obtain ⟨i, hi1, hi2⟩ := h
      have := hlo i hi2
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i - lo by omega)
      exact ih k (by omega) (by rw [show lo + (k : Int) = i by omega]; exact hi2)
    · exact ⟨lo + m, hm, fun i hi hp => h ⟨i, hi, hp⟩⟩

/-- First and last black cell of a row with finitely many, and at least one, black cells. -/
theorem first_last (y : Int → Bool) (lo hi : Int) (hfin : ∀ i, y i = true → lo ≤ i ∧ i ≤ hi)
    (j0 : Int) (hj0 : y j0 = true) :
    (∃ j, y j = true ∧ ∀ i, i < j → y i = false) ∧
      (∃ k, y k = true ∧ ∀ i, k < i → y i = false) := by
  constructor
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j0 - lo by have := hfin j0 hj0; omega)
    obtain ⟨j, hj, hl⟩ := exists_least (fun i => y i = true) lo (fun i h => (hfin i h).1) m
      (by rw [show lo + (m : Int) = j0 by omega]; exact hj0)
    exact ⟨j, hj, fun i hi => by simpa using hl i hi⟩
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ hi - j0 by have := hfin j0 hj0; omega)
    obtain ⟨j, hj, hl⟩ := exists_least (fun i => y (-i) = true) (-hi)
      (fun i h => by have := (hfin _ h).2; omega) m
      (by rw [show -hi + (m : Int) = -j0 by omega, Int.neg_neg]; exact hj0)
    refine ⟨-j, hj, fun i hi => ?_⟩
    have := hl (-i) (by omega)
    rw [Int.neg_neg] at this
    simpa using this

/-! ## The loop: a row white far to the left comes with an all-white partner -/

section Loop

variable {G : Type}

/-- If the readout of `z0` is white left of `a`, some `x` reads all white and agrees far
to the left with some `z` that reads exactly what `z0` reads. -/
theorem loop (univG : List G) (huG : ∀ g, g ∈ univG) (r : Nat) (f : (Int → G) → Bool)
    (hf : Local r f) (z0 : Int → G) (a : Int) (hw : ∀ i, i < a → blockCode f z0 i = false) :
    ∃ x z : Int → G, ∃ D : Int, (∀ i, blockCode f x i = false) ∧
      blockCode f z = blockCode f z0 ∧ ∀ c, c < D → x c = z c := by
  obtain ⟨base, hbase⟩ : ∃ base : Int, base = a - r := ⟨_, rfl⟩
  obtain ⟨t1, t2, h12, _, heq⟩ := pigeon_le (funs univG (2 * r))
    (fun t => fun k : Fin (2 * r) => z0 (base - (t : Int) + (k.val : Int)))
    (fun t => mem_funs univG huG _ _)
  have hb : ∀ m, base - (t2 : Int) ≤ m → m < base - (t2 : Int) + 2 * (r : Int) →
      z0 (m + ((t2 : Int) - t1)) = z0 m := by
    intro m hm1 hm2
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m - (base - t2) by omega)
    have h := congrFun heq ⟨k, by omega⟩
    simp only at h
    rw [show m + ((t2 : Int) - t1) = base - (t1 : Int) + (k : Int) by omega,
      show m = base - (t2 : Int) + (k : Int) by omega]
    exact h
  have hta : base - (t1 : Int) + r ≤ a := by omega
  generalize hP : (t2 : Int) - t1 = P at hb
  generalize hlo : base - (t2 : Int) = lo at hb
  have hPpos : 0 < P := by omega
  have hP0 : P ≠ 0 := by omega
  have hloa : lo + r + P ≤ a := by omega
  obtain ⟨c0, hc0⟩ : ∃ c0 : Int, c0 = lo + r := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Int → G, ∀ n, x n = z0 (c0 + (n - c0) % P) := ⟨_, fun _ => rfl⟩
  have hxz0 : ∀ n, lo ≤ n → n < lo + 2 * (r : Int) + P → x n = z0 n := by
    intro n h1 h2
    have ht0 := Int.emod_nonneg (n - c0) hP0
    have ht1 := Int.emod_lt_of_pos (n - c0) hPpos
    have hdec := Int.emod_add_mul_ediv (n - c0) P
    rw [hx]
    apply eq_of_dvd hPpos hb (by omega) (by omega) (by omega) (by omega)
    exact ⟨(n - c0) / P, by omega⟩
  have hxw : ∀ i, blockCode f x i = false := by
    intro i
    have hs0 := Int.emod_nonneg (i - c0) hP0
    have hs1 := Int.emod_lt_of_pos (i - c0) hPpos
    have hwin : ∀ d : Int, -(r : Int) ≤ d → d ≤ r → x (i + d) = z0 (c0 + (i - c0) % P + d) := by
      intro d hd1 hd2
      have ht0 := Int.emod_nonneg (i + d - c0) hP0
      have ht1 := Int.emod_lt_of_pos (i + d - c0) hPpos
      have htdec := Int.emod_add_mul_ediv (i + d - c0) P
      have hdec := Int.emod_add_mul_ediv (i - c0) P
      rw [hx]
      apply eq_of_dvd hPpos hb (by omega) (by omega) (by omega) (by omega)
      refine ⟨(i + d - c0) / P - (i - c0) / P, ?_⟩
      rw [Int.mul_sub]
      omega
    have hfx : blockCode f x i = blockCode f z0 (c0 + (i - c0) % P) :=
      hf _ _ (fun d hd1 hd2 => hwin d hd1 hd2)
    rw [hfx]
    exact hw _ (by omega)
  obtain ⟨z, hz⟩ : ∃ z : Int → G, ∀ n, z n = if n < lo then x n else z0 n := ⟨_, fun _ => rfl⟩
  refine ⟨x, z, lo, hxw, ?_, fun c hc => by rw [hz]; simp only [hc, ↓reduceIte]⟩
  funext i
  by_cases hi : lo + (r : Int) ≤ i
  · exact hf _ _ (fun d hd1 hd2 => by
      show z (i + d) = z0 (i + d)
      rw [hz]; simp only [show ¬(i + d < lo) by omega, ↓reduceIte])
  · have e1 : blockCode f z i = blockCode f x i := hf _ _ (fun d hd1 hd2 => by
      show z (i + d) = x (i + d)
      rw [hz]
      split
      · rfl
      · exact (hxz0 _ (by omega) (by omega)).symm)
    rw [e1, hxw i, hw i (by omega)]

/-- The mirror image of a configuration. -/
def refl {A : Type} (x : Int → A) : Int → A := fun i => x (-i)

/-- The mirrored local rule. -/
def mirrorRule {A : Type} (f : (Int → A) → Bool) : (Int → A) → Bool := fun u => f (refl u)

theorem local_mirror {A : Type} {r : Nat} {f : (Int → A) → Bool} (hf : Local r f) :
    Local r (mirrorRule f) :=
  fun u v h => hf _ _ (fun d h1 h2 => h (-d) (by omega) (by omega))

theorem blockCode_refl {A : Type} (f : (Int → A) → Bool) (w : Int → A) (i : Int) :
    blockCode f (refl w) i = blockCode (mirrorRule f) w (-i) := by
  show f _ = f _
  congr 1
  funext d
  show w (-(i + d)) = w (-i + -d)
  congr 1
  omega

theorem blockCode_mirror_refl {A : Type} (f : (Int → A) → Bool) (w : Int → A) (i : Int) :
    blockCode (mirrorRule f) (refl w) i = blockCode f w (-i) := by
  show f _ = f _
  congr 1
  funext d
  show w (-(i + -d)) = w (-i + d)
  congr 1
  omega

/-- `loop`, mirrored: if the readout of `z0` is white right of `b`, some `p` reads all white and
agrees far to the right with some `q` that reads exactly what `z0` reads. -/
theorem loop_right (univG : List G) (huG : ∀ g, g ∈ univG) (r : Nat) (f : (Int → G) → Bool)
    (hf : Local r f) (z0 : Int → G) (b : Int) (hw : ∀ i, b < i → blockCode f z0 i = false) :
    ∃ p q : Int → G, ∃ E : Int, (∀ i, blockCode f p i = false) ∧
      blockCode f q = blockCode f z0 ∧ ∀ c, E < c → p c = q c := by
  obtain ⟨x, z, D, hx, hz, hxz⟩ := loop univG huG r (mirrorRule f) (local_mirror hf) (refl z0) (-b)
    (fun i hi => by rw [blockCode_mirror_refl]; exact hw _ (by omega))
  refine ⟨refl x, refl z, -D, fun i => ?_, ?_, fun c hc => hxz (-c) (by omega)⟩
  · rw [blockCode_refl]; exact hx _
  · funext i
    rw [blockCode_refl, hz, blockCode_mirror_refl, Int.neg_neg]

end Loop

/-! ## Writing patterns on intervals, and the hypothesis -/

section Write

variable {A : Type}

/-- `y` with the pattern `e i` written on the interval `[Lo i, Hi i]` for every `i < N` in `S`.
(The pattern `e i` is given in absolute cells: cell `c` gets `e i c`.) -/
def writeOn (y : Int → A) (Lo Hi : Nat → Int) (e : Nat → Int → A) (S : Nat → Bool) :
    Nat → Int → A
  | 0 => y
  | N + 1 => fun c =>
      if S N = true ∧ Lo N ≤ c ∧ c ≤ Hi N then e N c else writeOn y Lo Hi e S N c

theorem writeOn_succ (y : Int → A) (Lo Hi : Nat → Int) (e : Nat → Int → A) (S : Nat → Bool)
    (N : Nat) (c : Int) : writeOn y Lo Hi e S (N + 1) c =
      if S N = true ∧ Lo N ≤ c ∧ c ≤ Hi N then e N c else writeOn y Lo Hi e S N c := rfl

/-- Two backgrounds that agree at `c` still agree there after the same writes. -/
theorem writeOn_congr {x z : Int → A} {Lo Hi : Nat → Int} {e : Nat → Int → A} {S : Nat → Bool}
    {c : Int} (h : x c = z c) : ∀ N, writeOn x Lo Hi e S N c = writeOn z Lo Hi e S N c
  | 0 => h
  | N + 1 => by
    rw [writeOn_succ, writeOn_succ, writeOn_congr h N]

/-- Off the written intervals nothing changes. -/
theorem writeOn_out {y : Int → A} {Lo Hi : Nat → Int} {e : Nat → Int → A} {S : Nat → Bool}
    {c : Int} : ∀ N, (∀ i, i < N → S i = true → ¬(Lo i ≤ c ∧ c ≤ Hi i)) →
      writeOn y Lo Hi e S N c = y c
  | 0, _ => rfl
  | N + 1, h => by
    rw [writeOn_succ, ite_eq_right (fun hh => h N (Nat.lt_succ_self N) hh.1 hh.2)]
    exact writeOn_out N (fun i hi => h i (by omega))

/-- On interval `i` (ordered intervals) the cell carries the pattern if `i ∈ S`, else `y`. -/
theorem writeOn_at {y : Int → A} {Lo Hi : Nat → Int} {e : Nat → Int → A} {S : Nat → Bool}
    {i : Nat} {c : Int} : ∀ N, (∀ a b, a < b → b < N → Hi a < Lo b) → i < N → Lo i ≤ c →
      c ≤ Hi i → writeOn y Lo Hi e S N c = if S i = true then e i c else y c
  | 0, _, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | N + 1, hord, hi, h1, h2 => by
    rw [writeOn_succ]
    by_cases hiN : i = N
    · subst hiN
      by_cases hS : S i = true
      · rw [ite_eq_left ⟨hS, h1, h2⟩, ite_eq_left hS]
      · rw [ite_eq_right (fun hh => hS hh.1), ite_eq_right hS]
        exact writeOn_out i (fun a ha _ hh => by
          have := hord a i ha (Nat.lt_succ_self i); omega)
    · have hiN' : i < N := by omega
      have hno : ¬(S N = true ∧ Lo N ≤ c ∧ c ≤ Hi N) := fun hh => by
        have := hord i N hiN' (Nat.lt_succ_self N); omega
      rw [ite_eq_right hno]
      exact writeOn_at N (fun a b hab hb => hord a b hab (by omega)) hiN' h1 h2

/-- The largest member below `M` of a nonempty set. -/
theorem exists_max (S : Nat → Bool) : ∀ M, (∃ i, i < M ∧ S i = true) →
    ∃ t, t < M ∧ S t = true ∧ ∀ i, t < i → i < M → S i = false
  | 0, ⟨_, hi, _⟩ => absurd hi (Nat.not_lt_zero _)
  | M + 1, ⟨i, hi, hSi⟩ => by
    by_cases hM : S M = true
    · exact ⟨M, Nat.lt_succ_self M, hM, fun i' h1 h2 => by omega⟩
    · have hiM : i < M := by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · exact h
        · subst h; exact absurd hSi hM
      obtain ⟨t, ht, hSt, hmax⟩ := exists_max S M ⟨i, hiM, hSi⟩
      refine ⟨t, by omega, hSt, fun i' h1 h2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
      · exact hmax i' h1 h
      · subst h; simpa using hM

/-- The window `u` (cells `-r .. r`) written into the constant row of `a`. -/
def writeWin (r : Nat) (u : Int → A) (a : A) : Int → A :=
  fun i => if -(r : Int) ≤ i ∧ i ≤ r then u i else a

/-- At cell `0` the code reads the written window. -/
theorem code_writeWin_zero {B : Type} {r : Nat} {f : (Int → A) → B} (hf : Local r f)
    (u : Int → A) (a : A) : blockCode f (writeWin r u a) 0 = f u := by
  apply hf
  intro j h1 h2
  show (if -(r : Int) ≤ 0 + j ∧ 0 + j ≤ r then u (0 + j) else a) = u j
  rw [Int.zero_add, ite_eq_left ⟨h1, h2⟩]

/-- Off `[-2r, 2r]` the code reads the constant window. -/
theorem code_writeWin_far {B : Type} {r : Nat} {f : (Int → A) → B} (hf : Local r f)
    (u : Int → A) (a : A) (i : Int) (hi : i < -(2 * (r : Int)) ∨ 2 * (r : Int) < i) :
    blockCode f (writeWin r u a) i = f (fun _ => a) := by
  apply hf
  intro j h1 h2
  show (if -(r : Int) ≤ i + j ∧ i + j ≤ r then u (i + j) else a) = a
  rw [ite_eq_right (by omega)]

/-- Edit cancellation: for every time `n`, every read window `[c - r, c + r]`, every two
backgrounds `x, z` that agree on the edited cells, and every two pattern families `P, Q` on `M`
ordered intervals with gaps of more than `g` cells, some nonempty set `S` of the intervals, written
into any of the four rows (`x` or `z`, with `P` or `Q`), leaves `F ^ n` unchanged on the window.
`M` and `g` do not depend on `n`, `c`, the backgrounds or the patterns. -/
def EditCancel (F : (Int → A) → (Int → A)) (r M g : Nat) : Prop :=
  ∀ (n : Nat) (c : Int) (x z : Int → A) (Lo Hi : Nat → Int) (P Q : Nat → Int → A),
    (∀ i m, i < m → m < M → Hi i + (g : Int) < Lo m) →
    (∀ i, i < M → ∀ b, Lo i ≤ b → b ≤ Hi i → x b = z b) →
    ∃ S : Nat → Bool, (∃ i, i < M ∧ S i = true) ∧
      ∀ y, (y = x ∨ y = z) → ∀ e, (e = P ∨ e = Q) → ∀ d : Int, -(r : Int) ≤ d → d ≤ r →
        iter F n (writeOn y Lo Hi e S M) (c + d) = iter F n y (c + d)

end Write

/-! ## Sources with edit cancellation -/

section Cancel

variable {A : Type}

/-- The clash. Given a left pair (`x` reads all white, `z` reads white left of `j` and black at `j`,
they agree far to the left) and a right pair (`p` reads all white, `q` reads white right of `k0`
and black at `k0`, they agree far to the right), Rule 30 is not a factor of a source `F` with edit
cancellation through `blockCode f`. -/
theorem core_cancel (F : (Int → A) → (Int → A)) (r : Nat) (f : (Int → A) → Bool)
    (hf : Local r f) (M g : Nat) (hcancel : EditCancel F r M g)
    (hcomm : ∀ x, blockCode f (F x) = rule30 (blockCode f x))
    (x z p q : Int → A) (D E j k0 : Int)
    (hx : ∀ i, blockCode f x i = false)
    (hz1 : ∀ i, i < j → blockCode f z i = false) (hz2 : blockCode f z j = true)
    (hxz : ∀ c, c < D → x c = z c)
    (hp : ∀ i, blockCode f p i = false)
    (hq1 : ∀ i, k0 < i → blockCode f q i = false) (hq2 : blockCode f q k0 = true)
    (hpq : ∀ c, E < c → p c = q c) : False := by
  obtain ⟨D', hD'1, hD'2⟩ : ∃ D', D' ≤ j ∧ ∀ c, c < D' → x c = z c :=
    ⟨min D j, Int.min_le_right D j, fun c hc => hxz c (by omega)⟩
  obtain ⟨E', hE'1, hE'2⟩ : ∃ E', k0 ≤ E' ∧ ∀ c, E' < c → p c = q c :=
    ⟨max E k0, Int.le_max_right E k0, fun c hc => hpq c (by omega)⟩
  clear hxz hpq
  -- choices: the intervals (from `M` and `g`), then `n`
  obtain ⟨K, hK⟩ : ∃ K : Int, K = E' - k0 + 3 * r + 1 + g := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by omega
  obtain ⟨B0, hB0⟩ : ∃ B0 : Int, B0 = D' - 4 * r - E' - 1 - 2 * (K * M) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : Int, X = k0 + B0 - (j - 1) := ⟨_, rfl⟩
  have hX2 := Int.emod_add_mul_ediv X 2
  have hX20 := Int.emod_nonneg X (by decide : (2 : Int) ≠ 0)
  have hX21 := Int.emod_lt_of_pos X (by decide : (0 : Int) < 2)
  obtain ⟨B, hB⟩ : ∃ B : Int, B = B0 - X % 2 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Int, e = -(X / 2) := ⟨_, rfl⟩
  have hpar : k0 + B = j - 1 - 2 * e := by omega
  obtain ⟨sh, hsh⟩ : ∃ sh : Nat → Int, ∀ m, sh m = B + 2 * (K * (m : Int)) := ⟨_, fun _ => rfl⟩
  obtain ⟨Lo, hLo⟩ : ∃ Lo : Nat → Int, ∀ m, Lo m = k0 + sh m - r := ⟨_, fun _ => rfl⟩
  obtain ⟨Hi, hHi⟩ : ∃ Hi : Nat → Int, ∀ m, Hi m = E' + sh m + 2 * r := ⟨_, fun _ => rfl⟩
  have hmono : ∀ i m : Nat, i < m → Hi i + (g : Int) < Lo m := by
    intro i m him
    have h1 := Int.mul_le_mul_of_nonneg_left (show (i : Int) + 1 ≤ m by omega) hK0
    rw [Int.mul_add, Int.mul_one] at h1
    have := hsh i; have := hsh m; have := hLo m; have := hHi i
    omega
  have hright : ∀ m : Nat, m ≤ M → Hi m < D' - 2 * r := by
    intro m hm
    have h1 := Int.mul_le_mul_of_nonneg_left (show (m : Int) ≤ M by omega) hK0
    have := hsh m; have := hHi m
    omega
  have hKm0 : ∀ m : Nat, 0 ≤ K * (m : Int) := fun m => Int.mul_nonneg hK0 (Int.natCast_nonneg m)
  have he0 : K * (M : Int) ≤ e := by
    have := hsh M; have := hHi M; have := hright M (Nat.le_refl M)
    omega
  obtain ⟨n, hn⟩ : ∃ n : Nat, (n : Int) = e + 1 := ⟨e.toNat + 1, by have := hKm0 M; omega⟩
  -- the patterns: shifted copies of `q` and `p`
  obtain ⟨Qc, hQc⟩ : ∃ Qc : Nat → Int → A, ∀ m c, Qc m c = q (c - sh m) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Pc, hPc⟩ : ∃ Pc : Nat → Int → A, ∀ m c, Pc m c = p (c - sh m) := ⟨_, fun _ _ => rfl⟩
  have hord : ∀ i m, i < m → m < M → Hi i + (g : Int) < Lo m := fun i m h _ => hmono i m h
  have hord' : ∀ i m, i < m → m < M → Hi i < Lo m := fun i m h _ => by
    have := hmono i m h; omega
  have hagr : ∀ i, i < M → ∀ b, Lo i ≤ b → b ≤ Hi i → x b = z b := fun i hi b _ hb =>
    hD'2 b (by have := hright i (by omega); omega)
  -- edit cancellation picks the intervals to write
  obtain ⟨S, hSne, hS⟩ := hcancel n (j - n) x z Lo Hi Pc Qc hord hagr
  obtain ⟨t, htM, hSt, hmax⟩ := exists_max S M hSne
  -- right of `D' - 2r` the writes change nothing
  have hfar : ∀ (y : Int → A) (w : Nat → Int → A) (c : Int), D' - 2 * r ≤ c →
      writeOn y Lo Hi w S M c = y c := fun y w c hc =>
    writeOn_out M (fun i hi _ hh => by have := hright i (by omega); omega)
  -- the readout rows before the steps
  have hpair : ∀ w : Nat → Int → A, (w = Pc ∨ w = Qc) →
      ∀ s' : Nat, s' < n → iter rule30 s' (blockCode f (writeOn x Lo Hi w S M))
        (j - 1 - (s' : Int)) = false := by
    intro w hw
    have hagree : ∀ i, i < j → blockCode f (writeOn x Lo Hi w S M) i =
        blockCode f (writeOn z Lo Hi w S M) i := by
      intro i hi
      by_cases hiD : i + r < D'
      · exact hf _ _ (fun d h1 h2 => writeOn_congr (hD'2 _ (by omega)) M)
      · have e1 : blockCode f (writeOn x Lo Hi w S M) i = blockCode f x i :=
          hf _ _ (fun d h1 h2 => hfar x w _ (by omega))
        have e2 : blockCode f (writeOn z Lo Hi w S M) i = blockCode f z i :=
          hf _ _ (fun d h1 h2 => hfar z w _ (by omega))
        rw [e1, e2, hx, hz1 i hi]
    have hu : iter rule30 n (blockCode f (writeOn x Lo Hi w S M)) (j - n) = false := by
      rw [← iter_factor (blockCode f) F rule30 hcomm n]
      have hr : blockCode f (iter F n (writeOn x Lo Hi w S M)) (j - n) =
          blockCode f (iter F n x) (j - n) :=
        hf _ _ (fun d h1 h2 => hS x (Or.inl rfl) w hw d h1 h2)
      rw [hr, iter_factor (blockCode f) F rule30 hcomm n]
      exact white _ hx n _
    have hv : iter rule30 n (blockCode f (writeOn z Lo Hi w S M)) (j - n) = true := by
      rw [← iter_factor (blockCode f) F rule30 hcomm n]
      have hr : blockCode f (iter F n (writeOn z Lo Hi w S M)) (j - n) =
          blockCode f (iter F n z) (j - n) :=
        hf _ _ (fun d h1 h2 => hS z (Or.inr rfl) w hw d h1 h2)
      rw [hr, iter_factor (blockCode f) F rule30 hcomm n]
      exact (front _ j hz1 hz2 n).2
    exact corridor n _ _ j hagree (by rw [hu, hv]; decide)
  have hcu := hpair Qc (Or.inr rfl)
  have hcu' := hpair Pc (Or.inl rfl)
  -- the clash on the last written interval `t`
  obtain ⟨σ, hσ⟩ : ∃ σ : Nat, (σ : Int) = e - K * t := by
    have := hsh t; have := hHi t; have := hright t (by omega)
    exact ⟨(e - K * t).toNat, by omega⟩
  have hσn : σ < n := by have := hKm0 t; omega
  obtain ⟨k, hk⟩ : ∃ k : Int, k = k0 + sh t := ⟨_, rfl⟩
  have hkσ : k = j - 1 - 2 * (σ : Int) := by have := hsh t; omega
  have hval : ∀ (y : Int → A) (w : Nat → Int → A) (c : Int), Lo t ≤ c →
      writeOn y Lo Hi w S M c = if c ≤ Hi t then w t c else y c := by
    intro y w c hc
    by_cases hcH : c ≤ Hi t
    · rw [ite_eq_left hcH, writeOn_at M hord' htM hc hcH, ite_eq_left hSt]
    · rw [ite_eq_right hcH]
      apply writeOn_out M
      intro i hi hSi hh
      rcases Nat.lt_trichotomy i t with h | h | h
      · have := hord' i t h htM; omega
      · subst h; omega
      · rw [hmax i h hi] at hSi; exact absurd hSi (by decide)
  have hLt := hLo t
  have hHt := hHi t
  -- the readouts at `k`
  have hk1 : blockCode f (writeOn x Lo Hi Qc S M) k = true := by
    rw [← hq2]
    exact hf _ _ (fun d h1 h2 => by
      show writeOn x Lo Hi Qc S M (k + d) = q (k0 + d)
      rw [hval x Qc _ (by omega)]
      simp only [show k + d ≤ Hi t by omega, ↓reduceIte]
      rw [hQc]; congr 1; omega)
  have hk2 : blockCode f (writeOn x Lo Hi Pc S M) k = false := by
    rw [← hp k0]
    exact hf _ _ (fun d h1 h2 => by
      show writeOn x Lo Hi Pc S M (k + d) = p (k0 + d)
      rw [hval x Pc _ (by omega)]
      simp only [show k + d ≤ Hi t by omega, ↓reduceIte]
      rw [hPc]; congr 1; omega)
  have hagree : ∀ i, k - (σ : Int) + σ < i → i ≤ k + (σ : Int) + σ →
      blockCode f (writeOn x Lo Hi Qc S M) i = blockCode f (writeOn x Lo Hi Pc S M) i := by
    intro i hi1 hi2
    by_cases hiH : i + r ≤ Hi t
    · have e1 : blockCode f (writeOn x Lo Hi Qc S M) i = blockCode f q (i - sh t) :=
        hf _ _ (fun d h1 h2 => by
          show writeOn x Lo Hi Qc S M (i + d) = q (i - sh t + d)
          rw [hval x Qc _ (by omega)]
          simp only [show i + d ≤ Hi t by omega, ↓reduceIte]
          rw [hQc]; congr 1; omega)
      have e2 : blockCode f (writeOn x Lo Hi Pc S M) i = blockCode f p (i - sh t) :=
        hf _ _ (fun d h1 h2 => by
          show writeOn x Lo Hi Pc S M (i + d) = p (i - sh t + d)
          rw [hval x Pc _ (by omega)]
          simp only [show i + d ≤ Hi t by omega, ↓reduceIte]
          rw [hPc]; congr 1; omega)
      rw [e1, e2, hp, hq1 _ (by omega)]
    · exact hf _ _ (fun d h1 h2 => by
        show writeOn x Lo Hi Qc S M (i + d) = writeOn x Lo Hi Pc S M (i + d)
        rw [hval x Qc _ (by omega), hval x Pc _ (by omega)]
        split
        · rw [hQc, hPc]; exact (hE'2 _ (by omega)).symm
        · rfl)
  have hlp := left_perm σ _ _ (k + σ) (fun i h1 h2 => hagree i (by omega) (by omega))
  rw [show k + (σ : Int) - σ = k by omega, hk1, hk2,
    show k + (σ : Int) = j - 1 - σ by omega, hcu σ hσn, hcu' σ hσn] at hlp
  exact absurd hlp (by decide)

/-- If `F` (any map on configurations over a finite alphabet `A`) has edit
cancellation and `blockCode f ∘ F = rule30 ∘ blockCode f` for a local rule `f` of radius `r`, the
image of `blockCode f` holds no row with a finite, nonzero number of black cells. -/
theorem no_finite_row_of_cancel (univA : List A) (huA : ∀ a, a ∈ univA)
    (F : (Int → A) → (Int → A)) (r : Nat) (f : (Int → A) → Bool) (hf : Local r f)
    (M g : Nat) (hcancel : EditCancel F r M g)
    (hcomm : ∀ x, blockCode f (F x) = rule30 (blockCode f x))
    (y : Int → Bool) (hfin : ∃ a b, ∀ i, y i = true → a ≤ i ∧ i ≤ b) (hne : ∃ i, y i = true) :
    ¬ ∃ z0, blockCode f z0 = y := by
  rintro ⟨z0, rfl⟩
  obtain ⟨a, b, hab⟩ := hfin
  obtain ⟨i0, hi0⟩ := hne
  obtain ⟨⟨j, hj, hj'⟩, ⟨k, hk, hk'⟩⟩ := first_last _ a b hab i0 hi0
  obtain ⟨x, z, D, hx, hz, hxz⟩ := loop univA huA r f hf z0 j hj'
  obtain ⟨p, q, E, hp, hq, hpq⟩ := loop_right univA huA r f hf z0 k hk'
  exact core_cancel F r f hf M g hcancel hcomm x z p q D E j k hx
    (fun i hi => by rw [hz]; exact hj' i hi) (by rw [hz]; exact hj) hxz hp
    (fun i hi => by rw [hq]; exact hk' i hi) (by rw [hq]; exact hk) hpq

/-- Every window reads white, under the hypotheses of `cancel_code_all_white`. -/
theorem cancel_local_all_white (univA : List A) (huA : ∀ a, a ∈ univA) (a0 : A)
    (F : (Int → A) → (Int → A)) (r : Nat) (f : (Int → A) → Bool) (hf : Local r f)
    (M g : Nat) (hcancel : EditCancel F r M g)
    (hcomm : ∀ x, blockCode f (F x) = rule30 (blockCode f x)) (u : Int → A) : f u = false := by
  have noRow := no_finite_row_of_cancel univA huA F r f hf M g hcancel hcomm
  -- The constant row of `a0` does not read black.
  have hA : f (fun _ => a0) = false := by
    cases hc : f (fun _ => a0)
    · rfl
    · exfalso
      by_cases hex : ∃ u1, f u1 = false
      · obtain ⟨u1, hu1⟩ := hex
        let x := writeWin r u1 a0
        have hfar : ∀ i, (i < -(2 * (r : Int)) ∨ 2 * (r : Int) < i) → blockCode f x i = true :=
          fun i hi => by rw [code_writeWin_far hf u1 a0 i hi, hc]
        have h0 : blockCode f x 0 = false := by rw [code_writeWin_zero hf, hu1]
        apply noRow (rule30 (blockCode f x))
        · refine ⟨-(2 * (r : Int)) - 1, 2 * (r : Int) + 1, fun i hi => ?_⟩
          apply Classical.byContradiction
          intro hn
          have e1 := hfar (i - 1) (by omega)
          have e2 := hfar i (by omega)
          have e3 := hfar (i + 1) (by omega)
          rw [rule30_apply, e1, e2, e3] at hi
          exact absurd hi (by decide)
        · exact rule30_has_black _ (-(2 * (r : Int)) - 1) 0 (hfar _ (by omega)) h0 (by omega)
        · exact ⟨F x, hcomm x⟩
      · have hall : ∀ u1, f u1 = true := fun u1 => by
          cases h : f u1
          · exact absurd ⟨u1, h⟩ hex
          · rfl
        have h := congrFun (hcomm (fun _ => a0)) 0
        rw [rule30_apply] at h
        have e : ∀ x i, blockCode f x i = true := fun x i => hall _
        rw [e, e, e, e] at h
        exact absurd h (by decide)
  -- So it reads white, and no window reads black.
  cases hu : f u
  · rfl
  · exfalso
    let x := writeWin r u a0
    apply noRow (blockCode f x)
    · refine ⟨-(2 * (r : Int)), 2 * (r : Int), fun i hi => ?_⟩
      apply Classical.byContradiction
      intro hn
      rw [code_writeWin_far hf u a0 i (by omega), hA] at hi
      exact absurd hi (by decide)
    · exact ⟨0, by rw [code_writeWin_zero hf, hu]⟩
    · exact ⟨x, rfl⟩

/-- If `F` (any map on configurations over a finite nonempty alphabet `A`) has edit
cancellation and `blockCode f ∘ F = rule30 ∘ blockCode f` for a local rule `f` of radius `r`, then
`blockCode f x` is all white for every `x`. -/
theorem cancel_code_all_white (univA : List A) (huA : ∀ a, a ∈ univA) (a0 : A)
    (F : (Int → A) → (Int → A)) (r : Nat) (f : (Int → A) → Bool) (hf : Local r f)
    (M g : Nat) (hcancel : EditCancel F r M g)
    (hcomm : ∀ x, blockCode f (F x) = rule30 (blockCode f x)) :
    ∀ x i, blockCode f x i = false := fun _ _ =>
  cancel_local_all_white univA huA a0 F r f hf M g hcancel hcomm _

/-- Rule 30 is not a factor of a source with edit cancellation through a code with a black cell. -/
theorem rule30_not_factor_of_black (univA : List A) (huA : ∀ a, a ∈ univA) (a0 : A)
    (F : (Int → A) → (Int → A)) (r : Nat) (f : (Int → A) → Bool) (hf : Local r f)
    (M g : Nat) (hcancel : EditCancel F r M g)
    (hblack : ∃ x i, blockCode f x i = true) :
    ¬ ∀ x, blockCode f (F x) = rule30 (blockCode f x) := by
  intro hcomm
  obtain ⟨x, i, h⟩ := hblack
  rw [cancel_code_all_white univA huA a0 F r f hf M g hcancel hcomm x i] at h
  exact absurd h (by decide)

end Cancel

/-! ## Group rules -/

section Group

variable {G : Type} {mul : G → G → G} {one : G} {inv : G → G}

/-- If `phi ^ n w` is trivial at cell `b`, then `F ^ n (v w)` and `F ^ n v` agree at `b`. -/
theorem iter_affine_cell (L : IsGroup mul one inv) {phi : (Int → G) → (Int → G)}
    (hphi : ∀ x y, phi (fun i => mul (x i) (y i)) = fun i => mul (phi x i) (phi y i))
    (cc : Int → G) (n : Nat) (v w vw : Int → G) (hvw : ∀ i, vw i = mul (v i) (w i)) (b : Int)
    (hw : iter phi n w b = one) :
    iter (affine (fun x y i => mul (x i) (y i)) phi cc) n vw b =
      iter (affine (fun x y i => mul (x i) (y i)) phi cc) n v b := by
  have e : vw = (fun (x y : Int → G) i => mul (x i) (y i)) v w := funext hvw
  subst e
  rw [iter_affine (L.pi Int) hphi cc n ((fun (x y : Int → G) i => mul (x i) (y i)) v w),
    iter_affine (L.pi Int) hphi cc n v,
    iter_hom (mul := fun (x y : Int → G) i => mul (x i) (y i)) hphi n]
  show mul _ (mul (iter phi n v b) (iter phi n w b)) = mul _ (iter phi n v b)
  rw [hw, L.mul_one]

/-- The prefix pigeonhole: every map `x ↦ cc · phi x` (`phi` an endomorphism of the pointwise
group `Int → G`, `G` finite, `cc` any configuration) has edit cancellation with
`M = |G| ^ (2 (2r + 1))` and any gap. -/
theorem group_cancel (L : IsGroup mul one inv) (univG : List G) (huG : ∀ g, g ∈ univG)
    {phi : (Int → G) → (Int → G)}
    (hphi : ∀ x y, phi (fun i => mul (x i) (y i)) = fun i => mul (phi x i) (phi y i))
    (cc : Int → G) (r g : Nat) :
    EditCancel (affine (fun x y i => mul (x i) (y i)) phi cc) r
      (funs univG (2 * (2 * r + 1))).length g := by
  intro n c x z Lo Hi P Q hord hxz
  have hord' : ∀ i m, i < m → m < (funs univG (2 * (2 * r + 1))).length → Hi i < Lo m :=
    fun i m h hm => by have := hord i m h hm; omega
  -- prefix writes on `x`
  obtain ⟨T, hT⟩ : ∃ T : (Nat → Int → G) → Nat → Int → G, ∀ e m, T e m =
      writeOn x Lo Hi e (fun i => decide (i < m)) (funs univG (2 * (2 * r + 1))).length :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨gg, hgg⟩ : ∃ gg : Nat → (Fin (2 * (2 * r + 1)) → G), ∀ m k, gg m k =
      if k.val < 2 * r + 1 then iter phi n (T Q m) (c - r + (k.val : Int))
      else iter phi n (T P m) (c - r + ((k.val - (2 * r + 1) : Nat) : Int)) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨s, t, hst, htM, hgst⟩ := pigeon_le (funs univG (2 * (2 * r + 1))) gg
    (fun m => mem_funs univG huG _ _)
  have hWQ : ∀ d : Int, -(r : Int) ≤ d → d ≤ r →
      iter phi n (T Q s) (c + d) = iter phi n (T Q t) (c + d) := by
    intro d h1 h2
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ d + r by omega)
    have h := congrFun hgst ⟨k, by omega⟩
    rw [hgg, hgg] at h
    simp only [show k < 2 * r + 1 by omega, ↓reduceIte] at h
    rw [show c + d = c - r + (k : Int) by omega]
    exact h
  have hWP : ∀ d : Int, -(r : Int) ≤ d → d ≤ r →
      iter phi n (T P s) (c + d) = iter phi n (T P t) (c + d) := by
    intro d h1 h2
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ d + r by omega)
    have h := congrFun hgst ⟨k + (2 * r + 1), by omega⟩
    rw [hgg, hgg] at h
    simp only [show ¬(k + (2 * r + 1) < 2 * r + 1) by omega, ↓reduceIte,
      Nat.add_sub_cancel] at h
    rw [show c + d = c - r + (k : Int) by omega]
    exact h
  refine ⟨fun i => decide (s ≤ i ∧ i < t), ⟨s, by omega, decide_eq_true ⟨Nat.le_refl s, hst⟩⟩, ?_⟩
  intro y hy e he d h1 h2
  have hyx : ∀ i, i < (funs univG (2 * (2 * r + 1))).length → ∀ b, Lo i ≤ b → b ≤ Hi i →
      x b = y b := by
    rcases hy with rfl | rfl
    · exact fun _ _ _ _ _ => rfl
    · exact hxz
  have hWe : ∀ d : Int, -(r : Int) ≤ d → d ≤ r →
      iter phi n (T e s) (c + d) = iter phi n (T e t) (c + d) := by
    rcases he with rfl | rfl
    · exact hWP
    · exact hWQ
  -- the written row is `y` times the edit `(T e s)⁻¹ (T e t)`
  have key : ∀ b, writeOn y Lo Hi e (fun i => decide (s ≤ i ∧ i < t))
      (funs univG (2 * (2 * r + 1))).length b = mul (y b) (mul (inv (T e s b)) (T e t b)) := by
    intro b
    rw [hT, hT]
    by_cases hin : ∃ i, i < (funs univG (2 * (2 * r + 1))).length ∧ Lo i ≤ b ∧ b ≤ Hi i
    · obtain ⟨i, hiM, hb1, hb2⟩ := hin
      rw [writeOn_at _ hord' hiM hb1 hb2, writeOn_at _ hord' hiM hb1 hb2,
        writeOn_at _ hord' hiM hb1 hb2, ← hyx i hiM b hb1 hb2]
      by_cases his : i < s
      · simp only [show decide (s ≤ i ∧ i < t) = false from decide_eq_false (by omega),
          show decide (i < s) = true from decide_eq_true his,
          show decide (i < t) = true from decide_eq_true (by omega), ↓reduceIte,
          Bool.false_eq_true]
        rw [L.inv_mul, L.mul_one]
      · by_cases hit : i < t
        · simp only [show decide (s ≤ i ∧ i < t) = true from decide_eq_true (by omega),
            show decide (i < s) = false from decide_eq_false his,
            show decide (i < t) = true from decide_eq_true hit, ↓reduceIte,
            Bool.false_eq_true]
          rw [← L.mul_assoc, L.mul_inv, L.one_mul]
        · simp only [show decide (s ≤ i ∧ i < t) = false from decide_eq_false (by omega),
            show decide (i < s) = false from decide_eq_false his,
            show decide (i < t) = false from decide_eq_false hit, ↓reduceIte,
            Bool.false_eq_true]
          rw [L.inv_mul, L.mul_one]
    · have hout : ∀ (S' : Nat → Bool), ∀ i, i < (funs univG (2 * (2 * r + 1))).length →
          S' i = true → ¬(Lo i ≤ b ∧ b ≤ Hi i) := fun _ i hi _ hh => hin ⟨i, hi, hh.1, hh.2⟩
      rw [writeOn_out _ (hout _), writeOn_out _ (hout _), writeOn_out _ (hout _),
        L.inv_mul, L.mul_one]
  exact iter_affine_cell L hphi cc n y _ _ key (c + d)
    (by rw [iter_edit L hphi n _ _ _ (fun _ => rfl), hWe d h1 h2, L.inv_mul])

/-- For every map `x ↦ cc · phi x` (`G` a finite group, `phi` any endomorphism of the
pointwise group `Int → G`, `cc` any configuration) and every local `f` of radius `r` with
`blockCode f ∘ F = rule30 ∘ blockCode f`, `blockCode f x` is all white for every `x`. -/
theorem group_code_all_white (L : IsGroup mul one inv) (univG : List G)
    (huG : ∀ g, g ∈ univG) {phi : (Int → G) → (Int → G)}
    (hphi : ∀ x y, phi (fun i => mul (x i) (y i)) = fun i => mul (phi x i) (phi y i))
    (cc : Int → G) (r : Nat) (f : (Int → G) → Bool) (hf : Local r f)
    (hcomm : ∀ x, blockCode f (affine (fun x y i => mul (x i) (y i)) phi cc x) =
      rule30 (blockCode f x)) :
    ∀ x i, blockCode f x i = false :=
  cancel_code_all_white univG huG one _ r f hf _ 0 (group_cancel L univG huG hphi cc r 0) hcomm

/-- Rule 30 is not a factor of `x ↦ cc · phi x` through a code with a black cell. -/
theorem group_not_factor_of_black (L : IsGroup mul one inv) (univG : List G)
    (huG : ∀ g, g ∈ univG) {phi : (Int → G) → (Int → G)}
    (hphi : ∀ x y, phi (fun i => mul (x i) (y i)) = fun i => mul (phi x i) (phi y i))
    (cc : Int → G) (r : Nat) (f : (Int → G) → Bool) (hf : Local r f)
    (hblack : ∃ x i, blockCode f x i = true) :
    ¬ ∀ x, blockCode f (affine (fun x y i => mul (x i) (y i)) phi cc x) =
      rule30 (blockCode f x) :=
  rule30_not_factor_of_black univG huG one _ r f hf _ 0 (group_cancel L univG huG hphi cc r 0)
    hblack

end Group

end Ruliology.CellularAutomata.Rule30NoGroupCover
