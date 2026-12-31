module
public import Ruliology.CellularAutomata.Rule30Emulation
public import Ruliology.CellularAutomata.Rule30Window

/-!
# A local layer driven by the center holds only center bits

Could an extra layer beside Rule 30 help to show that the center does not repeat? Let `E` read a fixed
number of cells on each side of the center, with any values. Suppose its next value is a function of
itself and of the center at ticks `0, …, k`. If the center repeated, a layer with finitely many values
would then repeat as well. But such a layer knows nothing new: it is a function of the center at ticks
`0, …, k - 1` (`layer_finite`), and so it is constant if the function uses only the present center
(`layer_constant`). Those `k` bits do form such a layer (`center_is_layer`).

The function has to work only on rows with finitely many black cells. For the single black cell it is
enough that it works at ages `0, …, 19516`, if `E` reads at most four cells on each side and `k ≤ 5`
(`singleton_layer`). The reason is that all 2048 patterns of the 11 cells about the center occur by
then (`every_window`), which the kernel checks by running the rows.

`Rule30LocalFactor.autonomous_is_constant` is the case without a center input, on all
input blocks. Nothing is said here about a layer that remembers its past, that reads its own
neighbors, or whose law holds only from some later age on.

Proof. A row can be chosen with given cells east of the center and a given center for ever
(`Rule30Realization.realize`). Two rows that differ first at cell `j + 1` east, with the same center,
have predecessors that agree on the cells `0, …, j + 1` and have the same center. So `E` does not see
cell `j + 1`. One removes the eastern cells one by one, and then the late center bits in the same way.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30CenterLayer
set_option autoImplicit false

open Rule30Jen (rule)
open Rule30Realization (evol conf realize)

/-- `E` reads only the cells from `-r` to `r`. -/
def ReadsWithin {Y : Type} (r : Nat) (E : (Int → Bool) → Y) : Prop :=
  ∀ x y : Int → Bool, (∀ i : Int, -(r : Int) ≤ i → i ≤ r → x i = y i) → E x = E y

/-- The center at ticks `0, …, n - 1`. -/
def centerWord (n : Nat) (x : Int → Bool) : List Bool := (List.range n).map fun t => evol x t 0

theorem centerWord_eq {n : Nat} {x y : Int → Bool} (h : ∀ t, t < n → evol x t 0 = evol y t 0) :
    centerWord n x = centerWord n y :=
  List.map_congr_left fun t ht => h t (List.mem_range.1 ht)

theorem evol_after (x : Int → Bool) (t : Nat) (p : Int) : evol (evol x 1) t p = evol x (t + 1) p := by
  rw [Nat.add_comm, Rule30Emulation.evol_add]

theorem evol_near : ∀ (t : Nat) (x y : Int → Bool) (p : Int),
    (∀ i, p - t ≤ i → i ≤ p + t → x i = y i) → evol x t p = evol y t p
  | 0, _, _, p, h => h p (by omega) (by omega)
  | t + 1, x, y, p, h => by
    show rule (evol x t (p - 1)) (evol x t p) (evol x t (p + 1)) =
      rule (evol y t (p - 1)) (evol y t p) (evol y t (p + 1))
    rw [evol_near t x y (p - 1) fun i h1 h2 => h i (by omega) (by omega),
      evol_near t x y p fun i h1 h2 => h i (by omega) (by omega),
      evol_near t x y (p + 1) fun i h1 h2 => h i (by omega) (by omega)]

/-! ## A predecessor whose cell `j + 1` is white -/

/-- The cells `j + 1, j, j - 1, …` of the predecessor, solved from east to west. -/
def back (u : Int → Bool) (j : Nat) : Nat → Bool
  | 0 => false
  | 1 => false
  | n + 2 => xor (u ((j : Int) - n)) (back u j (n + 1) || back u j n)

theorem back_congr {u v : Int → Bool} {j : Nat} (h : ∀ i : Int, 1 ≤ i → i ≤ j → u i = v i) :
    ∀ n, n ≤ j + 1 → back u j n = back v j n
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, hn => by
    show xor _ _ = xor _ _
    rw [h _ (by omega) (by omega), back_congr h (n + 1) (by omega), back_congr h n (by omega)]

def east (u : Int → Bool) (j : Nat) (p : Int) : Bool :=
  if p ≤ (j : Int) + 1 then back u j ((j : Int) + 1 - p).toNat else u ((j : Int) + 1)

def drive (u : Int → Bool) (j : Nat) : Nat → Bool
  | 0 => east u j 0
  | t + 1 => evol u t 0

def pre (u : Int → Bool) (j : Nat) : Int → Bool := conf (east u j) (drive u j)

theorem pre_east (u : Int → Bool) (j : Nat) {p : Int} (hp : 0 ≤ p) : pre u j p = east u j p := by
  by_cases h : p = 0
  · subst h; exact (realize (east u j) (drive u j)).2 0
  · exact (realize (east u j) (drive u j)).1 p (by omega)

theorem pre_center (u : Int → Bool) (j t : Nat) : evol (evol (pre u j) 1) t 0 = evol u t 0 := by
  rw [evol_after]; exact (realize (east u j) (drive u j)).2 (t + 1)

theorem pre_step (u : Int → Bool) (j : Nat) {p : Int} (h1 : 1 ≤ p) (h2 : p ≤ (j : Int) + 1) :
    evol (pre u j) 1 p = u p := by
  show xor (pre u j (p - 1)) (pre u j p || pre u j (p + 1)) = u p
  rw [pre_east u j (by omega), pre_east u j (by omega), pre_east u j (by omega)]
  unfold east
  by_cases h : p = (j : Int) + 1
  · subst h
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      show ((j : Int) + 1 - ((j : Int) + 1 - 1)).toNat = 1 by omega,
      show ((j : Int) + 1 - ((j : Int) + 1)).toNat = 0 by omega]
    simp [back]
  · obtain ⟨n, hn⟩ : ∃ n : Nat, p = (j : Int) - n := ⟨((j : Int) - p).toNat, by omega⟩
    subst hn
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      show ((j : Int) + 1 - ((j : Int) - n - 1)).toNat = n + 2 by omega,
      show ((j : Int) + 1 - ((j : Int) - n)).toNat = n + 1 by omega,
      show ((j : Int) + 1 - ((j : Int) - n + 1)).toNat = n by omega]
    show xor (xor _ (_ || _)) (_ || _) = _
    exact Rule30Realization.xor_xor_cancel _ _

theorem rule_ne {a a' b d : Bool} (h : a ≠ a') : rule a b d ≠ rule a' b d := by
  revert h; cases a <;> cases a' <;> cases b <;> cases d <;> decide

/-- The cells `1, …, j` and the center at ticks `0, …, j` fix the cells `-j, …, j`. -/
theorem west_fixed {u v : Int → Bool} {j : Nat} (he : ∀ i : Int, 1 ≤ i → i ≤ j → u i = v i)
    (hc : ∀ t, t ≤ j → evol u t 0 = evol v t 0) :
    ∀ m : Nat, m ≤ j → ∀ p : Int, -(m : Int) ≤ p → p ≤ j → u p = v p := by
  intro m
  induction m with
  | zero =>
    intro _ p h1 h2
    by_cases h : p = 0
    · subst h; exact hc 0 (Nat.zero_le _)
    · exact he p (by omega) h2
  | succ m ih =>
    intro hm p h1 h2
    by_cases h : p = -((m + 1 : Nat) : Int)
    · subst h
      apply Classical.byContradiction
      intro ne
      -- a first difference in the west reaches the center after `m + 1` ticks
      have flip : ∀ s : Nat, s ≤ m + 1 →
          (∀ q : Int, q = -((m + 1 : Nat) : Int) + s → evol u s q ≠ evol v s q) ∧
          ∀ q : Int, -((m + 1 : Nat) : Int) + s < q → q ≤ (j : Int) - s →
            evol u s q = evol v s q := by
        intro s
        induction s with
        | zero =>
          intro _
          refine ⟨fun q hq => ?_, fun q q1 q2 => ih (by omega) q (by omega) (by omega)⟩
          rw [show q = -((m + 1 : Nat) : Int) by omega]
          exact ne
        | succ s ihs =>
          intro hs
          obtain ⟨a, b⟩ := ihs (by omega)
          refine ⟨fun q hq => ?_, fun q q1 q2 => ?_⟩
          · show rule _ _ _ ≠ rule _ _ _
            rw [b q (by omega) (by omega), b (q + 1) (by omega) (by omega)]
            exact rule_ne (a (q - 1) (by omega))
          · show rule _ _ _ = rule _ _ _
            rw [b (q - 1) (by omega) (by omega), b q (by omega) (by omega),
              b (q + 1) (by omega) (by omega)]
      exact (flip (m + 1) (Nat.le_refl _)).1 0 (by omega) (hc (m + 1) hm)
    · exact ih (by omega) p (by omega) h2

/-! ## The theorem -/

section
variable {Y : Type} {r k : Nat} {E : (Int → Bool) → Y} {G : Y → List Bool → Y}

/-- The same cells `1, …, j` and the same center for ever give the same value. -/
theorem forget_east (reads : ReadsWithin r E)
    (law : ∀ x, E (evol x 1) = G (E x) (centerWord (k + 1) x)) :
    ∀ n j, r ≤ j + n → ∀ u v : Int → Bool, (∀ i : Int, 1 ≤ i → i ≤ j → u i = v i) →
      (∀ t, evol u t 0 = evol v t 0) → E u = E v
  | 0, j, hj, u, v, he, hc => reads u v fun i h1 h2 =>
      west_fixed he (fun t _ => hc t) j (Nat.le_refl _) i (by omega) (by omega)
  | n + 1, j, hj, u, v, he, hc => by
    have next := forget_east reads law n (j + 1) (by omega)
    have back_to : ∀ w : Int → Bool, E (evol (pre w j) 1) = E w := fun w =>
      next _ _ (fun i h1 h2 => pre_step w j h1 (by omega)) (pre_center w j)
    have near : ∀ p : Int, 0 ≤ p → p ≤ (j : Int) + 1 → pre u j p = pre v j p := by
      intro p h1 h2
      rw [pre_east u j h1, pre_east v j h1]
      unfold east
      rw [ite_eq_left h2, ite_eq_left h2]
      exact back_congr he _ (by omega)
    have same : ∀ t, evol (pre u j) t 0 = evol (pre v j) t 0 := by
      intro t
      cases t with
      | zero => exact near 0 (by omega) (by omega)
      | succ t => rw [← evol_after, ← evol_after, pre_center, pre_center, hc]
    rw [← back_to u, ← back_to v, law, law,
      next _ _ (fun i h1 h2 => near i (by omega) (by omega)) same,
      centerWord_eq fun t _ => same t]

/-- **Only the center bits that the update has not used yet are left.** -/
theorem layer_all (reads : ReadsWithin r E)
    (law : ∀ x, E (evol x 1) = G (E x) (centerWord (k + 1) x)) :
    ∀ u v : Int → Bool, (∀ t, t < k → evol u t 0 = evol v t 0) → E u = E v := by
  have full : ∀ u v : Int → Bool, (∀ t, evol u t 0 = evol v t 0) → E u = E v := fun u v h =>
    forget_east reads law r 0 (by omega) u v (fun i h1 h2 => by omega) h
  have down : ∀ n m, r + 1 ≤ m + n → k ≤ m → ∀ u v : Int → Bool,
      (∀ t, t < m → evol u t 0 = evol v t 0) → E u = E v := by
    intro n
    induction n with
    | zero =>
      intro m hm _ u v h
      have hy := realize v fun t => evol u t 0
      refine (full u _ fun t => (hy.2 t).symm).trans (reads _ _ fun i h1 h2 => ?_)
      exact west_fixed (j := r) (fun i h1 _ => hy.1 i h1)
        (fun t ht => (hy.2 t).trans (h t (by omega))) r (Nat.le_refl _) i h1 h2
    | succ n ih =>
      intro m hm hk u v h
      let c (w : Int → Bool) : Nat → Bool | 0 => false | t + 1 => evol w t 0
      have hx := fun w => (realize (fun _ => false) (c w)).2
      have back_to : ∀ w, E (evol (conf (fun _ => false) (c w)) 1) = E w := fun w =>
        full _ _ fun t => (evol_after _ t 0).trans (hx w (t + 1))
      have same : ∀ t, t < m + 1 → evol (conf (fun _ => false) (c u)) t 0 =
          evol (conf (fun _ => false) (c v)) t 0 := by
        intro t ht
        rw [hx, hx]
        cases t with
        | zero => rfl
        | succ t => exact h t (by omega)
      rw [← back_to u, ← back_to v, law, law, ih (m + 1) (by omega) (by omega) _ _ same,
        centerWord_eq fun t ht => same t (by omega)]
  exact down (r + 1) k (by omega) (Nat.le_refl _)

/-- The law is needed only on rows that show every window of the cells `-m, …, m`. -/
theorem layer_of_dense (reads : ReadsWithin r E) (S : (Int → Bool) → Prop) {m : Nat}
    (hr : r + 1 ≤ m) (hk : k ≤ m)
    (dense : ∀ x : Int → Bool, ∃ s, S s ∧ ∀ i : Int, -(m : Int) ≤ i → i ≤ m → s i = x i)
    (law : ∀ x, S x → E (evol x 1) = G (E x) (centerWord (k + 1) x)) :
    ∀ u v : Int → Bool, (∀ t, t < k → evol u t 0 = evol v t 0) → E u = E v := by
  refine layer_all (G := G) reads fun x => ?_
  obtain ⟨s, hs, near⟩ := dense x
  rw [← reads (evol s 1) (evol x 1) fun i h1 h2 => evol_near 1 s x i fun q q1 q2 =>
      near q (by omega) (by omega),
    ← reads s x fun i h1 h2 => near i (by omega) (by omega),
    ← centerWord_eq (x := s) (y := x) fun t ht => evol_near t s x 0 fun q q1 q2 =>
      near q (by omega) (by omega)]
  exact law s hs

/-- The law on all rows with finitely many black cells is enough. -/
theorem layer_finite (reads : ReadsWithin r E)
    (law : ∀ x : Int → Bool, (∃ m : Nat, ∀ i : Int, i < -(m : Int) ∨ (m : Int) < i → x i = false) →
      E (evol x 1) = G (E x) (centerWord (k + 1) x)) :
    ∀ u v : Int → Bool, (∀ t, t < k → evol u t 0 = evol v t 0) → E u = E v := by
  refine layer_of_dense (m := r + 1 + k) reads _ (by omega) (by omega) (fun x => ?_) law
  refine ⟨fun i => decide (-((r + 1 + k : Nat) : Int) ≤ i ∧ i ≤ (r + 1 + k : Nat)) && x i,
    ⟨r + 1 + k, fun i hi => ?_⟩, fun i h1 h2 => ?_⟩
  · show (decide (-((r + 1 + k : Nat) : Int) ≤ i ∧ i ≤ (r + 1 + k : Nat)) && x i) = false
    rw [decide_eq_false (by omega), Bool.false_and]
  · simp only [decide_eq_true (And.intro h1 h2), Bool.true_and]

/-- The next `k` center bits are such a layer, so `layer_finite` is exact. -/
theorem center_is_layer (r k : Nat) (h : k ≤ r + 1) :
    ReadsWithin r (centerWord k) ∧
      ∀ x, centerWord k (evol x 1) = (fun (_ : List Bool) l => l.tail) (centerWord k x)
        (centerWord (k + 1) x) := by
  refine ⟨fun x y near => centerWord_eq fun t ht => evol_near t x y 0 fun i h1 h2 =>
    near i (by omega) (by omega), fun x => ?_⟩
  show (List.range k).map _ = ((List.range (k + 1)).map _).tail
  rw [List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
  exact List.map_congr_left fun t _ => evol_after x t 0

/-- Without lookahead the layer is constant. -/
theorem layer_constant (reads : ReadsWithin r E)
    (law : ∀ x : Int → Bool, (∃ m : Nat, ∀ i : Int, i < -(m : Int) ∨ (m : Int) < i → x i = false) →
      E (evol x 1) = G (E x) [x 0]) : ∀ u v : Int → Bool, E u = E v := fun u v =>
  layer_finite (k := 0) reads law u v fun _ h => absurd h (Nat.not_lt_zero _)
end

/-! ## The single black cell -/

open Rule30Jen (cell)
open Rule30Window (row stepRow row_testBit)
open Rule30Realization (seed evol_seed)

/-- The 11 cells `-5, …, 5` of a packed row whose center is bit `K + 5`. -/
def window (K s : Nat) : Nat := (s >>> K) % 2 ^ 11

/-- Collect the windows of `n` rows. The tests `Nat.ble 0` are true; they make the kernel
evaluate each value as it goes. -/
def collect (K : Nat) : Nat → Nat → Nat → Nat
  | 0, _, seen => seen
  | n + 1, s, seen =>
    if (Nat.ble 0 (seen ||| 1 <<< window K s) && Nat.ble 0 (stepRow s)) = true
    then collect K n (stepRow s) (seen ||| 1 <<< window K s)
    else 0

theorem collect_succ (K n s seen : Nat) :
    collect K (n + 1) s seen = collect K n (stepRow s) (seen ||| 1 <<< window K s) := by
  rw [collect, Nat.ble_eq_true_of_le (Nat.zero_le _), Nat.ble_eq_true_of_le (Nat.zero_le _)]
  rfl

theorem collect_spec (K J w : Nat) : ∀ n t seen, (collect K n (row J t) seen).testBit w = true →
    seen.testBit w = true ∨ ∃ i, t ≤ i ∧ i < t + n ∧ window K (row J i) = w
  | 0, _, _, h => Or.inl h
  | n + 1, t, seen, h => by
    rw [collect_succ] at h
    rcases collect_spec K J w n (t + 1) _ h with h | ⟨i, h1, h2, h3⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact Or.inl h
      · rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h
        exact Or.inr ⟨t, Nat.le_refl _, by omega, of_decide_eq_true h⟩
    · exact Or.inr ⟨i, by omega, by omega, h3⟩

set_option exponentiation.threshold 2100 in
theorem all_windows : collect 19511 19517 (row 19516 0) 0 = 2 ^ 2 ^ 11 - 1 := by decide +kernel

/-- A number below `2 ^ n` with prescribed bits. -/
theorem exists_bits (f : Nat → Bool) : ∀ n, ∃ w, w < 2 ^ n ∧ ∀ i, i < n → w.testBit i = f i
  | 0 => ⟨0, by decide, fun i h => by omega⟩
  | n + 1 => by
    obtain ⟨w, hw, bits⟩ := exists_bits f n
    refine ⟨w + 2 ^ n * (f n).toNat, ?_, fun i hi => ?_⟩
    · have : (f n).toNat ≤ 1 := by cases f n <;> decide
      have := Nat.mul_le_mul_left (2 ^ n) this
      rw [Nat.pow_succ]; omega
    · rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hw]
      by_cases h : i < n
      · rw [ite_eq_left h]; exact bits i h
      · rw [ite_eq_right h, show i = n by omega, Nat.sub_self]
        cases f n <;> rfl

set_option exponentiation.threshold 2100 in
/-- **Every pattern of the 11 cells about the center occurs by tick 19516.** -/
theorem every_window (x : Int → Bool) :
    ∃ t, t ≤ 19516 ∧ ∀ i : Int, -5 ≤ i → i ≤ 5 → cell t i = x i := by
  obtain ⟨w, hw, bits⟩ := exists_bits (fun i => x ((i : Int) - 5)) 11
  have hit : (collect 19511 19517 (row 19516 0) 0).testBit w = true := by
    rw [all_windows, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hw
  rcases collect_spec _ _ _ _ _ _ hit with h | ⟨t, _, h2, h3⟩
  · rw [Nat.zero_testBit] at h; exact absurd h (by decide)
  · refine ⟨t, by omega, fun i h1 h4 => ?_⟩
    obtain ⟨n, hn⟩ : ∃ n : Nat, i = (n : Int) - 5 := ⟨(i + 5).toNat, by omega⟩
    subst hn
    have b := bits n (by omega)
    rw [← h3, window, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true (by omega),
      Bool.true_and, row_testBit 19516 t (by omega)] at b
    rw [← b]
    exact congrArg (cell t) (by omega)

/-- **The single black cell.** A layer that reads at most four cells on each side of the center,
and whose next value is a function of itself and the center at the next `k + 1 ≤ 6` ticks, holds
nothing but the next `k` center bits, if that function works on the rows of ages `0, …, 19516`. -/
theorem singleton_layer {Y : Type} {r k : Nat} {E : (Int → Bool) → Y} {G : Y → List Bool → Y}
    (reads : ReadsWithin r E) (hr : r ≤ 4) (hk : k ≤ 5)
    (law : ∀ t, t ≤ 19516 → E (cell (t + 1)) =
      G (E (cell t)) ((List.range (k + 1)).map fun n => cell (t + n) 0)) :
    ∀ u v : Int → Bool, (∀ t, t < k → evol u t 0 = evol v t 0) → E u = E v := by
  have shift : ∀ t n p, evol (cell t) n p = cell (t + n) p := fun t n p => by
    rw [show cell t = evol seed t from funext fun q => (evol_seed t q).symm,
      ← Rule30Emulation.evol_add, evol_seed]
  refine layer_of_dense (G := G) (m := 5) reads (fun s => ∃ t, t ≤ 19516 ∧ s = cell t) (by omega) hk
    (fun x => ?_) ?_
  · obtain ⟨t, ht, h⟩ := every_window x
    exact ⟨cell t, ⟨t, ht, rfl⟩, h⟩
  · rintro _ ⟨t, ht, rfl⟩
    rw [show evol (cell t) 1 = cell (t + 1) from funext fun p => shift t 1 p, law t ht]
    exact congrArg _ (List.map_congr_left fun n _ => (shift t n 0).symm)

/-- For the single cell: without lookahead such a layer never changes. -/
theorem singleton_constant {Y : Type} {r : Nat} {E : (Int → Bool) → Y} {G : Y → Bool → Y}
    (reads : ReadsWithin r E) (hr : r ≤ 4)
    (law : ∀ t, t ≤ 19516 → E (cell (t + 1)) = G (E (cell t)) (cell t 0)) :
    ∀ u v : Int → Bool, E u = E v := fun u v =>
  singleton_layer (k := 0) (G := fun y l => G y (l.headD false)) reads hr (by decide)
    (fun t ht => law t ht) u v fun _ h => absurd h (Nat.not_lt_zero _)
end Ruliology.CellularAutomata.Rule30CenterLayer
