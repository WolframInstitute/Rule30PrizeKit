module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Rule 30: linear bounds on repeats of the center paired with column `-2` or `-3`

For the single seed let `s k T h` be the length of the longest common prefix of the pair streams
`(cell (T + i) 0, cell (T + i) (-k))` and `(cell (T + h + i) 0, cell (T + h + i) (-k))`.

* `repeat_bound_two`: for all `T` and `h ≥ 1`, no common prefix has length `T + h + 5`
  for `k = 2`; that is, `s 2 T h ≤ T + h + 4`.
* `repeat_bound_three`: the same with `T + h + 7` for `k = 3`, so `s 3 T h ≤ T + h + 6`.

So the center paired with column `-2` (or `-3`) cannot repeat a window starting at `T` after a
delay `h` for more than `T + h + 4` (or `T + h + 6`) ticks. Jen's theorem (`Rule30Jen.jen`)
gives that the two columns are not both eventually periodic; these bounds are linear and hold at
every `T` and `h`.

**Method.** A strip of the cells `1, 0, -1, …, -k` evolves with two free outer bits. Kernel
checks over the strips (`lvl`, `blv`, 16 and 32 states) show that equal readings
`(cell 0, cell (-k))` over a short window fix the pair `(cell 0, cell (-1))`: for `k = 3`,
readings at `t - 3, …, t + 1` (`cert_three`); for `k = 2`, readings at `t, …, t + 3`, except for
the strip pair `0000`, `1010` (cells `1, 0, -1, -2`), which is closed under the steps
(`cert_two`, `cert_two_step`). Then left permutivity rebuilds `cell t (-j)` from the columns `0`
and `-1` (`columns_agree`), and the left edge `cell t (-t) = true` gives the contradiction; on
the exceptional pair one side reads `0, 1` on the columns `0, -1` throughout, which forces the
alternating row `cell t (-j) = (j odd)` and again meets the edge.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30TwoColumnRepeats

open Rule30Jen

theorem cell_succ (t : Nat) (p : Int) :
    cell (t + 1) p = xor (cell t (p - 1)) (cell t p || cell t (p + 1)) := rfl

/-! ### Encoding strips -/

def ofBits (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => (if f i then 2 ^ i else 0) + ofBits f i

theorem ofBits_lt (f : Nat → Bool) : ∀ w, ofBits f w < 2 ^ w := by
  intro w
  induction w with
  | zero => simp [ofBits]
  | succ w ih =>
    simp only [ofBits, Nat.pow_succ]
    split <;> omega

theorem testBit_ofBits (f : Nat → Bool) : ∀ w i, (ofBits f w).testBit i = (decide (i < w) && f i) := by
  intro w
  induction w with
  | zero => intro i; simp [ofBits]
  | succ w ih =>
    intro i
    simp only [ofBits]
    rcases Nat.lt_trichotomy i w with h | h | h
    · split
      · rw [Nat.testBit_two_pow_add_gt h, ih]; simp [h, show i < w + 1 by omega]
      · rw [Nat.zero_add, ih]; simp [h, show i < w + 1 by omega]
    · subst h
      split
      · rename_i hf
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (ofBits_lt f i)]; simp [hf]
      · rename_i hf
        rw [Nat.zero_add, Nat.testBit_lt_two_pow (ofBits_lt f i)]; simp [hf]
    · have hb : ofBits f (w + 1) < 2 ^ i :=
        Nat.lt_of_lt_of_le (ofBits_lt f (w + 1)) (Nat.pow_le_pow_right (by decide) h)
      have := Nat.testBit_lt_two_pow hb
      simp only [ofBits] at this
      rw [this]; simp; omega

/-- One step of a strip of `w` cells (`bit i` is cell `1 - i`) with outer cells `a` (cell `2`)
and `b` (cell `1 - w`). -/
def nxt (w s : Nat) (a b : Bool) : Nat :=
  ofBits (fun i => xor (if i + 1 < w then s.testBit (i + 1) else b)
    (s.testBit i || (if i = 0 then a else s.testBit (i - 1)))) w

/-- The strip of `w` cells `1, 0, …, 2 - w` at time `t`. -/
def enc (w t : Nat) : Nat := ofBits (fun i => cell t (1 - (i : Int))) w

theorem enc_bit (w t i : Nat) (h : i < w) : (enc w t).testBit i = cell t (1 - (i : Int)) := by
  simp [enc, testBit_ofBits, h]

theorem real_step (w t : Nat) (_hw : 2 ≤ w) :
    nxt w (enc w t) (cell t 2) (cell t (1 - (w : Int))) = enc w (t + 1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [nxt, enc, testBit_ofBits]
  by_cases hi : i < w
  · simp only [hi, decide_true, Bool.true_and]
    rw [cell_succ]
    congr 1
    · split
      · rename_i h1; simp [h1]; congr 1; omega
      · congr 1; omega
    · congr 1
      split
      · rename_i h0; subst h0; congr 1
      · rename_i h0; simp [show i - 1 < w by omega]; congr 1; omega
  · simp [hi]

def obs (w s : Nat) : Bool × Bool := (s.testBit 1, s.testBit (w - 1))

def key (s : Nat) : Bool × Bool := (s.testBit 1, s.testBit 2)

def bools : List Bool := [false, true]

/-- Pair index. -/
def idx (w u v : Nat) : Nat := u * 2 ^ w + v

/-- Pairs with equal readings now and on `k` further steps, for some outer bits. -/
def lvl (w : Nat) : Nat → Nat
  | 0 => ofBits (fun p => obs w (p / 2 ^ w) == obs w (p % 2 ^ w)) (2 ^ w * 2 ^ w)
  | k + 1 => ofBits (fun p => obs w (p / 2 ^ w) == obs w (p % 2 ^ w) &&
      bools.any fun a => bools.any fun b => bools.any fun a' => bools.any fun b' =>
        (lvl w k).testBit (idx w (nxt w (p / 2 ^ w) a b) (nxt w (p % 2 ^ w) a' b'))) (2 ^ w * 2 ^ w)

/-- The states with a step into `u`. -/
def preds (w u : Nat) : List Nat :=
  (List.range (2 ^ w)).filter fun p => bools.any fun a => bools.any fun b => nxt w p a b == u

/-- Pairs with equal readings now and on `k` earlier steps, for some predecessors. -/
def blv (w : Nat) : Nat → Nat
  | 0 => lvl w 0
  | k + 1 => ofBits (fun p => obs w (p / 2 ^ w) == obs w (p % 2 ^ w) &&
      (preds w (p / 2 ^ w)).any fun q => (preds w (p % 2 ^ w)).any fun q' =>
        (blv w k).testBit (idx w q q')) (2 ^ w * 2 ^ w)

/-! ### Certificates -/

theorem cert_three : ∀ u, u < 32 → ∀ v, v < 32 →
    (lvl 5 1).testBit (idx 5 u v) = true → (blv 5 3).testBit (idx 5 u v) = true → key u = key v := by
  decide +kernel

def exc (u v : Nat) : Bool := (u == 0 && v == 5) || (u == 5 && v == 0)

theorem cert_two : ∀ u, u < 16 → ∀ v, v < 16 →
    (lvl 4 3).testBit (idx 4 u v) = true → key u = key v ∨ exc u v = true := by
  decide +kernel

def stepOK : Bool :=
  (List.range 16).all fun u => (List.range 16).all fun v =>
    !(lvl 4 3).testBit (idx 4 u v) || bools.all fun a => bools.all fun b' => bools.all fun a' =>
      bools.all fun b'' =>
        !(lvl 4 3).testBit (idx 4 (nxt 4 u a b') (nxt 4 v a' b'')) ||
          (exc u v == exc (nxt 4 u a b') (nxt 4 v a' b'') &&
            (!exc u v || ((u == 5) == (nxt 4 u a b' == 5))))

theorem stepOK_eq : stepOK = true := by decide +kernel

theorem mem_bools (x : Bool) : x ∈ bools := by cases x <;> simp [bools]

theorem cert_two_step (u v : Nat) (hu : u < 16) (hv : v < 16)
    (h : (lvl 4 3).testBit (idx 4 u v) = true) (a b a' b' : Bool)
    (h' : (lvl 4 3).testBit (idx 4 (nxt 4 u a b) (nxt 4 v a' b')) = true) :
    exc u v = exc (nxt 4 u a b) (nxt 4 v a' b') ∧
      (exc u v = true → (u = 5 ↔ nxt 4 u a b = 5)) := by
  have := stepOK_eq
  simp only [stepOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, beq_iff_eq] at this
  rcases this u hu v hv with h1 | h1
  · rw [h] at h1; exact absurd h1 (by decide)
  · rcases h1 a (mem_bools a) b (mem_bools b) a' (mem_bools a') b' (mem_bools b') with h2 | h2
    · rw [h'] at h2; exact absurd h2 (by decide)
    · obtain ⟨h3, h4⟩ := h2
      refine ⟨h3, fun he => ?_⟩
      rcases h4 with h4 | h4
      · rw [he] at h4; exact absurd h4 (by decide)
      · constructor
        · intro hu5; simp [hu5] at h4; rw [hu5]; exact h4
        · intro hn5; rw [hn5] at h4; simpa using h4

/-! ### Real strips lie in the certified sets -/

theorem enc_lt (w t : Nat) : enc w t < 2 ^ w := ofBits_lt _ _

theorem idx_div (w u v : Nat) (hv : v < 2 ^ w) : idx w u v / 2 ^ w = u := by
  simp only [idx]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt hv, Nat.zero_add]

theorem idx_mod (w u v : Nat) (hv : v < 2 ^ w) : idx w u v % 2 ^ w = v := by
  simp only [idx]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]

theorem idx_lt (w u v : Nat) (hu : u < 2 ^ w) (hv : v < 2 ^ w) : idx w u v < 2 ^ w * 2 ^ w := by
  simp only [idx]
  have : (u + 1) * 2 ^ w ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right _ hu
  rw [Nat.add_mul, Nat.one_mul] at this; omega

theorem any_bools {f : Bool → Bool} (x : Bool) (h : f x = true) : bools.any f = true :=
  List.any_eq_true.mpr ⟨x, mem_bools x, h⟩

theorem fwd_mem (w : Nat) (hw : 2 ≤ w) : ∀ k t t',
    (∀ i, i ≤ k → obs w (enc w (t + i)) = obs w (enc w (t' + i))) →
    (lvl w k).testBit (idx w (enc w t) (enc w t')) = true := by
  intro k
  induction k with
  | zero =>
    intro t t' h
    simp only [lvl, testBit_ofBits, idx_div _ _ _ (enc_lt w t'), idx_mod _ _ _ (enc_lt w t'),
      idx_lt _ _ _ (enc_lt w t) (enc_lt w t'), decide_true, Bool.true_and, beq_iff_eq]
    simpa using h 0 (by omega)
  | succ k ih =>
    intro t t' h
    simp only [lvl, testBit_ofBits, idx_div _ _ _ (enc_lt w t'), idx_mod _ _ _ (enc_lt w t'),
      idx_lt _ _ _ (enc_lt w t) (enc_lt w t'), decide_true, Bool.true_and, Bool.and_eq_true,
      beq_iff_eq]
    refine ⟨by simpa using h 0 (by omega), ?_⟩
    apply any_bools (cell t 2); apply any_bools (cell t (1 - (w : Int)))
    apply any_bools (cell t' 2); apply any_bools (cell t' (1 - (w : Int)))
    rw [real_step w t hw, real_step w t' hw]
    exact ih (t + 1) (t' + 1) (fun i hi => by
      rw [show t + 1 + i = t + (i + 1) by omega, show t' + 1 + i = t' + (i + 1) by omega]
      exact h (i + 1) (by omega))

theorem pred_mem (w : Nat) (hw : 2 ≤ w) (t : Nat) : enc w t ∈ preds w (enc w (t + 1)) := by
  simp only [preds, List.mem_filter, List.mem_range]
  refine ⟨enc_lt w t, ?_⟩
  apply any_bools (cell t 2); apply any_bools (cell t (1 - (w : Int)))
  rw [real_step w t hw]; simp

theorem bwd_mem (w : Nat) (hw : 2 ≤ w) : ∀ k t t', k ≤ t → k ≤ t' →
    (∀ i, i ≤ k → obs w (enc w (t - i)) = obs w (enc w (t' - i))) →
    (blv w k).testBit (idx w (enc w t) (enc w t')) = true := by
  intro k
  induction k with
  | zero =>
    intro t t' _ _ h
    have := fwd_mem w hw 0 t t' (fun i hi => by rw [show i = 0 by omega]; simpa using h 0 (by omega))
    simpa [blv] using this
  | succ k ih =>
    intro t t' ht ht' h
    simp only [blv, testBit_ofBits, idx_div _ _ _ (enc_lt w t'), idx_mod _ _ _ (enc_lt w t'),
      idx_lt _ _ _ (enc_lt w t) (enc_lt w t'), decide_true, Bool.true_and, Bool.and_eq_true,
      beq_iff_eq]
    refine ⟨by simpa using h 0 (by omega), ?_⟩
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    obtain ⟨s', rfl⟩ : ∃ s', t' = s' + 1 := ⟨t' - 1, by omega⟩
    apply List.any_eq_true.mpr ⟨enc w s, pred_mem w hw s, ?_⟩
    apply List.any_eq_true.mpr ⟨enc w s', pred_mem w hw s', ?_⟩
    exact ih s s' (by omega) (by omega) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show s + 1 - (i + 1) = s - i by omega, show s' + 1 - (i + 1) = s' - i by omega] at this)

/-! ### Left permutivity and the left edge -/

theorem cell_west (t j : Nat) :
    cell t (-((j + 1 : Nat) : Int)) =
      xor (cell (t + 1) (-(j : Int))) (cell t (-(j : Int)) || cell t (-(j : Int) + 1)) := by
  rw [cell_succ]
  rw [show -(j : Int) - 1 = -((j + 1 : Nat) : Int) by omega]
  cases cell t (-((j + 1 : Nat) : Int)) <;> cases (cell t (-(j : Int)) || cell t (-(j : Int) + 1)) <;> rfl

/-- Equal columns `0` and `-1` over `m + 1` ticks give equal rows on the cells `0 … -(m + 1)`. -/
theorem columns_agree (t t' m : Nat)
    (h : ∀ i, i ≤ m → cell (t + i) 0 = cell (t' + i) 0 ∧ cell (t + i) (-1) = cell (t' + i) (-1)) :
    ∀ j, j ≤ m + 1 → cell t (-(j : Int)) = cell t' (-(j : Int)) := by
  have key : ∀ j, ∀ i, i + j ≤ m + 1 → (j = 0 → i ≤ m) →
      cell (t + i) (-(j : Int)) = cell (t' + i) (-(j : Int)) := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro i hij h0
      match j, ih with
      | 0, _ => simpa using (h i (h0 rfl)).1
      | 1, _ => simpa using (h i (by omega)).2
      | j + 2, ih =>
        rw [cell_west (t + i) (j + 1), cell_west (t' + i) (j + 1),
          show t + i + 1 = t + (i + 1) by omega, show t' + i + 1 = t' + (i + 1) by omega,
          ih (j + 1) (by omega) (i + 1) (by omega) (by omega), ih (j + 1) (by omega) i (by omega) (by omega),
          show -((j + 1 : Nat) : Int) + 1 = -(j : Int) by omega,
          ih j (by omega) i (by omega) (by omega)]
  intro j hj
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0; simpa using (h 0 (by omega)).1
  · simpa using key j 0 (by omega) (by omega)

/-- Columns `0, -1` reading `0, 1` over `m + 1` ticks give the alternating row. -/
theorem columns_alt (t m : Nat)
    (h : ∀ i, i ≤ m → cell (t + i) 0 = false ∧ cell (t + i) (-1) = true) :
    ∀ j, 1 ≤ j → j ≤ m + 1 → cell t (-(j : Int)) = decide (j % 2 = 1) := by
  have key : ∀ j, ∀ i, i + j ≤ m + 1 → (j = 0 → i ≤ m) →
      cell (t + i) (-(j : Int)) = decide (j % 2 = 1) := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro i hij h0
      match j, ih with
      | 0, _ => simpa using (h i (h0 rfl)).1
      | 1, _ => simpa using (h i (by omega)).2
      | j + 2, ih =>
        rw [cell_west (t + i) (j + 1), show t + i + 1 = t + (i + 1) by omega,
          ih (j + 1) (by omega) (i + 1) (by omega) (by omega), ih (j + 1) (by omega) i (by omega) (by omega),
          show -((j + 1 : Nat) : Int) + 1 = -(j : Int) by omega, ih j (by omega) i (by omega) (by omega)]
        rcases Nat.mod_two_eq_zero_or_one j with hj | hj
        · simp [hj, show (j + 1) % 2 = 1 by omega, show (j + 2) % 2 = 0 by omega]
        · simp [hj, show (j + 1) % 2 = 0 by omega, show (j + 2) % 2 = 1 by omega]
  intro j hj1 hj
  simpa using key j 0 (by omega) (by omega)

theorem left_edge : ∀ t : Nat, cell t (-(t : Int)) = true
  | 0 => rfl
  | t + 1 => by
    rw [cell_succ, cell_eq_false_of_lt t _ (by omega), cell_eq_false_of_lt t _ (by omega),
      show -((t + 1 : Nat) : Int) + 1 = -(t : Int) by omega, left_edge t]
    rfl

/-! ### The bounds -/

theorem key_enc (w t : Nat) (hw : 3 ≤ w) : key (enc w t) = (cell t 0, cell t (-1)) := by
  simp only [key, enc_bit w t 1 (by omega), enc_bit w t 2 (by omega)]; rfl

theorem obs_enc (w t : Nat) (hw : 2 ≤ w) :
    obs w (enc w t) = (cell t 0, cell t (1 - ((w - 1 : Nat) : Int))) := by
  simp only [obs, enc_bit w t 1 (by omega), enc_bit w t (w - 1) (by omega)]; rfl

/-- **Column `-3`.** The pair stream `(cell 0, cell (-3))` never repeats a window from `T` after a
delay `h ≥ 1` for `T + h + 7` ticks. -/
theorem repeat_bound_three (T h l : Nat) (hh : 1 ≤ h)
    (hag : ∀ i, i < l → cell (T + i) 0 = cell (T + h + i) 0 ∧ cell (T + i) (-3) = cell (T + h + i) (-3)) :
    l ≤ T + h + 6 := by
  apply Classical.byContradiction
  intro hl
  have hobs : ∀ i, i < l → obs 5 (enc 5 (T + i)) = obs 5 (enc 5 (T + h + i)) := by
    intro i hi
    rw [obs_enc 5 _ (by decide), obs_enc 5 _ (by decide)]
    have := hag i hi
    simp only [show (1 : Int) - ((5 - 1 : Nat) : Int) = -3 by decide]
    rw [this.1, this.2]
  have hkey : ∀ i, i ≤ l - 5 →
      cell (T + 3 + i) 0 = cell (T + h + 3 + i) 0 ∧ cell (T + 3 + i) (-1) = cell (T + h + 3 + i) (-1) := by
    intro i hi
    have f := fwd_mem 5 (by decide) 1 (T + 3 + i) (T + h + 3 + i) (fun j hj => by
      rw [show T + 3 + i + j = T + (3 + i + j) by omega, show T + h + 3 + i + j = T + h + (3 + i + j) by omega]
      exact hobs _ (by omega))
    have b := bwd_mem 5 (by decide) 3 (T + 3 + i) (T + h + 3 + i) (by omega) (by omega) (fun j hj => by
      rw [show T + 3 + i - j = T + (3 + i - j) by omega, show T + h + 3 + i - j = T + h + (3 + i - j) by omega]
      exact hobs _ (by omega))
    have := cert_three _ (enc_lt 5 _) _ (enc_lt 5 _) f b
    rw [key_enc 5 _ (by decide), key_enc 5 _ (by decide)] at this
    simp only [Prod.mk.injEq] at this
    exact this
  have hrow := columns_agree (T + 3) (T + h + 3) (l - 5) hkey (T + h + 3) (by omega)
  rw [cell_eq_false_of_lt (T + 3) _ (by omega), left_edge] at hrow
  exact absurd hrow (by decide)

theorem enc5 (t : Nat) (h : enc 4 t = 5) : cell t 0 = false ∧ cell t (-1) = true := by
  have h1 := enc_bit 4 t 1 (by decide)
  have h2 := enc_bit 4 t 2 (by decide)
  rw [h] at h1 h2
  rw [show Nat.testBit 5 1 = false by decide] at h1
  rw [show Nat.testBit 5 2 = true by decide] at h2
  exact ⟨h1.symm, h2.symm⟩

/-- **Column `-2`.** The pair stream `(cell 0, cell (-2))` never repeats a window from `T` after a
delay `h ≥ 1` for `T + h + 5` ticks. -/
theorem repeat_bound_two (T h l : Nat) (hh : 1 ≤ h)
    (hag : ∀ i, i < l → cell (T + i) 0 = cell (T + h + i) 0 ∧ cell (T + i) (-2) = cell (T + h + i) (-2)) :
    l ≤ T + h + 4 := by
  apply Classical.byContradiction
  intro hl
  have hobs : ∀ i, i < l → obs 4 (enc 4 (T + i)) = obs 4 (enc 4 (T + h + i)) := by
    intro i hi
    rw [obs_enc 4 _ (by decide), obs_enc 4 _ (by decide)]
    have := hag i hi
    simp only [show (1 : Int) - ((4 - 1 : Nat) : Int) = -2 by decide]
    rw [this.1, this.2]
  let m := l - 4
  have hin : ∀ i, i ≤ m → (lvl 4 3).testBit (idx 4 (enc 4 (T + i)) (enc 4 (T + h + i))) = true := by
    intro i hi
    exact fwd_mem 4 (by decide) 3 _ _ (fun j hj => by
      rw [show T + i + j = T + (i + j) by omega, show T + h + i + j = T + h + (i + j) by omega]
      exact hobs _ (by omega))
  -- the exceptional status and its orientation do not change
  have hst : ∀ i, i ≤ m → exc (enc 4 (T + i)) (enc 4 (T + h + i)) = exc (enc 4 T) (enc 4 (T + h)) ∧
      (exc (enc 4 T) (enc 4 (T + h)) = true → (enc 4 (T + i) = 5 ↔ enc 4 T = 5)) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨rfl, fun _ => Iff.rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨e1, o1⟩ := ih (by omega)
      have st := cert_two_step _ _ (enc_lt 4 _) (enc_lt 4 _) (hin i (by omega)) (cell (T + i) 2)
        (cell (T + i) (1 - ((4 : Nat) : Int))) (cell (T + h + i) 2) (cell (T + h + i) (1 - ((4 : Nat) : Int)))
      rw [real_step 4 _ (by decide), real_step 4 _ (by decide)] at st
      obtain ⟨s1, s2⟩ := st (by rw [show T + h + i + 1 = T + h + (i + 1) by omega]; exact hin (i + 1) hi)
      rw [show T + h + i + 1 = T + h + (i + 1) by omega, show T + i + 1 = T + (i + 1) by omega] at s1
      rw [show T + i + 1 = T + (i + 1) by omega] at s2
      refine ⟨by rw [← s1, e1], fun he => ?_⟩
      rw [← s2 (by rw [e1]; exact he)]
      exact o1 he
  by_cases hE : exc (enc 4 T) (enc 4 (T + h)) = true
  · -- one side reads `0, 1` on the columns `0, -1` throughout
    obtain ⟨tau, htau, hlo, hall⟩ : ∃ tau, (tau = T ∨ tau = T + h) ∧ T ≤ tau ∧
        ∀ i, i ≤ m → enc 4 (tau + i) = 5 := by
      by_cases h5 : enc 4 T = 5
      · exact ⟨T, Or.inl rfl, Nat.le_refl _, fun i hi => ((hst i hi).2 hE).mpr h5⟩
      · refine ⟨T + h, Or.inr rfl, by omega, fun i hi => ?_⟩
        have hx := (hst i hi).1
        rw [hE] at hx
        have n5 : enc 4 (T + i) ≠ 5 := fun e => h5 (((hst i hi).2 hE).mp e)
        simp only [exc, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hx
        rcases hx with ⟨_, hv⟩ | ⟨hu, _⟩
        · exact hv
        · exact absurd hu n5
    have halt := columns_alt tau m (fun i hi => enc5 _ (hall i hi))
    have hτ : tau ≤ T + h := by rcases htau with rfl | rfl <;> omega
    rcases Nat.mod_two_eq_zero_or_one tau with hp | hp
    · have := halt (tau + 1) (by omega) (by omega)
      rw [cell_eq_false_of_lt tau _ (by omega)] at this
      simp [show (tau + 1) % 2 = 1 by omega] at this
    · have := halt (tau + 2) (by omega) (by omega)
      rw [cell_eq_false_of_lt tau _ (by omega)] at this
      simp [show (tau + 2) % 2 = 1 by omega] at this
  · have hkey : ∀ i, i ≤ m →
        cell (T + i) 0 = cell (T + h + i) 0 ∧ cell (T + i) (-1) = cell (T + h + i) (-1) := by
      intro i hi
      have c := cert_two _ (enc_lt 4 _) _ (enc_lt 4 _) (hin i hi)
      rw [(hst i hi).1] at c
      rcases c with c | c
      · rw [key_enc 4 _ (by decide), key_enc 4 _ (by decide)] at c
        simp only [Prod.mk.injEq] at c
        exact c
      · exact absurd c hE
    have hrow := columns_agree T (T + h) m hkey (T + h) (by omega)
    rw [cell_eq_false_of_lt T _ (by omega), left_edge] at hrow
    exact absurd hrow (by decide)

end Rule30TwoColumnRepeats
end Ruliology.CellularAutomata
