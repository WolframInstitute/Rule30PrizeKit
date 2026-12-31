module

public import Ruliology.CellularAutomata.Rule30FiniteConfigs
public import Ruliology.CellularAutomata.Rule30MirrorPairs
public import Ruliology.CellularAutomata.Rule30Certificates.MirrorSums

/-!
# Two folded columns of Rule 30 never both repeat

Fold the diagram along column `i` and add the cells that meet: `fold x i d t` is the number of black
cells among the two at `i - d` and `i + d` at tick `t`, so it is 0, 1 or 2. In every configuration
with a leftmost black cell, for every `i`, the folded columns at distances 1 and 3 are not both
eventually periodic (`folded`; `folded_center` for the single black cell).

`Rule30MirrorPairs` compares mirror cells by XOR and uses the distances 1 to 4. The sum also tells
two white cells from two black cells. The periodicity of column `i` itself stays open.

**Proof.** Compare the nine cells around `i` at two ticks one common period apart. A checked rank on
the pairs of nine-cell words with equal sums never increases. Once it is constant, either the cells
`i` and `i + 1` agree at the two ticks, or the seven inner cells follow a map `f` with
`f^9 = f`. Both make two neighboring columns eventually periodic, against Jen's theorem.
The frame is that of `Rule30MirrorPairs` (Dusty Galindo with OpenAI Codex).

For columns at unequal distances beside a repeating column see `Rule30UnbalancedMirror`.

The folding by sums was proposed by @ParkerGrootenhuis; the proof was written with Claude.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30MirrorSums

open Rule30Jen Rule30Realization Rule30FiniteConfigs
open Rule30MirrorPairs (Row pack tick allN allN_get encoding)

/-- The sums at distances 1 and 3 agree. -/
def same (x y : Row) : Bool :=
  x.d.toNat + x.f.toNat == y.d.toNat + y.f.toNat && x.b.toNat + x.h.toNat == y.b.toNat + y.h.toNat

/-! ### Nine cells as a number -/

/-- One tick on packed words; `l`, `r` are the cells outside. -/
def next (n l r : Nat) : Nat := ((2 * n + l) ^^^ (n ||| (n / 2 + 256 * r))) % 512

def near (n : Nat) : Nat := n / 8 % 2 + n / 32 % 2

def far (n : Nat) : Nat := n / 2 % 2 + n / 128 % 2

def sums (n k : Nat) : Bool := Nat.beq (near n) (near k) && Nat.beq (far n) (far k)

/-- With equal sums the two cells at distance 1 change together, and so do the two at distance 3.
So the XOR of the words is given by seven of its bits. -/
def mask (m : Nat) : Nat :=
  m % 32 + 32 * (m / 8 % 2) + 64 * (m / 32 % 2) + 128 * (m / 2 % 2) + 256 * (m / 64)

def address (e : Nat) : Nat := e % 32 + 32 * (e / 64 % 2) + 64 * (e / 256)

def rank (n k : Nat) : Nat :=
  (Rule30Certificates.MirrorSums.table >>> (5 * (n + 512 * address (n ^^^ k)))) % 32

/-- The seven inner cells. -/
def inner (n : Nat) : Nat := n / 2 % 128

/-- The cycles of the inner cells at the ranks 4 and 5. -/
def fast (n : Nat) : Nat :=
  match n with
  | 42 => 42
  | 4 => 14 | 14 => 19 | 19 => 125 | 125 => 4
  | 16 => 56 | 56 => 76 | 76 => 119 | 119 => 16
  | _ => 0

/-- The cycle of the inner cells at rank 3. -/
def slow (n : Nat) : Nat :=
  match n with
  | 8 => 93 | 93 => 68 | 68 => 110 | 110 => 34 | 34 => 119 | 119 => 17 | 17 => 59 | 59 => 8
  | _ => 0

def follow (r n : Nat) : Nat := if r = 3 then slow n else fast n

/-- The rank falls from `r` to `s`, or it stays and the step is of one of the two kinds. -/
def legal (r s n k u : Nat) : Bool :=
  Nat.blt s r || (Nat.beq s r &&
    (if r = 8 then Nat.beq (n / 16 % 4) (k / 16 % 4) else Nat.beq (inner u) (follow r (inner n))))

/-- Apply `f` to the value of `n`; the kernel evaluates `n` first. -/
def force {α : Type} (n : Nat) (f : Nat → α) : α := Nat.rec (f 0) (fun k _ => f (k + 1)) n

theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by cases n <;> rfl

def bits (p : Nat → Bool) : Bool := p 0 && p 1

def check (n m : Nat) : Bool :=
  force (n ^^^ mask m) fun k =>
    !sums n k || !sums (next n 0 0) (next k 0 0) ||
      force (rank n k) fun r => bits fun a => bits fun b => bits fun c => bits fun d =>
        force (next n a b) fun u => force (next k c d) fun v => legal r (rank u v) n k u

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem verified : allN (fun n => allN (check n) 128) 512 = true := by decide +kernel

theorem bits_get {p : Nat → Bool} (h : bits p = true) (a : Bool) : p a.toNat = true := by
  rw [bits, Bool.and_eq_true] at h
  cases a
  · exact h.1
  · exact h.2

theorem pack_tick (x : Row) (a b : Bool) :
    pack (tick x a b) = next (pack x) a.toNat b.toNat := by
  have tab : ∀ a b c d e f g h i l r, let u : Row := ⟨a, b, c, d, e, f, g, h, i⟩
    pack (tick u l r) = next (pack u) l.toNat r.toNat := by decide +kernel
  cases x
  exact tab _ _ _ _ _ _ _ _ _ _ _

theorem pack_cells (x : Row) : near (pack x) = x.d.toNat + x.f.toNat ∧
    far (pack x) = x.b.toNat + x.h.toNat ∧ pack x / 16 % 4 = x.e.toNat + 2 * x.f.toNat := by
  have tab : ∀ a b c d e f g h i, let u : Row := ⟨a, b, c, d, e, f, g, h, i⟩
    near (pack u) = u.d.toNat + u.f.toNat ∧ far (pack u) = u.b.toNat + u.h.toNat ∧
      pack u / 16 % 4 = u.e.toNat + 2 * u.f.toNat := by decide +kernel
  cases x
  exact tab _ _ _ _ _ _ _ _ _

theorem sums_eq (x y : Row) : sums (pack x) (pack y) = same x y := by
  have p := pack_cells x
  have q := pack_cells y
  simp only [sums, same, p.1, p.2.1, q.1, q.2.1]
  rfl

theorem represent (x y : Row) (h : same x y = true) :
    ∃ m, m < 128 ∧ pack x ^^^ mask m = pack y := by
  have tab : ∀ e : Fin 512, e.val.testBit 3 = e.val.testBit 5 → e.val.testBit 1 = e.val.testBit 7 →
      address e.val < 128 ∧ mask (address e.val) = e.val := by decide +kernel
  have swap : ∀ a b c d : Bool, (a.toNat + b.toNat == c.toNat + d.toNat) = true →
      xor a c = xor b d := by decide
  have ex := encoding x
  have ey := encoding y
  have lt : pack x ^^^ pack y < 512 := Nat.xor_lt_two_pow (n := 9) ex.1 ey.1
  rw [same, Bool.and_eq_true] at h
  have cell (k : Nat) : (pack x ^^^ pack y).testBit k =
      xor ((pack x).testBit k) ((pack y).testBit k) := Nat.testBit_xor ..
  have t := tab ⟨_, lt⟩
    (by
      show (pack x ^^^ pack y).testBit 3 = (pack x ^^^ pack y).testBit 5
      rw [cell, cell, show (pack x).testBit 3 = x.d from congrArg Row.d ex.2,
        show (pack y).testBit 3 = y.d from congrArg Row.d ey.2,
        show (pack x).testBit 5 = x.f from congrArg Row.f ex.2,
        show (pack y).testBit 5 = y.f from congrArg Row.f ey.2]
      exact swap _ _ _ _ h.1)
    (by
      show (pack x ^^^ pack y).testBit 1 = (pack x ^^^ pack y).testBit 7
      rw [cell, cell, show (pack x).testBit 1 = x.b from congrArg Row.b ex.2,
        show (pack y).testBit 1 = y.b from congrArg Row.b ey.2,
        show (pack x).testBit 7 = x.h from congrArg Row.h ex.2,
        show (pack y).testBit 7 = y.h from congrArg Row.h ey.2]
      exact swap _ _ _ _ h.2)
  refine ⟨address (pack x ^^^ pack y), t.1, ?_⟩
  rw [show mask (address (pack x ^^^ pack y)) = pack x ^^^ pack y from t.2, ← Nat.xor_assoc,
    Nat.xor_self, Nat.zero_xor]

theorem step (x y : Row) (a b c d : Bool) (h : same x y = true)
    (h' : same (tick x a b) (tick y c d) = true) :
    legal (rank (pack x) (pack y)) (rank (pack (tick x a b)) (pack (tick y c d)))
      (pack x) (pack y) (pack (tick x a b)) = true := by
  obtain ⟨m, hm, e⟩ := represent x y h
  have g := allN_get (allN_get verified (pack x) (encoding x).1) m hm
  have h2 : same (tick x false false) (tick y false false) = true := h'
  have h3 : sums (next (pack x) 0 0) (next (pack y) 0 0) = true := by
    have := sums_eq (tick x false false) (tick y false false)
    rw [pack_tick, pack_tick, h2] at this
    exact this
  simp only [check, force_eq, e, sums_eq, h, h3, Bool.not_true, Bool.false_or] at g
  have := bits_get (bits_get (bits_get (bits_get g a) b) c) d
  simpa only [pack_tick] using this

/-- A nonincreasing sequence of numbers becomes constant. -/
theorem settles (s : Nat → Nat) (T : Nat) (dec : ∀ t, T ≤ t → s (t + 1) ≤ s t) :
    ∃ U, T ≤ U ∧ ∀ t, U ≤ t → s t = s U := by
  suffices h : ∀ k j, T ≤ j → s j ≤ k → ∃ U, T ≤ U ∧ ∀ t, U ≤ t → s t = s U from
    h (s T) T (Nat.le_refl _) (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro j hj h0
    refine ⟨j, hj, fun t ht => ?_⟩
    have : s t ≤ s j := by
      induction ht with
      | refl => exact Nat.le_refl _
      | step e ih => exact Nat.le_trans (dec _ (Nat.le_trans hj e)) ih
    omega
  | succ k ih =>
    intro j hj hk
    by_cases h : ∃ u, j ≤ u ∧ s u ≤ k
    · obtain ⟨u, hu, hs⟩ := h
      exact ih u (by omega) hs
    refine ⟨j, hj, fun t ht => ?_⟩
    have h1 : ¬ s t ≤ k := fun e => h ⟨t, ht, e⟩
    have h2 : ¬ s j ≤ k := fun e => h ⟨j, Nat.le_refl _, e⟩
    have : s t ≤ s j := by
      clear h1
      induction ht with
      | refl => exact Nat.le_refl _
      | step e ih' => exact Nat.le_trans (dec _ (Nat.le_trans hj e)) ih'
    omega

/-- The nine cells around `i`. -/
def row (x : Int → Bool) (i : Int) (t : Nat) : Row :=
  ⟨evol x t (i - 4), evol x t (i - 3), evol x t (i - 2), evol x t (i - 1), evol x t i,
    evol x t (i + 1), evol x t (i + 2), evol x t (i + 3), evol x t (i + 4)⟩

theorem evolve (x : Int → Bool) (i : Int) (t : Nat) :
    row x i (t + 1) = tick (row x i t) (evol x t (i - 5)) (evol x t (i + 5)) := by
  have s : ∀ p, evol x (t + 1) p = rule (evol x t (p - 1)) (evol x t p) (evol x t (p + 1)) :=
    fun _ => rfl
  simp only [row, tick, s, Row.mk.injEq]
  have c3 : ∀ {p q r u v w : Int}, p = u → q = v → r = w →
      rule (evol x t p) (evol x t q) (evol x t r) = rule (evol x t u) (evol x t v) (evol x t w) :=
    fun h1 h2 h3 => by rw [h1, h2, h3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | trivial | (apply c3 <;> omega)

/-- The number of black cells among the two at distance `d` from column `i`. -/
def fold (x : Int → Bool) (i : Int) (d : Nat) (t : Nat) : Nat :=
  (evol x t (i - d)).toNat + (evol x t (i + d)).toNat

/-- Eventual periodicity of a sequence of numbers. -/
def Repeats (f : Nat → Nat) : Prop := ∃ T P : Nat, 0 < P ∧ ∀ t, T ≤ t → f (t + P) = f t

theorem repeats_mul {f : Nat → Nat} {T P : Nat} (h : ∀ t, T ≤ t → f (t + P) = f t) (n : Nat) :
    ∀ t, T ≤ t → f (t + n * P) = f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro t ht
    rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih t ht]

def iter (r n : Nat) : Nat → Nat
  | 0 => n
  | k + 1 => follow r (iter r n k)

theorem follow_eq (r n : Nat) : follow r n = follow (if r = 3 then 3 else 0) n := by
  by_cases h : r = 3 <;> simp [follow, h]

theorem iter_eq (r n k : Nat) : iter r n k = iter (if r = 3 then 3 else 0) n k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter, iter, ih, follow_eq]

/-- Both maps return after eight steps, from the first step on. -/
theorem eight (r : Nat) (n : Nat) (hn : n < 128) : iter r n 9 = iter r n 1 := by
  have h : ∀ n : Fin 128, iter 3 n.val 9 = iter 3 n.val 1 ∧ iter 0 n.val 9 = iter 0 n.val 1 := by
    decide +kernel
  rw [iter_eq r n 9, iter_eq r n 1]
  by_cases e : r = 3
  · simpa only [e, ite_true] using (h ⟨n, hn⟩).1
  · simpa only [e, ite_false] using (h ⟨n, hn⟩).2

theorem inner_cells (x : Row) :
    (inner (pack x)).testBit 3 = x.e ∧ (inner (pack x)).testBit 4 = x.f := by
  have tab : ∀ a b c d e f g h i, let u : Row := ⟨a, b, c, d, e, f, g, h, i⟩
    (inner (pack u)).testBit 3 = u.e ∧ (inner (pack u)).testBit 4 = u.f := by decide +kernel
  cases x
  exact tab _ _ _ _ _ _ _ _ _

section
variable {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
include hlo hzero

/-- **Two folded columns.** In a configuration with a leftmost black cell, folded along any column
`i`, the sums at distances 1 and 3 are not both eventually periodic. -/
theorem folded (i : Int) : ¬ (Repeats (fold x i 1) ∧ Repeats (fold x i 3)) := by
  rintro ⟨⟨T₁, P₁, h₁, p₁⟩, ⟨T₂, P₂, h₂, p₂⟩⟩
  let T := max T₁ T₂
  let P := P₂ * P₁
  have hP : 0 < P := Nat.mul_pos h₂ h₁
  have agree : ∀ t, T ≤ t → same (row x i t) (row x i (t + P)) = true := by
    intro t ht
    have a := repeats_mul p₁ P₂ t (by omega)
    have b := repeats_mul p₂ P₁ t (by omega)
    rw [Nat.mul_comm P₁ P₂] at b
    simp only [fold, Int.cast_ofNat_Int] at a b
    simp only [same, row, Bool.and_eq_true, beq_iff_eq]
    exact ⟨a.symm, b.symm⟩
  let w := fun t => pack (row x i t)
  have ok : ∀ t, T ≤ t → legal (rank (w t) (w (t + P))) (rank (w (t + 1)) (w (t + 1 + P)))
      (w t) (w (t + P)) (w (t + 1)) = true := by
    intro t ht
    have cur := agree t ht
    have next := agree (t + 1) (by omega)
    simp only [w]
    rw [show t + 1 + P = t + P + 1 by omega, evolve x i t, evolve x i (t + P)] at next ⊢
    exact step _ _ _ _ _ _ cur next
  obtain ⟨U, hU, stable⟩ := settles (fun t => rank (w t) (w (t + P))) T (by
    intro t ht
    have h := ok t ht
    simp only [legal, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    show rank (w (t + 1)) (w (t + 1 + P)) ≤ rank (w t) (w (t + P))
    omega)
  let r := rank (w U) (w (U + P))
  have kind : ∀ t, U ≤ t → if r = 8 then w t / 16 % 4 = w (t + P) / 16 % 4
      else inner (w (t + 1)) = follow r (inner (w t)) := by
    intro t ht
    have h := ok t (by omega)
    have s1 : rank (w t) (w (t + P)) = r := stable t ht
    have s2 : rank (w (t + 1)) (w (t + 1 + P)) = r := stable (t + 1) (by omega)
    rw [s1, s2] at h
    simp only [legal, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.lt_irrefl, false_or] at h
    split
    · next e => simpa [e] using h.2
    · next e => simpa [e] using h.2
  by_cases e : r = 8
  · have two : ∀ a b c d : Bool, a.toNat + 2 * b.toNat = c.toNat + 2 * d.toNat → a = c ∧ b = d := by
      decide
    have k : ∀ t, U ≤ t → evol x t i = evol x (t + P) i ∧
        evol x t (i + 1) = evol x (t + P) (i + 1) := by
      intro t ht
      have h := kind t ht
      rw [ite_eq_left e] at h
      exact two _ _ _ _ ((pack_cells (row x i t)).2.2.symm.trans
        (h.trans (pack_cells (row x i (t + P))).2.2))
    exact not_adjacent hlo hzero i ⟨U, P, hP, fun t ht => (k t ht).1.symm⟩
      ⟨U, P, hP, fun t ht => (k t ht).2.symm⟩
  · have k : ∀ t, U ≤ t → inner (w (t + 1)) = follow r (inner (w t)) := by
      intro t ht
      have h := kind t ht
      rwa [ite_eq_right e] at h
    have back : ∀ t, U + 1 ≤ t → inner (w (t + 8)) = inner (w t) := by
      intro t ht
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      have it : ∀ n, inner (w (s + n)) = iter r (inner (w s)) n := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [← Nat.add_assoc, k _ (by omega), ih, iter]
      rw [Nat.add_assoc, it 9, it 1]
      exact eight r _ (Nat.mod_lt _ (by decide))
    refine not_adjacent hlo hzero i ⟨U + 1, 8, by decide, fun t ht => ?_⟩
      ⟨U + 1, 8, by decide, fun t ht => ?_⟩
    · have a := (inner_cells (row x i (t + 8))).1
      rw [show inner (pack (row x i (t + 8))) = inner (pack (row x i t)) from back t ht,
        (inner_cells (row x i t)).1] at a
      exact a.symm
    · have a := (inner_cells (row x i (t + 8))).2
      rw [show inner (pack (row x i (t + 8))) = inner (pack (row x i t)) from back t ht,
        (inner_cells (row x i t)).2] at a
      exact a.symm

end

/-- The single black cell, folded along its center column: the numbers of black cells among the two
at distance 1 and among the two at distance 3 are not both eventually periodic. -/
theorem folded_center :
    ¬ (Repeats (fun t => (cell t (-1)).toNat + (cell t 1).toNat) ∧
      Repeats (fun t => (cell t (-3)).toNat + (cell t 3).toNat)) := by
  have h := folded (x := seed) (lo := 0) (by decide) (fun p hp => by simp [seed]; omega) 0
  have e : ∀ d : Nat, fold seed 0 d = fun t => (cell t (-(d : Int))).toNat + (cell t d).toNat := by
    intro d
    funext t
    simp only [fold, evol_seed, Int.zero_sub, Int.zero_add]
  rw [e 1, e 3] at h
  exact h

end Rule30MirrorSums
end Ruliology.CellularAutomata
