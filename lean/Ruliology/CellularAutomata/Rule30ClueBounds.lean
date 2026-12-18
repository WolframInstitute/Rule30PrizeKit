module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Lower bounds on clues for the Rule 30 seed

A clue gives the value in the single-seed evolution at one time and site. The
sites are arbitrary integers and the times are arbitrary natural numbers. There
is no requirement that a clue lie in the region being determined.

The lower bound uses competing initial rows. Some merge with the intended
diagram by tick 15. This restricts what four clues can accomplish even if
the observer can wait arbitrarily long. Other competitors are local changes
to the seed. Their entire future from tick 15 on is charged as distinguishable
by any late clue. Periodic tails reduce the possible early clues to finitely
many positions. A checked tree then covers all choices of four readings.

The question and the cone geometry come from Trevor Cappallo's Forcing Grid.
The upper witnesses at depths one and two are from his December 3 experiments
with Claude. The lower bound here also allows readings outside the triangle.
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30ClueBounds

open Rule30Jen Rule30Realization

/-- The readings of the unknown row at the listed cells match the single seed. -/
def Matches (x : Int → Bool) (C : List (Nat × Int)) : Prop :=
  ∀ c ∈ C, evol x c.1 c.2 = cell c.1 c.2

/-- Determine the cone through date n, including its edges and the initial cell. -/
def PinsCone (C : List (Nat × Int)) (n : Nat) : Prop :=
  ∀ x : Int → Bool, Matches x C →
    ∀ t : Nat, t ≤ n → ∀ i : Int, -(t : Int) ≤ i → i ≤ (t : Int) → evol x t i = cell t i

/-- Determine the initial row within radius r. -/
def PinsRow (C : List (Nat × Int)) (r : Nat) : Prop :=
  ∀ x : Int → Bool, Matches x C →
    ∀ i : Int, -(r : Int) ≤ i → i ≤ (r : Int) → x i = seed i

/-! ### Moving from a cone to the initial row and back -/

private theorem left_cancel {a a' b c : Bool} (h : rule a b c = rule a' b c) : a = a' := by
  revert a a' b c
  decide

private theorem right_zero {a b c : Bool} (h : rule a b c = a) :
    b = false ∧ c = false := by
  revert a b c
  decide

private theorem seed_east (t : Nat) {i : Int} (hi : (t : Int) < i) : cell t i = false := by
  induction t generalizing i with
  | zero => exact decide_eq_false (by omega)
  | succ t ih =>
    rw [cell, ih (i := i-1) (by omega), ih (i := i) (by omega), ih (i := i+1) (by omega)]
    rfl

private theorem east_edge (t : Nat) : cell (t + 1) (t + 1 : Nat) = cell t t := by
  rw [cell, seed_east t (i := (t + 1 : Nat)) (by omega),
    seed_east t (i := ((t+1 : Nat) : Int) + 1) (by omega),
    show ((t+1 : Nat) : Int) - 1 = t by omega]
  cases cell t (t : Int) <;> rfl

private theorem east_strip {n : Nat} {x : Int → Bool}
    (H : ∀ t : Nat, t ≤ n → evol x t t = cell t t)
    (t : Nat) (ht : t ≤ n) (i : Int) (lo : (t : Int) < i)
    (hi : i ≤ 2 * (n : Int) - t) : evol x t i = false := by
  generalize hdist : n - t = dist
  induction dist using Nat.strongRecOn generalizing t i with
  | ind _ ih =>
    have lt : t < n := by omega
    have he := H (t+1) lt
    rw [east_edge, ← H t ht, evol, show ((t+1 : Nat) : Int) - 1 = t by omega] at he
    obtain ⟨h1,h2⟩ := right_zero he
    suffices Z : ∀ j : Nat, (t : Int) + j + 1 ≤ 2 * (n : Int) - t →
        evol x t ((t : Int) + j + 1) = false by
      have z := Z (i - t - 1).toNat (by omega)
      rwa [show (t : Int) + ((i-t-1).toNat : Int) + 1 = i by omega] at z
    intro j
    induction j using Nat.strongRecOn with
    | ind j prev =>
      intro hj
      match j with
      | 0 => simpa using h1
      | 1 => simpa using h2
      | j+2 =>
        let p : Int := t + (j : Int) + 2
        have a : evol x t (p - 1) = false := by
          rw [show p - 1 = (t : Int) + j + 1 by dsimp [p]; omega]
          exact prev j (by omega) (by omega)
        have b : evol x t p = false := by
          rw [show p = (t : Int) + ((j+1 : Nat) : Int) + 1 by dsimp [p]; omega]
          exact prev (j+1) (by omega) (by omega)
        have d : evol x (t+1) p = false :=
          ih (n - (t+1)) (by omega) (t+1) lt p (by dsimp [p]; omega) (by dsimp [p]; omega) rfl
        rw [evol, a, b] at d
        rw [show (t : Int) + ((j+2 : Nat) : Int) + 1 = p+1 by dsimp [p]; omega]
        exact (right_zero d).2

/-- The whole inverted triangle is determined as soon as the cone is. -/
theorem pinsCone_iff {C : List (Nat × Int)} {n : Nat} :
    PinsCone C n ↔ PinsRow C (2*n) := by
  constructor
  · intro h x hx
    have W := h x hx
    have east := east_strip (n := n) (x := x) (fun t ht => W t ht t (by omega) (by omega))
    have rect : ∀ t : Nat, t ≤ n → ∀ i : Int,
        (t : Int) - 2 * n ≤ i → i ≤ 2 * (n : Int) - t → evol x t i = cell t i := by
      intro t ht i lo hi
      generalize hdist : n - t = dist
      induction dist using Nat.strongRecOn generalizing t i with
      | ind _ ih =>
        suffices Q : ∀ j : Nat, (t : Int) - 2*n ≤ -(t : Int) - j →
            evol x t (-(t : Int) - j) = cell t (-(t : Int) - j) by
          by_cases u : i < -(t : Int)
          · have a := Q (-t - i : Int).toNat (by omega)
            rwa [show -(t : Int) - ((-t - i : Int).toNat : Int) = i by omega] at a
          by_cases v : i ≤ (t : Int)
          · exact W t ht i (by omega) v
          rw [east t ht i (by omega) hi, seed_east t (by omega)]
        intro j
        induction j using Nat.strongRecOn with
        | ind j prev =>
          intro hj
          match j with
          | 0 => simpa using W t ht (-t) (by omega) (by omega)
          | j+1 =>
            let p : Int := -(t : Int) - j
            have a : evol x t p = cell t p := prev j (by omega) (by omega)
            have b : evol x t (p+1) = cell t (p+1) := by
              cases j with
              | zero =>
                by_cases hq : p+1 ≤ (t : Int)
                · exact W t ht _ (by dsimp [p]; omega) hq
                rw [east t ht _ (by omega) (by dsimp [p]; omega), seed_east t (by omega)]
              | succ j =>
                dsimp [p]
                rw [show -(t : Int) - ((j : Int)+1) + 1 = -(t : Int) - j by omega]
                exact prev j (by omega) (by omega)
            have d : evol x (t+1) p = cell (t+1) p :=
              ih (n - (t+1)) (by omega) (t+1) (by omega) p (by dsimp [p]; omega)
                (by dsimp [p]; omega) rfl
            rw [evol, cell, a, b] at d
            rw [show -(t : Int) - ((j+1 : Nat) : Int) = p - 1 by dsimp [p]; omega]
            exact left_cancel d
    intro i lo hi
    exact rect 0 (by omega) i (by omega) (by omega)
  · intro h x hx t ht i lo hi
    suffices Q : ∀ j : Nat, ∀ p : Int, (j : Int) - 2*n ≤ p → p ≤ 2 * (n : Int) - j →
        evol x j p = cell j p from Q t i (by omega) (by omega)
    intro j
    induction j with
    | zero => intro p h1 h2; exact h x hx p (by omega) (by omega)
    | succ j ih =>
      intro p h1 h2
      rw [evol, cell, ih (p-1) (by omega) (by omega), ih p (by omega) (by omega),
        ih (p+1) (by omega) (by omega)]


/-! ### Rows with two periodic tails

Use bit 112 for the origin. Starting with 176 bits, copy the outer periods of
12 indefinitely. Through tick 15 a cell sees no more than 15 sites either way.
It therefore has a representative at one of the central 144 positions. -/

private def index (i : Int) : Nat :=
  if i < 48 then (i % 12).toNat
  else if 128 ≤ i then (128 + (i-128) % 12).toNat
  else i.toNat

private def reprSite (p : Int) : Nat :=
  let i := p + 112
  if i < 16 then ((i-16) % 12).toNat
  else if 160 ≤ i then (132 + (i-148) % 12).toNat
  else (i-16).toNat

private theorem repr_lt (p : Int) : reprSite p < 144 := by
  unfold reprSite
  dsimp
  split
  · omega
  · split <;> omega

private theorem index_repr (p j : Int) (l : -15 ≤ j) (h : j ≤ 15) :
    index (p+j+112) = index (16 + (reprSite p : Int) + j) := by
  unfold reprSite
  dsimp
  split
  · unfold index
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    omega
  · split
    · unfold index
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      omega
    · congr 1
      omega

private def rival (z : Nat) (p : Int) : Bool := z.testBit (index (p+112))

private def valid (z : Nat) : Bool :=
  (List.range 176).all fun i => z.testBit (index i) == z.testBit i

private theorem valid_bit {z : Nat} (hz : valid z = true) (i : Nat) (hi : i < 176) :
    z.testBit (index i) = z.testBit i :=
  eq_of_beq (List.all_eq_true.mp hz i (List.mem_range.mpr hi))

-- As in Rule30Window, update a packed row by three bitwise operations.
private def step (u : Nat) : Nat := (u <<< 1) ^^^ (u ||| (u >>> 1))

private def run (z : Nat) : Nat → Nat
  | 0 => z
  | t+1 => step (run z t)

private theorem run_spec (x : Int → Bool) (z : Nat) (t : Nat) (p : Int) (i : Nat) (hi : t ≤ i)
    (h : ∀ j : Int, -(t : Int) ≤ j → j ≤ t → x (p+j) = z.testBit ((i + j : Int).toNat)) :
    evol x t p = (run z t).testBit i := by
  induction t generalizing i p with
  | zero => simpa [run, evol] using h 0 (by omega) (by omega)
  | succ t ih =>
    rw [evol, run, step, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.testBit_shiftRight, decide_eq_true (by omega : i ≥ 1), Bool.true_and]
    unfold rule
    rw [ih (p-1) (i-1) (by omega), ih p i (by omega), ih (p+1) (1+i) (by omega)]
    all_goals
      intro j lo hi'
      first
      | rw [show p+1+j = p+(j+1) by omega, h (j+1) (by omega) (by omega)]
        congr 2
        omega
      | exact h j (by omega) (by omega)
      | rw [show p-1+j = p+(j-1) by omega, h (j-1) (by omega) (by omega)]
        congr 2
        omega

private theorem rival_spec {z : Nat} (hz : valid z = true) {t : Nat} (ht : t ≤ 15) (p : Int) :
    evol (rival z) t p = (run z t).testBit (16 + reprSite p) := by
  refine run_spec _ _ _ _ _ (by omega) ?_
  intro j lo hi
  have hp := repr_lt p
  unfold rival
  rw [index_repr p j (by omega) (by omega)]
  have a : 0 ≤ 16 + (reprSite p : Int) + j := by omega
  have e := valid_bit hz ((16 + (reprSite p : Int) + j).toNat) (by omega)
  rw [Int.toNat_of_nonneg a] at e
  simpa using e

private def origin : Nat := 2^112

private theorem initial_seed : rival origin = seed := by
  funext p
  unfold rival seed origin index
  rw [Nat.testBit_two_pow]
  apply decide_eq_decide.mpr
  split
  · omega
  · split <;> omega

private theorem origin_ok : valid origin = true := by decide +kernel

private def delta (u v : Nat) : Nat := ((u ^^^ v) >>> 16) % 2^144

private theorem different {z t : Nat} (hz : valid z = true) (ht : t ≤ 15) (p : Int)
    (h : evol (rival z) t p ≠ cell t p) :
    (delta (run z t) (run origin t)).testBit (reprSite p) = true := by
  rw [← evol_seed, ← initial_seed, rival_spec hz ht, rival_spec origin_ok ht] at h
  rw [delta, Nat.testBit_mod_two_pow, decide_eq_true (repr_lt p), Bool.true_and,
    Nat.testBit_shiftRight, Nat.testBit_xor]
  revert h
  generalize (run z t).testBit (16 + reprSite p) = a
  generalize (run origin t).testBit (16 + reprSite p) = b
  cases a <;> cases b <;> decide


/-! ### One bit per possible reading

The last bit also covers every date from 15 on. Unless the two entire rows
agree at time 15 we allow every one of those later readings to distinguish them.
This enlarges the choices available to an observer. -/

private def record (z : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => record z n ||| (delta (run z n) (run origin n) <<< (144*n))

private def support (z : Nat) : Nat :=
  record z 15 ||| ((if delta (run z 15) (run origin 15) = 0 then 0 else 1) <<< 2160)

private def code (c : Nat × Int) : Nat :=
  if c.1 < 15 then 144 * c.1 + reprSite c.2 else 2160

private theorem record_mem {z n t : Nat} (ht : t < n) (j : Nat)
    (h : (delta (run z t) (run origin t)).testBit j = true) :
    (record z n).testBit (144*t+j) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [record, Nat.testBit_or]
    by_cases a : t = n
    · subst t
      rw [Nat.testBit_shiftLeft, decide_eq_true (by omega : 144*n+j ≥ 144*n),
        Nat.add_sub_cancel_left, h]
      simp
    · rw [ih (by omega), Bool.true_or]

private theorem after_merge {z : Nat} (hz : valid z = true)
    (h : delta (run z 15) (run origin 15) = 0) (t : Nat) (ht : 15 ≤ t) (p : Int) :
    evol (rival z) t p = cell t p := by
  suffices A : ∀ d : Nat, ∀ i : Int, evol (rival z) (15+d) i = cell (15+d) i by
    simpa [Nat.add_sub_of_le ht] using A (t-15) p
  intro d
  induction d with
  | zero =>
    intro i
    apply Classical.byContradiction
    intro he
    have b := different hz (by decide : 15 ≤ 15) i he
    simp [h] at b
  | succ d ih =>
    intro i
    rw [Nat.add_succ, evol, cell, ih, ih, ih]

private theorem match_of_miss {z : Nat} (hz : valid z = true) (c : Nat × Int)
    (h : (support z).testBit (code c) = false) :
    evol (rival z) c.1 c.2 = cell c.1 c.2 := by
  rw [support, Nat.testBit_or, Bool.or_eq_false_iff, code] at h
  split at h
  · rename_i ht
    apply Classical.byContradiction
    intro ne
    have e := record_mem (z := z) ht _ (different hz (by omega) c.2 ne)
    rw [h.1] at e
    contradiction
  · apply after_merge hz _ _ (by omega)
    by_cases e : delta (run z 15) (run origin 15) = 0
    · exact e
    · have v := h.2
      rw [ite_eq_right e] at v
      exact False.elim ((by decide : (1 <<< 2160 : Nat).testBit 2160 ≠ false) v)

/-- Does the word actually change some initial position within the target? -/
private def changes (r z : Nat) : Bool :=
  ((z ^^^ origin) >>> (112-r)) % (2^(2*r+1)) != 0

private theorem changes_spec {r z : Nat} (hr : r ≤ 4) (h : changes r z = true) :
    ¬ ∀ i : Int, -(r : Int) ≤ i → i ≤ (r : Int) → rival z i = seed i := by
  intro H
  have hz : ((z ^^^ origin) >>> (112-r)) % (2^(2*r+1)) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_xor]
    by_cases hj : j < 2*r+1
    · have a := H ((j : Int) - r) (by omega) (by omega)
      rw [← initial_seed, rival, rival,
        show index ((j : Int)-r+112) = 112-r+j by
          unfold index
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          omega] at a
      simp [a]
    · simp [hj]
  simp [changes, hz] at h


/-! ### The four-reading certificate

Each of four masks represents a set of possible readings for one slot. A node
gives a competing row. If none of the four readings distinguishes that row,
it is the required witness. Otherwise branch on the first slot that does.
Two equal domains allow a swap of slots, so the checker can skip that branch.
-/

private inductive Cut where
  | stop
  | node (z : Nat) (w x y z' : Cut)

private def without (a s : Nat) : Nat := a ^^^ (a &&& s)

private def check (r : Nat) : Cut → Nat → Nat → Nat → Nat → Bool
  | .stop, a, b, c, d => a == 0 || b == 0 || c == 0 || d == 0
  | .node z w x y v, a, b, c, d =>
    let s := support z
    valid z && changes r z &&
      check r w (a &&& s) b c d &&
      (b == a || check r x (without a s) (b &&& s) c d) &&
      (c == a || c == b || check r y (without a s) (without b s) (c &&& s) d) &&
      (d == a || d == b || d == c ||
       check r v (without a s) (without b s) (without c s) (d &&& s))

private def Escapes (r i j k l : Nat) : Prop :=
  ∃ z, valid z = true ∧ changes r z = true ∧
    (support z).testBit i = false ∧ (support z).testBit j = false ∧
    (support z).testBit k = false ∧ (support z).testBit l = false

private def Safe (r a b c d : Nat) : Prop :=
  ∀ i j k l, a.testBit i = true → b.testBit j = true →
    c.testBit k = true → d.testBit l = true → Escapes r i j k l

private theorem keep {a i s : Nat} (h : a.testBit i = true) (e : s.testBit i = false) :
    (without a s).testBit i = true := by simp [without, Nat.testBit_and, Nat.testBit_xor, h, e]

private theorem dropMask {a i s : Nat} (h : (without a s).testBit i = true) :
    a.testBit i = true := by
  rw [without, Nat.testBit_xor, Nat.testBit_and] at h
  cases e : a.testBit i <;> simp_all

private theorem hit {a i s : Nat} (h : a.testBit i = true) (e : s.testBit i = true) :
    (a &&& s).testBit i = true := by simp [Nat.testBit_and, h, e]

private theorem sound {r : Nat} (T : Cut) {a b c d : Nat}
    (h : check r T a b c d = true) : Safe r a b c d := by
  induction T generalizing a b c d with
  | stop =>
    simp only [check, Bool.or_eq_true, beq_iff_eq] at h
    intro i j k l hi hj hk hl
    rcases h with ((e|e)|e)|e <;> simp_all
  | node z w x y v W X Y V =>
    simp only [check, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hz,hr⟩,hw⟩,hx⟩,hy⟩,hv⟩ := h
    have A := W hw
    let s := support z
    have B : Safe r (without a s) (b &&& s) c d := by
      rcases hx with e|e
      · subst b
        intro i j k l hi hj hk hl
        obtain ⟨u,hu,hr',p,q,f,g⟩ := A j i k l hj (dropMask hi) hk hl
        exact ⟨u,hu,hr',q,p,f,g⟩
      · exact X e
    have C : Safe r (without a s) (without b s) (c &&& s) d := by
      rcases hy with (e|e)|e
      · subst c
        intro i j k l hi hj hk hl
        obtain ⟨u,hu,hr',p,q,f,g⟩ := A k j i l hk (dropMask hj) (dropMask hi) hl
        exact ⟨u,hu,hr',f,q,p,g⟩
      · subst c
        intro i j k l hi hj hk hl
        obtain ⟨u,hu,hr',p,q,f,g⟩ := B i k j l hi hk (dropMask hj) hl
        exact ⟨u,hu,hr',p,f,q,g⟩
      · exact Y e
    have D : Safe r (without a s) (without b s) (without c s) (d &&& s) := by
      rcases hv with ((e|e)|e)|e
      · subst d
        intro i j k l hi hj hk hl
        obtain ⟨u,hu,hr',p,q,f,g⟩ := A l j k i hl (dropMask hj) (dropMask hk) (dropMask hi)
        exact ⟨u,hu,hr',g,q,f,p⟩
      · subst d
        intro i j k l hi hj hk hl
        obtain ⟨u,hu,hr',p,q,f,g⟩ := B i l k j hi hl (dropMask hk) (dropMask hj)
        exact ⟨u,hu,hr',p,g,f,q⟩
      · subst d
        intro i j k l hi hj hk hl
        obtain ⟨u,hu,hr',p,q,f,g⟩ := C i j l k hi hj hl (dropMask hk)
        exact ⟨u,hu,hr',p,q,g,f⟩
      · exact V e
    intro i j k l hi hj hk hl
    cases ei : s.testBit i with
    | true => exact A i j k l (hit hi ei) hj hk hl
    | false =>
      cases ej : s.testBit j with
      | true => exact B i j k l (keep hi ei) (hit hj ej) hk hl
      | false =>
        cases ek : s.testBit k with
        | true => exact C i j k l (keep hi ei) (keep hj ej) (hit hk ek) hl
        | false =>
          cases el : s.testBit l with
          | true => exact D i j k l (keep hi ei) (keep hj ej) (keep hk ek) (hit hl el)
          | false => exact ⟨z,hz,hr,ei,ej,ek,el⟩

private def allSlots : Nat := 2^2161 - 1

set_option exponentiation.threshold 2200 in
private theorem coded (c : Nat × Int) : allSlots.testBit (code c) = true := by
  rw [allSlots, Nat.testBit_two_pow_sub_one, decide_eq_true]
  have := repr_lt c.2
  unfold code
  split <;> omega


open Cut in
private def leaf (n : Nat) : Cut := node n stop stop stop stop

open Cut

private def nine1 : Cut :=
  (node 0x16000000000000000000000000000 stop stop (node 0x75d75d75d75d75d6a7cc514514514514514514514514
    stop stop (node 0x12000000000000000000000000000 stop stop stop (node
    0x100100100100110000000000000000000000000000 (leaf 0x28a28a28a28a28a30000000000000000000000000000)
    stop stop stop)) (node 0x12000000000000000000000000000 stop stop (node
    0xfbefbefbefbefbee04b5638e38e38e38e38e38e38e38 stop stop stop (node
    0xf7df7df7df7df7de89a3fd638e38e38e38e38e38e38e stop stop (node 0x14000000000000000000000000000 stop
    stop stop (node 0x6db6db6db6db6db78924924924924924924924924924 (node
    0x5145145145145144476db6db6db6db6db6db6db6db6d stop stop stop (node
    0x7e97e97e97e97e968f2fcc8655f7df7df7df7df7df7d (leaf 0xeaeeaeeaeeaeeaef66189e2351151151151151151151)
    stop stop stop)) stop stop stop)) (node 0x6db6db6db6db6db78924924924924924924924924924 (node
    0x82082082082082092c5f119a69a69a69a69a69a69a69 stop stop stop (leaf
    0x5145145145145144476db6db6db6db6db6db6db6db6d)) stop stop stop))) (node
    0x20020020020020030000000000000000000000000000 (node 0xb15b15b15b15b15a85bd34d34d34d34d34d34d34d34d
    stop stop (leaf 0x100100100100110000000000000000000000000000) stop) stop stop stop))) (node
    0x40140140140140150000000000000000000000000000 (node 0x100100100100118000000000000000000000000000 stop
    stop (node 0xf7df7df7df7df7de89a3fd638e38e38e38e38e38e38e stop stop (node
    0x75d75d75d75d75d6a7cc514514514514514514514514 stop stop stop (node
    0x100100100100110000000000000000000000000000 stop stop (node
    0xbaebaebaebaebaea4d14514514514514514514514514 stop stop stop (node
    0x2f02f02f02f02f1072e79e79e79e79e79e79e79e79e stop stop (node
    0x5e05e05e05e05e1c6a5b9e79e79e79e79e79e79e79e stop stop stop (node
    0x6db6db6db6db6db78924924924924924924924924924 (node 0x8ba8ba8ba8ba8ba9086851addaddaddaddaddaddadda
    stop stop (leaf 0x7e97e97e97e97e968f2fcc8655f7df7df7df7df7df7d) stop) stop stop stop)) stop)) stop))
    (node 0x79e79e79e79e79e60314514514514514514514514514 stop stop (leaf
    0x7df7df7df7df7df642f4d34d34d34d34d34d34d34d34) stop)) stop) stop stop stop))

private def nine2 : Cut :=
  (node 0x6db6db6db6db6db78924924924924924924924924924 (node
    0xdb6db6db6db6db6cd249249249249249249249249249 stop stop (node
    0xd75d75d75d75d75c9514514514514514514514514514 stop stop stop (node
    0x85585585585585597056f62cde05e05e05e05e05e05e stop stop stop (node
    0x5775775775775774d8e0a75af720197e97e97e97e97e stop stop stop (node
    0x8e38e38e38e38e39ad534d34d34d34d34d34d34d34d3 stop stop stop (node
    0x4104104104104117d14514514514514514514514514 stop stop stop (node
    0xf4bf4bf4bf4bf4be3930d91befbefbefbefbefbefbef (leaf 0x2fd2fd2fd2fd2fd35930d91befbefbefbefbefbefbef)
    stop stop stop)))))) (node 0x8a28a28a28a28a299b6db6db6db6db6db6db6db6db6d stop stop stop (node
    0xdf7df7df7df7df7cf0bfac71c71c71c71c71c71c71c7 stop stop stop (node
    0x34d34d34d34d34d25249249249249249249249249249 stop stop stop (node
    0x4cd4cd4cd4cd4cd50000000000000000000000000000 (node 0x7df7df7df7df7df642f4d34d34d34d34d34d34d34d34
    stop stop (node 0x88a88a88a88a88a9becd84abefbefbefbefbefbefbef stop stop stop (node
    0xf7df7df7df7df7de89a3fd638e38e38e38e38e38e38e stop stop (node
    0xd26d26d26d26d26cef4f10daf720197e97e97e97e97e stop stop stop (node
    0xda4da4da4da4da4cc8ba32bdc8065fa5fa5fa5fa5fa5 stop stop stop (node
    0x8178178178178179aef762e79e79e79e79e79e79e79e stop stop (leaf
    0xd6ed6ed6ed6ed6ec7713b9e79e79e79e79e79e79e79e) stop))) (leaf
    0x82082082082082092c5f119a69a69a69a69a69a69a69))) stop) stop stop stop))))) stop stop (node
    0x44544544544544550000000000000000000000000000 (node 0x25225225225225230000000000000000000000000000
    (node 0xaebaebaebaebaebb10228a28a28a28a28a28a28a28a2 stop stop stop (node
    0xa44a44a44a44a44bbfbfac71c71c71c71c71c71c71c7 stop stop (node
    0xf7df7df7df7df7de89a3fd638e38e38e38e38e38e38e stop stop stop (node
    0xf4bf4bf4bf4bf4be3930d91befbefbefbefbefbefbef stop stop stop (node
    0x757757757757757619a73e097e97e97e97e97e97e97e stop stop stop (node
    0xbaebaebaebaebaea4d14514514514514514514514514 stop stop (leaf
    0xe38e38e38e38e38f22534d34d34d34d34d34d34d34d3) stop)))) (leaf
    0xebaebaebaebaebaf698a28a28a28a28a28a28a28a28a))) stop stop (node
    0xc0bc0bc0bc0bc0bd8b42d41041041041041041041041 stop stop (node
    0xdf7df7df7df7df7cf0bfac71c71c71c71c71c71c71c7 stop stop stop (leaf
    0x28a28a28a28a28a30000000000000000000000000000)) stop)) stop stop (node
    0xd2fd2fd2fd2fd2fc2c63fd638e38e38e38e38e38e38e stop stop (node
    0x14514514514514503249249249249249249249249249 (node 0x4d34d34d34d34d350000000000000000000000000000
    stop stop stop (leaf 0xdf7df7df7df7df7cf0bfac71c71c71c71c71c71c71c7)) stop stop stop) stop)))

private def nine3 : Cut :=
  (node 0x15000000000000000000000000000 stop (node 0xbc0bc0bc0bc0bc129c2341041041041041041041041 stop stop
    (node 0xf02f02f02f02f02e442cd41041041041041041041041 stop stop stop (node
    0xd75d75d75d75d75c9514514514514514514514514514 (node 0x6db6db6db6db6db78924924924924924924924924924
    stop stop stop (node 0xba8ba8ba8ba8ba8adc377b3a18618618618618618618 stop stop stop (node
    0xb2cb2cb2cb2cb2ca0b006c71c71c71c71c71c71c71c7 stop stop stop (node
    0x71c71c71c71c71c60e334d34d34d34d34d34d34d34d3 stop stop stop (leaf
    0x1041041041041040d73f119a69a69a69a69a69a69a69))))) stop stop (node
    0x38e38e38e38e38e24a1f4d34d34d34d34d34d34d34d3 stop stop stop (node
    0xd5dd5dd5dd5dd5dcbe20a75af720197e97e97e97e97e stop stop stop (node
    0x28a28a28a28a28a30000000000000000000000000000 (node 0xb2cb2cb2cb2cb2ca0b006c71c71c71c71c71c71c71c7
    stop stop stop (leaf 0x4104104104104117d14514514514514514514514514)) stop stop stop))))) nine2) stop
    (node 0x28a28a28a28a28a30000000000000000000000000000 (node
    0x44544544544544550000000000000000000000000000 (node 0x4cd4cd4cd4cd4cd50000000000000000000000000000
    (node 0xb6db6db6db6db6da3249249249249249249249249249 stop stop (node
    0xbaebaebaebaebaea4d14514514514514514514514514 stop stop stop (node
    0xfbefbefbefbefbee04b5638e38e38e38e38e38e38e38 stop stop stop (leaf
    0xf7df7df7df7df7de89a3fd638e38e38e38e38e38e38e))) (node 0x100100100100110000000000000000000000000000
    stop (node 0x1a000000000000000000000000000 stop stop stop (leaf 0x14000000000000000000000000000)) stop
    stop)) stop stop stop) stop stop stop) stop stop stop))

private def nine4 : Cut :=
  (node 0xb6db6db6db6db6da3249249249249249249249249249 stop stop (node
    0x4104104104104117d14514514514514514514514514 stop stop stop (node
    0x44544544544544550000000000000000000000000000 (node 0x4cd4cd4cd4cd4cd50000000000000000000000000000
    (node 0xb76b76b76b76b76a397ed41041041041041041041041 stop stop stop (node
    0xb62b62b62b62b62ad0c2d41041041041041041041041 stop stop stop (node
    0xb2cb2cb2cb2cb2ca0b006c71c71c71c71c71c71c71c7 stop stop (node
    0x71c71c71c71c71c60e334d34d34d34d34d34d34d34d3 stop stop stop (node
    0x75175175175175167b0099423e05e05e05e05e05e05e stop stop stop (node
    0x82082082082082092c5f119a69a69a69a69a69a69a69 (leaf 0x1041041041041040d73f119a69a69a69a69a69a69a69)
    stop stop stop))) (node 0x75175175175175167b0099423e05e05e05e05e05e05e stop stop (node
    0x71c71c71c71c71c60e334d34d34d34d34d34d34d34d3 stop stop stop (leaf
    0xbc0bc0bc0bc0bc129c2341041041041041041041041)) stop)))) stop stop stop) stop stop stop)) (node
    0xfbefbefbefbefbee04b5638e38e38e38e38e38e38e38 stop stop stop (node
    0x44544544544544550000000000000000000000000000 (node 0x4cd4cd4cd4cd4cd50000000000000000000000000000
    (node 0x2f02f02f02f02f1072e79e79e79e79e79e79e79e79e stop stop (node
    0x4104104104104117d14514514514514514514514514 stop stop stop (node
    0x5d75d75d75d75d743f31451451451451451451451451 (node 0xa4da4da4da4da4dbb411d93445445445445445445445
    stop stop (node 0x1c71c71c71c71c703ecfc4669a69a69a69a69a69a69a stop stop (leaf
    0xf4bf4bf4bf4bf4be3930d91befbefbefbefbefbefbef) stop) stop) stop stop stop)) stop) stop stop stop)
    stop stop stop)))

private def nine5 : Cut :=
  (node 0xf02f02f02f02f02e442cd41041041041041041041041 stop stop (node
    0xfbefbefbefbefbee04b5638e38e38e38e38e38e38e38 stop stop stop (node
    0x5e05e05e05e05e1c6a5b9e79e79e79e79e79e79e79e stop stop stop (node
    0x7817817817817816c6a5b9e79e79e79e79e79e79e79e stop stop stop (node
    0xf7df7df7df7df7de89a3fd638e38e38e38e38e38e38e stop stop (node
    0x5dd5dd5dd5dd5dd4a7e3e8f20197e97e97e97e97e97e (node 0x6db6db6db6db6db78924924924924924924924924924
    stop stop stop (leaf 0x66a66a66a66a66a740eb923041041041041041041041)) stop stop (node
    0x56c56c56c56c56c49c5f119a69a69a69a69a69a69a69 (node 0x28a28a28a28a28a30000000000000000000000000000
    stop stop stop (leaf 0xd75d75d75d75d75c9514514514514514514514514514)) stop stop (leaf
    0x2f02f02f02f02f1072e79e79e79e79e79e79e79e79e))) (node 0x28a28a28a28a28a30000000000000000000000000000
    (node 0x2f02f02f02f02f1072e79e79e79e79e79e79e79e79e stop stop stop (node
    0x6db6db6db6db6db78924924924924924924924924924 (node 0x4cd4cd4cd4cd4cd50000000000000000000000000000
    (node 0x8178178178178179aef762e79e79e79e79e79e79e79e stop stop stop (node
    0xba8ba8ba8ba8ba8adc377b3a18618618618618618618 stop stop (node
    0x51151151151151149679148655f7df7df7df7df7df7d stop stop stop (leaf
    0xbabbabbabbabbabaf0fe7f03c8065fa5fa5fa5fa5fa5)) stop)) stop stop stop) stop stop stop)) stop stop
    stop))))) (node 0x28a28a28a28a28a30000000000000000000000000000 (node
    0x79e79e79e79e79e60314514514514514514514514514 stop stop stop nine4) stop stop (leaf
    0xd75d75d75d75d75c9514514514514514514514514514)))

private def nine6 : Cut :=
  (node 0x19000000000000000000000000000 stop (node 0x75d75d75d75d75d6a7cc514514514514514514514514 stop
    stop nine3 (node 0x7df7df7df7df7df642f4d34d34d34d34d34d34d34d34 stop stop (node
    0xf7df7df7df7df7de89a3fd638e38e38e38e38e38e38e stop stop stop (node
    0xb6db6db6db6db6da3249249249249249249249249249 (node 0x45145145145145150000000000000000000000000000
    stop stop stop (node 0x20820820820820834ce0dd75d75d75d75d75d75d75d7 stop stop (node
    0x1000000000000000000000000000 stop (node 0x28a28a28a28a28a30000000000000000000000000000 stop stop
    stop (leaf 0xd75d75d75d75d75c9514514514514514514514514514)) stop stop) stop)) stop stop (node
    0xb2cb2cb2cb2cb2ca0b006c71c71c71c71c71c71c71c7 stop stop stop (node
    0x4104104104104117d14514514514514514514514514 stop stop (node
    0x100100100100110000000000000000000000000000 stop (node 0x2f02f02f02f02f1072e79e79e79e79e79e79e79e79e
    stop stop stop (node 0x52252252252252243e80a69a69a69a69a69a69a69a69 (node
    0x1c71c71c71c71c703ecfc4669a69a69a69a69a69a69a stop stop stop (leaf
    0x6db6db6db6db6db78924924924924924924924924924)) stop stop stop)) stop stop) stop)))) (node
    0x15000000000000000000000000000 stop nine5 stop (node 0xd75d75d75d75d75c9514514514514514514514514514
    (leaf 0x100100100100100000000000000000000000000000) stop stop stop)))) stop (node
    0x45145145145145150000000000000000000000000000 (node 0x44544544544544550000000000000000000000000000
    (node 0xb6db6db6db6db6da3249249249249249249249249249 stop stop (node
    0x4cd4cd4cd4cd4cd50000000000000000000000000000 (node 0xbaebaebaebaebaea4d14514514514514514514514514
    stop (node 0x100100100100110000000000000000000000000000 stop stop stop (node
    0x12000000000000000000000000000 stop stop stop (node 0x7df7df7df7df7df642f4d34d34d34d34d34d34d34d34
    stop stop (leaf 0xfbefbefbefbefbee04b5638e38e38e38e38e38e38e38) stop))) stop (node
    0x100100100100110000000000000000000000000000 stop (node 0x1a000000000000000000000000000 stop stop stop
    (node 0x75175175175175167b0099423e05e05e05e05e05e05e stop stop (node
    0x4104104104104117d14514514514514514514514514 stop stop stop (node
    0xb62b62b62b62b62ad0c2d41041041041041041041041 stop stop (leaf
    0xba8ba8ba8ba8ba8adc377b3a18618618618618618618) stop)) stop)) stop stop)) stop stop stop) (node
    0x100100100100110000000000000000000000000000 stop (node 0x1a000000000000000000000000000 stop stop stop
    (node 0x14000000000000000000000000000 stop stop (leaf 0x79e79e79e79e79e60314514514514514514514514514)
    stop)) stop stop)) stop stop stop) stop stop stop))

private def nine7 : Cut :=
  (node 0x7df7df7df7df7df642f4d34d34d34d34d34d34d34d34 stop stop (node
    0x4104104104104117d14514514514514514514514514 (node 0x4d34d34d34d34d350000000000000000000000000000
    stop stop (node 0x48948948948948950000000000000000000000000000 stop stop stop (node
    0x20820820820820834ce0dd75d75d75d75d75d75d75d7 stop stop stop (leaf
    0x38e38e38e38e38e24a1f4d34d34d34d34d34d34d34d3))) (node 0x2f02f02f02f02f038b42d41041041041041041041041
    stop stop stop (node 0x5335335335335334689478cd51151151151151151151 stop stop stop (node
    0x6db6db6db6db6db78924924924924924924924924924 stop stop (leaf
    0xdb6db6db6db6db6cd249249249249249249249249249) stop)))) stop stop (node
    0xc30c30c30c30c316f534d34d34d34d34d34d34d34d3 stop stop stop (node
    0xbc0bc0bc0bc0bc0a7b2e79e79e79e79e79e79e79e79e stop stop stop (node
    0x8a28a28a28a28a299b6db6db6db6db6db6db6db6db6d (leaf 0xac2ac2ac2ac2ac2b27a2171ddaddaddaddaddaddadda)
    stop stop stop)))) (node 0x71c71c71c71c71c60e334d34d34d34d34d34d34d34d3 (node
    0x28a28a28a28a28a30000000000000000000000000000 stop stop stop (node
    0x38e38e38e38e38e24a1f4d34d34d34d34d34d34d34d3 stop stop stop (leaf
    0x20820820820820834ce0dd75d75d75d75d75d75d75d7))) stop stop (node
    0x44544544544544550000000000000000000000000000 (node 0x8948948948948949de80a69a69a69a69a69a69a69a69
    (node 0xa8ba8ba8ba8ba8bb88054f6b76b76b76b76b76b76b76 stop stop stop (leaf
    0x69a69a69a69a69a7d249249249249249249249249249)) stop stop (node
    0x5145145145145144476db6db6db6db6db6db6db6db6d stop stop (leaf
    0x5775775775775774d8e0a75af720197e97e97e97e97e) stop)) stop stop stop)))

private def nine8 : Cut :=
  (node 0xfbefbefbefbefbee04b5638e38e38e38e38e38e38e38 stop stop (node
    0x5e05e05e05e05e1c6a5b9e79e79e79e79e79e79e79e stop stop (node
    0xf7df7df7df7df7de89a3fd638e38e38e38e38e38e38e stop stop stop (node
    0x5dd5dd5dd5dd5dd4a7e3e8f20197e97e97e97e97e97e (node 0x6186186186186187b3e9a69a69a69a69a69a69a69a69
    stop stop stop (leaf 0xaebaebaebaebaebb10228a28a28a28a28a28a28a28a2)) stop stop (node
    0xd5dd5dd5dd5dd5dcbe20a75af720197e97e97e97e97e stop stop stop (node
    0x5d75d75d75d75d743f31451451451451451451451451 (node 0x44544544544544550000000000000000000000000000
    stop stop stop (leaf 0xaebaebaebaebaebb10228a28a28a28a28a28a28a28a2)) stop stop (leaf
    0x30c30c30c30c30c2d1baebaebaebaebaebaebaebaeba))))) (node
    0x4104104104104117d14514514514514514514514514 (node 0x4d34d34d34d34d350000000000000000000000000000
    stop stop (node 0x25225225225225230000000000000000000000000000 stop stop stop (node
    0x20820820820820834ce0dd75d75d75d75d75d75d75d7 stop stop stop (leaf
    0x38e38e38e38e38e24a1f4d34d34d34d34d34d34d34d3))) (node 0xc0bc0bc0bc0bc0bd8b42d41041041041041041041041
    stop stop stop (node 0x6db6db6db6db6db78924924924924924924924924924 stop stop (leaf
    0xdb6db6db6db6db6cd249249249249249249249249249) stop))) stop stop (node
    0xc30c30c30c30c316f534d34d34d34d34d34d34d34d3 stop stop stop (leaf
    0x2f02f02f02f02f1072e79e79e79e79e79e79e79e79e)))) (node 0xf02f02f02f02f02e442cd41041041041041041041041
    stop stop stop (node 0xdb6db6db6db6db6cd249249249249249249249249249 (node
    0xa28a28a28a28a28bd249249249249249249249249249 stop stop stop (node
    0x1041041041041040d73f119a69a69a69a69a69a69a69 stop stop stop (node
    0xaebaebaebaebaebb10228a28a28a28a28a28a28a28a2 stop stop (leaf
    0xbaebaebaebaebaea4d14514514514514514514514514) stop))) stop stop (node
    0x30c30c30c30c30c2d1baebaebaebaebaebaebaebaeba stop stop stop (node
    0x82082082082082092c5f119a69a69a69a69a69a69a69 (node 0x2f02f02f02f02f038b42d41041041041041041041041
    stop stop (leaf 0xc0bc0bc0bc0bc0bd8b42d41041041041041041041041) stop) stop stop (node
    0xb62b62b62b62b62ad0c2d41041041041041041041041 stop stop (leaf
    0x8a28a28a28a28a299b6db6db6db6db6db6db6db6db6d) stop))))))

private def nine9 : Cut :=
  (node 0xbc0bc0bc0bc0bc129c2341041041041041041041041 stop stop (node
    0xf02f02f02f02f02e442cd41041041041041041041041 stop stop (node
    0xfbefbefbefbefbee04b5638e38e38e38e38e38e38e38 stop stop stop (node
    0xf3cf3cf3cf3cf3cecedb6db6db6db6db6db6db6db6db stop stop stop (node
    0x77577577577577569a6aa75af720197e97e97e97e97e (node 0x44544544544544550000000000000000000000000000
    stop stop stop (node 0xb6db6db6db6db6da3249249249249249249249249249 stop stop stop (leaf
    0x14514514514514503249249249249249249249249249))) stop stop (node
    0xdb6db6db6db6db6cd249249249249249249249249249 (node 0xb6db6db6db6db6da3249249249249249249249249249
    stop stop stop (node 0xaebaebaebaebaebb10228a28a28a28a28a28a28a28a2 stop stop stop (leaf
    0x14514514514514503249249249249249249249249249))) stop stop (node
    0x5d75d75d75d75d743f31451451451451451451451451 stop stop stop (node
    0x88a88a88a88a88a9becd84abefbefbefbefbefbefbef (node 0x2a22a22a22a22a232acd84abefbefbefbefbefbefbef
    stop stop stop (leaf 0xdf7df7df7df7df7cf0bfac71c71c71c71c71c71c71c7)) stop stop stop)))))) (node
    0x7817817817817816c6a5b9e79e79e79e79e79e79e79e stop stop stop nine7)) (node
    0x75d75d75d75d75d6a7cc514514514514514514514514 stop stop nine8 (node
    0xc30c30c30c30c316f534d34d34d34d34d34d34d34d3 (node 0x28a28a28a28a28a30000000000000000000000000000
    stop stop stop (node 0xd75d75d75d75d75c9514514514514514514514514514 stop stop (node
    0x20820820820820834ce0dd75d75d75d75d75d75d75d7 stop stop stop (leaf
    0x6db6db6db6db6db78924924924924924924924924924)) stop)) stop stop (node
    0x79e79e79e79e79e60314514514514514514514514514 stop stop stop (node
    0x2f02f02f02f02f1072e79e79e79e79e79e79e79e79e stop stop (leaf
    0xb6db6db6db6db6da3249249249249249249249249249) stop)))))

private def nine10 : Cut :=
  (node 0x820820820820821cedb6db6db6db6db6db6db6db6db stop stop nine6 (node
    0x1c000000000000000000000000000 stop (node 0x14000000000000000000000000000 stop nine9 stop (node
    0x13000000000000000000000000000 stop stop (node 0x20020020020020030000000000000000000000000000 (node
    0x79e79e79e79e79e60314514514514514514514514514 stop stop stop (node
    0xbaebaebaebaebaea4d14514514514514514514514514 stop stop stop (node
    0xf7df7df7df7df7de89a3fd638e38e38e38e38e38e38e stop (leaf
    0x7e97e97e97e97e968f2fcc8655f7df7df7df7df7df7d) stop stop))) stop stop stop) (node
    0x1a000000000000000000000000000 stop stop stop (node 0x19000000000000000000000000000 stop (leaf
    0x12000000000000000000000000000) stop stop)))) stop (node 0x15000000000000000000000000000 stop stop
    (node 0x7df7df7df7df7df642f4d34d34d34d34d34d34d34d34 stop stop stop (node
    0x100100100100110000000000000000000000000000 (leaf 0x28a28a28a28a28a30000000000000000000000000000)
    stop stop stop)) (node 0x20020020020020030000000000000000000000000000 (node
    0x100100100100110000000000000000000000000000 stop stop (node
    0xfbefbefbefbefbee04b5638e38e38e38e38e38e38e38 stop stop stop (node
    0x8a28a28a28a28a299b6db6db6db6db6db6db6db6db6d (leaf 0xe38e38e38e38e38f22534d34d34d34d34d34d34d34d3)
    stop stop stop)) (node 0xc30c30c30c30c316f534d34d34d34d34d34d34d34d3 stop stop (node
    0x71c71c71c71c71c60e334d34d34d34d34d34d34d34d3 stop (leaf
    0xf02f02f02f02f02e442cd41041041041041041041041) stop stop) stop)) stop (leaf
    0xc00c00c00c00c00d0000000000000000000000000000) stop))))

private def nine11 : Cut :=
  (node 0xf7df7df7df7df7de89a3fd638e38e38e38e38e38e38e stop (node
    0xd75d75d75d75d75c9514514514514514514514514514 (node 0x6db6db6db6db6db78924924924924924924924924924
    stop stop stop (node 0x100100100100110000000000000000000000000000 stop (node
    0x19000000000000000000000000000 stop stop stop (leaf 0x79e79e79e79e79e60314514514514514514514514514))
    stop (node 0x40040040040040050000000000000000000000000000 (node
    0x757757757757757619a73e097e97e97e97e97e97e97e stop stop stop (node 0x0 stop (leaf
    0x1000000000000000000000000000) stop stop)) stop stop stop))) stop stop (node
    0x757757757757757619a73e097e97e97e97e97e97e97e stop stop stop (node
    0x20020020020020030000000000000000000000000000 (node 0x8a28a28a28a28a299b6db6db6db6db6db6db6db6db6d
    stop stop stop (node 0x100100100100110000000000000000000000000000 stop (node
    0x19000000000000000000000000000 stop stop stop (leaf 0x71c71c71c71c71c60e334d34d34d34d34d34d34d34d3))
    stop stop)) stop stop (node 0x28a28a28a28a28a30000000000000000000000000000 (leaf
    0x80080080080080080000000000000000000000000000) stop stop stop)))) stop (node
    0x20020020020020030000000000000000000000000000 (node 0xb2cb2cb2cb2cb2ca0b006c71c71c71c71c71c71c71c7
    stop stop stop (node 0x79e79e79e79e79e60314514514514514514514514514 stop (node
    0x100100100100110000000000000000000000000000 stop stop stop (node
    0xb6db6db6db6db6da3249249249249249249249249249 stop stop (node
    0x820820820820821cedb6db6db6db6db6db6db6db6db stop stop stop (leaf
    0x7df7df7df7df7df642f4d34d34d34d34d34d34d34d34)) stop)) stop (node
    0xfbefbefbefbefbee04b5638e38e38e38e38e38e38e38 stop stop stop (node 0x19000000000000000000000000000
    stop (node 0x100100100100110000000000000000000000000000 stop (node
    0x100100100100118000000000000000000000000000 stop stop stop (leaf
    0xb5bb5bb5bb5bb5ba106cd41041041041041041041041)) stop (node
    0x71c71c71c71c71c60e334d34d34d34d34d34d34d34d3 stop (leaf
    0xb5bb5bb5bb5bb5ba106cd41041041041041041041041) stop stop)) stop stop)))) stop stop (node 0x0 stop
    (node 0x40140140140140150000000000000000000000000000 stop stop stop (node
    0x1000000000000000000000000000 stop (node 0x19000000000000000000000000000 stop (node
    0xfbefbefbefbefbee04b5638e38e38e38e38e38e38e38 stop stop stop (node
    0x820820820820821cedb6db6db6db6db6db6db6db6db stop stop (node 0x1a000000000000000000000000000 stop
    (leaf 0x13000000000000000000000000000) stop stop) stop)) stop stop) stop stop)) stop stop)))

private def nine12 : Cut :=
  (node 0xbaebaebaebaebaea4d14514514514514514514514514 stop stop (node
    0x820820820820821cedb6db6db6db6db6db6db6db6db stop (node 0xc30c30c30c30c316f534d34d34d34d34d34d34d34d3
    stop stop stop (node 0x100100100100110000000000000000000000000000 stop stop stop (leaf
    0x100100100100112000000000000000000000000000))) stop (node
    0x4104104104104117d14514514514514514514514514 stop stop stop (node
    0x100100100100110000000000000000000000000000 stop (node 0x100100100100118000000000000000000000000000
    stop (node 0x19000000000000000000000000000 stop stop stop (leaf
    0xc30c30c30c30c316f534d34d34d34d34d34d34d34d3)) stop stop) stop stop))) (node
    0x20020020020020030000000000000000000000000000 (node 0xf4bf4bf4bf4bf4be3930d91befbefbefbefbefbefbef
    stop stop (node 0x79e79e79e79e79e60314514514514514514514514514 stop (node
    0x12000000000000000000000000000 stop stop stop (node 0x100100100100110000000000000000000000000000 stop
    stop (node 0xb76b76b76b76b76a397ed41041041041041041041041 stop stop stop (leaf
    0xbc0bc0bc0bc0bc129c2341041041041041041041041)) stop)) stop (node
    0x100100100100110000000000000000000000000000 stop (node 0xb76b76b76b76b76a397ed41041041041041041041041
    stop stop (node 0x2f02f02f02f02f1072e79e79e79e79e79e79e79e79e stop stop stop (leaf
    0xfbefbefbefbefbee04b5638e38e38e38e38e38e38e38)) stop) (node
    0xb76b76b76b76b76a397ed41041041041041041041041 stop (node
    0x820820820820821cedb6db6db6db6db6db6db6db6db stop stop stop (node
    0xdb6db6db6db6db6cd249249249249249249249249249 (leaf 0xa28a28a28a28a28bd249249249249249249249249249)
    stop stop stop)) stop stop) stop)) (node 0x4104104104104117d14514514514514514514514514 stop (leaf
    0x19000000000000000000000000000) stop stop)) stop stop stop))

private def nine13 : Cut :=
  (node 0x100100100100110000000000000000000000000000 stop (node
    0x100100100100118000000000000000000000000000 stop (node 0x40040040040040050000000000000000000000000000
    (node 0xab0ab0ab0ab0ab1feab6dc3daddaddaddaddaddadda stop (node
    0x100100100100114000000000000000000000000000 stop stop (node
    0xb76b76b76b76b76a397ed41041041041041041041041 stop stop stop (leaf
    0x79e79e79e79e79e60314514514514514514514514514)) (node 0x4104104104104117d14514514514514514514514514
    stop stop (leaf 0x79e79e79e79e79e60314514514514514514514514514) stop)) (node
    0x79e79e79e79e79e60314514514514514514514514514 stop stop (node
    0xb76b76b76b76b76a397ed41041041041041041041041 stop stop stop (leaf
    0x4104104104104117d14514514514514514514514514)) (node 0x14000000000000000000000000000 stop (node
    0xb15b15b15b15b15a85bd34d34d34d34d34d34d34d34d stop stop (leaf
    0xb76b76b76b76b76a397ed41041041041041041041041) stop) stop stop)) stop) stop stop stop) (node
    0x79e79e79e79e79e60314514514514514514514514514 stop stop stop (node
    0xb76b76b76b76b76a397ed41041041041041041041041 (leaf 0xa28a28a28a28a28bd249249249249249249249249249)
    stop stop stop)) stop) (node 0x20020020020020030000000000000000000000000000 (node
    0xb76b76b76b76b76a397ed41041041041041041041041 stop (node
    0x80080080080080090000000000000000000000000000 (node 0xa28a28a28a28a28bd249249249249249249249249249
    stop stop stop (leaf 0xa44a44a44a44a44bbfbfac71c71c71c71c71c71c71c7)) stop stop stop) stop (leaf
    0x5e05e05e05e05e1c6a5b9e79e79e79e79e79e79e79e)) stop stop stop) stop)

private def nine14 : Cut :=
  (node 0xb6db6db6db6db6da3249249249249249249249249249 stop stop (node 0x1a000000000000000000000000000
    stop nine12 stop (node 0x820820820820821cedb6db6db6db6db6db6db6db6db stop stop (node
    0x44544544544544550000000000000000000000000000 (node 0x4cd4cd4cd4cd4cd50000000000000000000000000000
    (node 0x4104104104104117d14514514514514514514514514 stop (node
    0x100100100100110000000000000000000000000000 stop stop stop (node
    0x100100100100112000000000000000000000000000 stop stop stop (node
    0x7df7df7df7df7df642f4d34d34d34d34d34d34d34d34 stop stop (leaf
    0xf7df7df7df7df7de89a3fd638e38e38e38e38e38e38e) stop))) stop (node
    0x100100100100110000000000000000000000000000 stop (node 0x6db6db6db6db6db78924924924924924924924924924
    (node 0xdaddaddaddaddadcd97ed41041041041041041041041 stop stop (node
    0x5e05e05e05e05e1c6a5b9e79e79e79e79e79e79e79e stop stop stop (node
    0xd75d75d75d75d75c9514514514514514514514514514 stop stop stop (node 0x19000000000000000000000000000
    stop (leaf 0x100100100100118000000000000000000000000000) stop stop))) stop) stop stop stop) stop
    stop)) stop stop stop) stop stop stop) nine13)) (node 0x100100100100110000000000000000000000000000
    stop (node 0x100100100100118000000000000000000000000000 stop (node 0x19000000000000000000000000000
    stop stop stop (node 0x4104104104104117d14514514514514514514514514 stop stop (node
    0x14000000000000000000000000000 stop (node 0xbc0bc0bc0bc0bc129c2341041041041041041041041 stop stop
    (leaf 0xfbefbefbefbefbee04b5638e38e38e38e38e38e38e38) stop) stop stop) stop)) stop stop) stop stop))

private def nine15 : Cut :=
  (node 0xbaebaebaebaebaea4d14514514514514514514514514 stop (node
    0x100100100100118000000000000000000000000000 stop stop stop (node
    0x6db6db6db6db6db78924924924924924924924924924 (node 0x35335335335335325249249249249249249249249249
    stop stop (node 0x80080080080080098000000000000000000000000000 stop stop stop (node
    0x80080080080080090000000000000000000000000000 stop stop stop (node
    0xdb6db6db6db6db6cd249249249249249249249249249 stop stop (node
    0x30c30c30c30c30c2d1baebaebaebaebaebaebaebaeba stop (node 0x16000000000000000000000000000 stop stop
    stop (node 0x14000000000000000000000000000 stop stop stop (node
    0x7df7df7df7df7df642f4d34d34d34d34d34d34d34d34 stop stop (leaf
    0x8ad8ad8ad8ad8ad92913b9e79e79e79e79e79e79e79e) stop))) (node
    0xb62b62b62b62b62ad0c2d41041041041041041041041 stop (node
    0x5d75d75d75d75d743f31451451451451451451451451 stop stop (leaf
    0x8ad8ad8ad8ad8ad92913b9e79e79e79e79e79e79e79e) stop) (node
    0x820820820820821cedb6db6db6db6db6db6db6db6db stop (node 0x2f02f02f02f02f1072e79e79e79e79e79e79e79e79e
    stop stop stop (node 0x13000000000000000000000000000 stop stop (leaf
    0x7e97e97e97e97e968f2fcc8655f7df7df7df7df7df7d) stop)) stop stop) stop) stop) stop))) stop) stop (node
    0x14514514514514503249249249249249249249249249 stop stop (leaf
    0xa28a28a28a28a28bd249249249249249249249249249) stop) stop)) (node
    0x820820820820821cedb6db6db6db6db6db6db6db6db stop (node 0xc30c30c30c30c316f534d34d34d34d34d34d34d34d3
    stop stop stop (node 0x14000000000000000000000000000 stop stop stop (node
    0x100100100100114000000000000000000000000000 stop stop stop (node
    0xab0ab0ab0ab0ab1feab6dc3daddaddaddaddaddadda stop stop (leaf
    0xf02f02f02f02f02e442cd41041041041041041041041) stop)))) stop stop) stop)

private def nine16 : Cut :=
  (node 0x100100100100110000000000000000000000000000 stop (node
    0x4104104104104117d14514514514514514514514514 stop stop (node
    0xb6db6db6db6db6da3249249249249249249249249249 stop stop (node
    0xbaebaebaebaebaea4d14514514514514514514514514 stop stop stop (node
    0x820820820820821cedb6db6db6db6db6db6db6db6db stop stop stop (leaf
    0x71c71c71c71c71c60e334d34d34d34d34d34d34d34d3))) (node 0x100100100100111000000000000000000000000000
    stop (node 0xb5bb5bb5bb5bb5ba106cd41041041041041041041041 stop stop (node
    0x71c71c71c71c71c60e334d34d34d34d34d34d34d34d3 stop stop (leaf
    0xbb5bb5bb5bb5bb5ab713b9e79e79e79e79e79e79e79e) stop) stop) stop stop)) (node
    0xb6db6db6db6db6da3249249249249249249249249249 stop stop (node
    0x100100100100118000000000000000000000000000 stop stop stop (node
    0x7df7df7df7df7df642f4d34d34d34d34d34d34d34d34 stop (node 0x12000000000000000000000000000 stop stop
    stop (leaf 0x1a000000000000000000000000000)) (node 0x820820820820821cedb6db6db6db6db6db6db6db6db stop
    stop (node 0xf4bf4bf4bf4bf4be3930d91befbefbefbefbefbefbef stop stop stop (node
    0xbaebaebaebaebaea4d14514514514514514514514514 stop stop stop (leaf
    0xf7df7df7df7df7de89a3fd638e38e38e38e38e38e38e))) (leaf
    0xc30c30c30c30c316f534d34d34d34d34d34d34d34d3)) stop)) stop)) (node
    0x820820820820821cedb6db6db6db6db6db6db6db6db stop (node
    0xb76b76b76b76b76a397ed41041041041041041041041 stop stop stop (node
    0xfbefbefbefbefbee04b5638e38e38e38e38e38e38e38 stop (node 0x16000000000000000000000000000 stop stop
    stop (node 0xdb6db6db6db6db6cd249249249249249249249249249 (leaf
    0xa28a28a28a28a28bd249249249249249249249249249) stop stop stop)) stop (node 0x0 (node
    0x20020020020020020000000000000000000000000000 stop stop stop (leaf
    0x80080080080080090000000000000000000000000000)) stop stop stop))) stop (node
    0xbc0bc0bc0bc0bc0a7b2e79e79e79e79e79e79e79e79e stop (node 0x16000000000000000000000000000 stop (node
    0xbaebaebaebaebaea4d14514514514514514514514514 stop (node
    0xfbefbefbefbefbee04b5638e38e38e38e38e38e38e38 stop stop stop (leaf
    0xbc0bc0bc0bc0bc129c2341041041041041041041041)) stop (node
    0x79e79e79e79e79e60314514514514514514514514514 stop (leaf
    0xfbefbefbefbefbee04b5638e38e38e38e38e38e38e38) stop stop)) stop stop) stop stop)) (node
    0xb6db6db6db6db6da3249249249249249249249249249 stop (node 0x100100100100118000000000000000000000000000
    stop stop stop (node 0x4104104104104117d14514514514514514514514514 stop stop (node
    0x76b76b76b76b76b6fd9c341041041041041041041041 stop stop (node
    0x79e79e79e79e79e60314514514514514514514514514 stop stop (node
    0xab0ab0ab0ab0ab1feab6dc3daddaddaddaddaddadda stop stop stop (node 0x1c000000000000000000000000000
    stop stop stop (node 0x0 (node 0x3cf3cf3cf3cf3cf24280a69a69a69a69a69a69a69a69 stop stop stop (leaf
    0x14000000000000000000000000000)) stop stop stop))) (node 0x100100100100114000000000000000000000000000
    stop stop (node 0x5d75d75d75d75d743f31451451451451451451451451 (leaf
    0xa44a44a44a44a44bbfbfac71c71c71c71c71c71c71c7) stop stop stop) stop)) (node
    0x8948948948948949de80a69a69a69a69a69a69a69a69 (leaf 0xa66a66a66a66a66befd5041041041041041041041041)
    stop stop stop)) (leaf 0x100100100100114000000000000000000000000000))) nine15 stop))

private def nine17 : Cut :=
  (node 0xfffffffffffffffe7fffffffffffffffffffffffffff stop (node 0x18000000000000000000000000000 stop
    stop (node 0x820820820820821cedb6db6db6db6db6db6db6db6db stop stop (node
    0x16000000000000000000000000000 stop stop stop (node 0x28a28a28a28a28a30000000000000000000000000000
    (node 0xc30c30c30c30c316f534d34d34d34d34d34d34d34d3 stop stop stop (node
    0x100100100100110000000000000000000000000000 stop stop stop (node
    0xbaebaebaebaebaea4d14514514514514514514514514 stop stop (leaf
    0x75d75d75d75d75d6a7cc514514514514514514514514) stop))) stop stop stop)) (node
    0xf3cf3cf3cf3cf3cecedb6db6db6db6db6db6db6db6db stop stop stop nine1)) stop) (node
    0x18000000000000000000000000000 stop (node 0x16000000000000000000000000000 stop nine10 nine11 (node
    0x28a28a28a28a28a30000000000000000000000000000 nine14 stop (leaf
    0x45145145145145150000000000000000000000000000) stop)) stop (node
    0x28a28a28a28a28a30000000000000000000000000000 (node 0x44544544544544550000000000000000000000000000
    (node 0x4cd4cd4cd4cd4cd50000000000000000000000000000 nine16 stop (node
    0x20020020020020030000000000000000000000000000 stop stop stop (node
    0x82082082082082092c5f119a69a69a69a69a69a69a69 stop (node
    0x80080080080080090000000000000000000000000000 stop stop stop (node
    0xdb6db6db6db6db6cd249249249249249249249249249 stop stop (node
    0xb6db6db6db6db6da3249249249249249249249249249 stop stop (node
    0x561561561561561432e1f62cde05e05e05e05e05e05e stop (leaf
    0x8a28a28a28a28a299b6db6db6db6db6db6db6db6db6d) stop stop) stop) stop)) stop stop)) stop) stop (node
    0x20020020020020030000000000000000000000000000 stop stop stop (node
    0xa28a28a28a28a28bd249249249249249249249249249 stop (node
    0x80080080080080080000000000000000000000000000 stop stop stop (leaf
    0xba8ba8ba8ba8ba8adc377b3a18618618618618618618)) stop stop)) stop) stop (leaf
    0x45145145145145150000000000000000000000000000) stop)) stop)

private def nine18 : Cut :=
  (node 0x8a28a28a28a28a299b6db6db6db6db6db6db6db6db6d (node
    0x3cf3cf3cf3cf3cf24280a69a69a69a69a69a69a69a69 stop stop stop (node
    0x2f02f02f02f02f1072e79e79e79e79e79e79e79e79e stop stop stop (node
    0x82082082082082092c5f119a69a69a69a69a69a69a69 stop stop stop (node
    0xfffffffffffffffe7fffffffffffffffffffffffffff stop stop (node
    0x28a28a28a28a28a30000000000000000000000000000 stop stop stop (leaf
    0xaebaebaebaebaebb10228a28a28a28a28a28a28a28a2)) stop)))) stop stop (node
    0x912912912912912891014d34d34d34d34d34d34d34d3 stop stop (node
    0x4a44a44a44a44a45267e2334d34d34d34d34d34d34d3 stop stop stop (node
    0x1041041041041040d73f119a69a69a69a69a69a69a69 stop stop stop (node
    0x5e05e05e05e05e046ef762e79e79e79e79e79e79e79e (node 0x20820820820820834ce0dd75d75d75d75d75d75d75d7
    stop stop stop (leaf 0x9249249249249248bfffffffffffffffffffffffffff)) stop stop (node
    0x20820820820820834ce0dd75d75d75d75d75d75d75d7 (node 0x820820820820821cedb6db6db6db6db6db6db6db6db
    stop stop stop (leaf 0x8e38e38e38e38e39ad534d34d34d34d34d34d34d34d3)) stop stop stop)))) (node
    0x9249249249249248bfffffffffffffffffffffffffff (node 0x9a99a99a99a99a98e17d041041041041041041041041
    stop stop stop (node 0xa69a69a69a69a69b7b6db6db6db6db6db6db6db6db6d stop stop stop (node
    0xa66a66a66a66a66befd5041041041041041041041041 stop stop stop (node
    0xfffffffffffffffe7fffffffffffffffffffffffffff stop stop (node
    0x2f02f02f02f02f038b42d41041041041041041041041 stop stop stop (leaf
    0xb6db6db6db6db6da3249249249249249249249249249)) (leaf
    0x71c71c71c71c71c60e334d34d34d34d34d34d34d34d3))))) stop stop (node
    0x82082082082082092c5f119a69a69a69a69a69a69a69 stop stop stop (node
    0x1041041041041040d73f119a69a69a69a69a69a69a69 stop stop (node
    0x1781781781781780d69e79e79e79e79e79e79e79e79e (node 0xe05e05e05e05e05f569e79e79e79e79e79e79e79e79e
    stop stop stop (leaf 0x49249249249249250000000000000000000000000000)) stop stop stop) stop)))))

private def nine19 : Cut :=
  (node 0xfffffffffffffffe7fffffffffffffffffffffffffff (node
    0x49249249249249250000000000000000000000000000 stop stop (node
    0xd34d34d34d34d34cfd14514514514514514514514514 stop stop stop (node
    0x820820820820821cedb6db6db6db6db6db6db6db6db stop stop stop (node
    0x82082082082082092c5f119a69a69a69a69a69a69a69 stop stop (node
    0xcb2cb2cb2cb2cb2d2c0cd34d34d34d34d34d34d34d34 stop stop stop (node
    0xd75d75d75d75d75c9514514514514514514514514514 (leaf 0x20820820820820834ce0dd75d75d75d75d75d75d75d7)
    stop stop stop)) stop))) (node 0x9249249249249248bfffffffffffffffffffffffffff stop stop stop (node
    0x14514514514514503249249249249249249249249249 (node 0xa28a28a28a28a28bd249249249249249249249249249
    stop stop (node 0xe38e38e38e38e38f22534d34d34d34d34d34d34d34d3 stop stop (node
    0xebaebaebaebaebaf698a28a28a28a28a28a28a28a28a stop stop stop (leaf
    0x82082082082082092c5f119a69a69a69a69a69a69a69)) stop) stop) stop (node
    0x1c71c71c71c71c703ecfc4669a69a69a69a69a69a69a stop stop (leaf
    0xc30c30c30c30c316f534d34d34d34d34d34d34d34d3) stop) stop))) stop stop (node
    0xbaebaebaebaebaea4d14514514514514514514514514 stop stop (node
    0x6db6db6db6db6db78924924924924924924924924924 (node 0x20820820820820834ce0dd75d75d75d75d75d75d75d7
    stop stop (node 0xaebaebaebaebaebb10228a28a28a28a28a28a28a28a2 stop stop stop (leaf
    0x71c71c71c71c71c60e334d34d34d34d34d34d34d34d3)) (node 0xfbefbefbefbefbee04b5638e38e38e38e38e38e38e38
    stop stop (leaf 0xbb5bb5bb5bb5bb5ab713b9e79e79e79e79e79e79e79e) stop)) stop stop (node
    0x82082082082082092c5f119a69a69a69a69a69a69a69 stop stop (node
    0x28a28a28a28a28a30000000000000000000000000000 stop stop stop (leaf
    0x45145145145145150000000000000000000000000000)) stop)) (node
    0xaebaebaebaebaebb10228a28a28a28a28a28a28a28a2 stop stop (node
    0x86186186186186199b6db6db6db6db6db6db6db6db6d stop stop (node
    0x8178178178178179aef762e79e79e79e79e79e79e79e stop stop stop (leaf
    0x5e05e05e05e05e046ef762e79e79e79e79e79e79e79e)) (node 0x5d75d75d75d75d743f31451451451451451451451451
    (leaf 0x71c71c71c71c71c60e334d34d34d34d34d34d34d34d3) stop stop stop)) (node
    0x5145145145145144476db6db6db6db6db6db6db6db6d (node 0x45145145145145150000000000000000000000000000
    stop stop (node 0x2912912912912913bc7aebaebaebaebaebaebaebaeba stop stop stop (leaf
    0xc71c71c71c71c71d461f4d34d34d34d34d34d34d34d3)) stop) stop (leaf
    0x71c71c71c71c71c60e334d34d34d34d34d34d34d34d3) stop))))

private def nine20 : Cut :=
  (node 0xdb6db6db6db6db6cd249249249249249249249249249 (node
    0xfffffffffffffffe7fffffffffffffffffffffffffff stop stop (node
    0xb6db6db6db6db6da3249249249249249249249249249 stop stop stop (node
    0x9e79e79e79e79e78bfffffffffffffffffffffffffff stop stop stop (node
    0x20820820820820834ce0dd75d75d75d75d75d75d75d7 stop stop stop (leaf
    0x2f02f02f02f02f1072e79e79e79e79e79e79e79e79e)))) (node 0x6db6db6db6db6db78924924924924924924924924924
    stop stop (node 0x2f02f02f02f02f1072e79e79e79e79e79e79e79e79e stop stop stop (node
    0xbc0bc0bc0bc0bc0a7b2e79e79e79e79e79e79e79e79e stop stop stop (node
    0x4cd4cd4cd4cd4cd50000000000000000000000000000 stop stop (node
    0x3cf3cf3cf3cf3cf24280a69a69a69a69a69a69a69a69 stop stop stop (node
    0xdf7df7df7df7df7cf0bfac71c71c71c71c71c71c71c7 stop stop stop (leaf
    0x82082082082082092c5f119a69a69a69a69a69a69a69))) stop))) (node
    0xb6db6db6db6db6da3249249249249249249249249249 stop stop (node
    0xe38e38e38e38e38f22534d34d34d34d34d34d34d34d3 stop stop stop (node
    0x5d75d75d75d75d743f31451451451451451451451451 stop stop stop (leaf
    0x20820820820820834ce0dd75d75d75d75d75d75d75d7))) (node 0x82082082082082092c5f119a69a69a69a69a69a69a69
    stop stop (node 0xe38e38e38e38e38f22534d34d34d34d34d34d34d34d3 stop stop stop (node
    0xd75d75d75d75d75c9514514514514514514514514514 stop stop (leaf
    0x14514514514514503249249249249249249249249249) stop)) stop)))) stop (node
    0x9a69a69a69a69a6827cc514514514514514514514514 stop stop (node
    0xbaebaebaebaebaea4d14514514514514514514514514 (node 0x14514514514514503249249249249249249249249249
    stop stop stop (node 0x4104104104104117d14514514514514514514514514 stop stop stop (node
    0x1041041041041040d73f119a69a69a69a69a69a69a69 stop stop stop (node
    0x49249249249249250000000000000000000000000000 stop stop (node
    0x820820820820821cedb6db6db6db6db6db6db6db6db stop stop stop (node
    0x1c71c71c71c71c703ecfc4669a69a69a69a69a69a69a stop stop stop (node
    0x12912912912912907fbfac71c71c71c71c71c71c71c7 (leaf 0xa44a44a44a44a44bbfbfac71c71c71c71c71c71c71c7)
    stop stop stop))) stop)))) stop stop (node 0xfbefbefbefbefbee04b5638e38e38e38e38e38e38e38 stop stop
    stop (node 0xfffffffffffffffe7fffffffffffffffffffffffffff (node
    0xa28a28a28a28a28bd249249249249249249249249249 stop stop stop (node
    0x1041041041041040d73f119a69a69a69a69a69a69a69 stop stop stop (node
    0xa22a22a22a22a22b2df5041041041041041041041041 stop stop (leaf
    0x820820820820821cedb6db6db6db6db6db6db6db6db) stop))) stop stop (node
    0xbefbefbefbefbefa7263fd638e38e38e38e38e38e38e stop stop stop (node
    0x4104104104104117d14514514514514514514514514 (node 0x6186186186186187b3e9a69a69a69a69a69a69a69a69
    stop stop stop (leaf 0x1041041041041040d73f119a69a69a69a69a69a69a69)) stop stop (node
    0xaeeaeeaeeaeeaeebb50632bdc8065fa5fa5fa5fa5fa5 stop stop (leaf
    0xbbabbabbabbabbaa4522b8cd51151151151151151151) stop)))))) nine18) nine19)

private def nine21 : Cut :=
  (node 0x49249249249249250000000000000000000000000000 (node
    0xfffffffffffffffe7fffffffffffffffffffffffffff stop stop (node
    0x9e79e79e79e79e78bfffffffffffffffffffffffffff stop stop stop (node 0x1c000000000000000000000000000
    stop (leaf 0x12000000000000000000000000000) stop stop)) (node 0x12000000000000000000000000000 stop
    (node 0x1c000000000000000000000000000 stop stop stop (node 0x1000000000000000000000000000 stop stop
    (node 0xb6db6db6db6db6da3249249249249249249249249249 (leaf
    0x5d75d75d75d75d743f31451451451451451451451451) stop stop stop) stop)) stop stop)) stop (node
    0x820820820820821cedb6db6db6db6db6db6db6db6db stop stop stop (node
    0xc00c00c00c00c00d0000000000000000000000000000 stop stop (node
    0x9249249249249248bfffffffffffffffffffffffffff stop stop (node
    0x8a28a28a28a28a299b6db6db6db6db6db6db6db6db6d stop stop (node 0x1000000000000000000000000000 stop
    stop stop (node 0x1041041041041040d73f119a69a69a69a69a69a69a69 stop stop stop (node
    0x4000000000000000000000000000 stop (node 0x1c000000000000000000000000000 stop stop stop (node
    0x12000000000000000000000000000 stop (node 0x60060060060060070000000000000000000000000000 (node
    0x14514514514514503249249249249249249249249249 stop stop stop (leaf
    0x12912912912912907fbfac71c71c71c71c71c71c71c7)) stop stop stop) stop stop)) stop stop))) (node
    0xdb6db6db6db6db6cd249249249249249249249249249 stop stop stop (node
    0xd34d34d34d34d34cfd14514514514514514514514514 stop (leaf
    0xd26d26d26d26d26cef4f10daf720197e97e97e97e97e) stop stop))) stop) stop)) stop)

private def nine22 : Cut :=
  (node 0x820820820820821cedb6db6db6db6db6db6db6db6db stop (node 0x19000000000000000000000000000 stop stop
    stop (node 0x12000000000000000000000000000 stop stop stop (node 0x15000000000000000000000000000 stop
    stop stop (node 0x9249249249249248bfffffffffffffffffffffffffff stop stop (node
    0xdb6db6db6db6db6cd249249249249249249249249249 stop stop (node
    0x1041041041041040d73f119a69a69a69a69a69a69a69 stop stop stop (node
    0xbc0bc0bc0bc0bc129c2341041041041041041041041 (leaf 0xf02f02f02f02f02e442cd41041041041041041041041)
    stop stop stop)) (node 0x0 stop stop (leaf 0x8a28a28a28a28a299b6db6db6db6db6db6db6db6db6d) stop))
    stop)))) stop (node 0x9249249249249248bfffffffffffffffffffffffffff stop stop (node
    0xc00c00c00c00c00d0000000000000000000000000000 stop (node
    0x80080080080080098000000000000000000000000000 stop stop (node 0x13000000000000000000000000000 stop
    stop stop (leaf 0x18618618618618602ff638e38e38e38e38e38e38e38e)) stop) (node
    0x8a28a28a28a28a299b6db6db6db6db6db6db6db6db6d stop stop (node
    0x18618618618618602ff638e38e38e38e38e38e38e38e stop (node 0x100100100100110000000000000000000000000000
    (node 0xa28a28a28a28a28bd249249249249249249249249249 stop stop stop (node
    0xad8ad8ad8ad8ad8bab1ef586f720197e97e97e97e97e stop (leaf
    0xbc0bc0bc0bc0bc129c2341041041041041041041041) stop stop)) stop stop (node
    0x1a000000000000000000000000000 stop (leaf 0x100100100100100000000000000000000000000000) stop stop))
    stop (node 0x13000000000000000000000000000 stop (node 0x60060060060060070000000000000000000000000000
    (node 0x14514514514514503249249249249249249249249249 stop stop stop (leaf
    0x12912912912912907fbfac71c71c71c71c71c71c71c7)) (node 0xf02f02f02f02f02e442cd41041041041041041041041
    stop stop stop (leaf 0x1041041041041040d73f119a69a69a69a69a69a69a69)) stop stop) stop stop)) (leaf
    0xdb6db6db6db6db6cd249249249249249249249249249)) stop) stop))

private def nine23 : Cut :=
  (node 0x16000000000000000000000000000 stop (node 0x15000000000000000000000000000 stop (node
    0x13000000000000000000000000000 stop nine20 stop (node 0x14000000000000000000000000000 stop stop stop
    (node 0x1a000000000000000000000000000 stop stop stop (node 0x19000000000000000000000000000 stop stop
    stop (node 0xdb6db6db6db6db6cd249249249249249249249249249 (node
    0xfffffffffffffffe7fffffffffffffffffffffffffff stop stop (leaf
    0xb6db6db6db6db6da3249249249249249249249249249) stop) stop (node 0x0 stop stop stop (node
    0x9a69a69a69a69a6827cc514514514514514514514514 stop stop (node
    0xbaebaebaebaebaea4d14514514514514514514514514 (leaf 0x14514514514514503249249249249249249249249249)
    stop stop stop) stop)) stop))))) stop nine21) stop (node
    0x49249249249249250000000000000000000000000000 (node 0xfffffffffffffffe7fffffffffffffffffffffffffff
    stop stop (node 0x9e79e79e79e79e78bfffffffffffffffffffffffffff stop stop stop (node
    0xaebaebaebaebaebb10228a28a28a28a28a28a28a28a2 stop (node
    0x20020020020020030000000000000000000000000000 (leaf 0x28a28a28a28a28a30000000000000000000000000000)
    stop stop stop) stop stop)) (node 0x19000000000000000000000000000 stop (node
    0xaebaebaebaebaebb10228a28a28a28a28a28a28a28a2 stop (node 0x0 stop stop (node
    0x20020020020020020000000000000000000000000000 (leaf 0x5bb5bb5bb5bb5bb4169e79e79e79e79e79e79e79e79e)
    stop stop stop) stop) (node 0x20020020020020030000000000000000000000000000 (node
    0x79e79e79e79e79e60314514514514514514514514514 stop stop (node
    0x6db6db6db6db6db78924924924924924924924924924 stop stop (leaf
    0x28a28a28a28a28a30000000000000000000000000000) stop) stop) stop (node
    0xd75d75d75d75d75c9514514514514514514514514514 (node 0x100100100100110000000000000000000000000000 stop
    (leaf 0x2f02f02f02f02f1072e79e79e79e79e79e79e79e79e) stop stop) stop (node 0x0 stop (node
    0x8a28a28a28a28a299b6db6db6db6db6db6db6db6db6d (node 0x2f02f02f02f02f1072e79e79e79e79e79e79e79e79e
    stop (leaf 0x80080080080080090000000000000000000000000000) stop stop) stop stop stop) stop stop) stop)
    stop) stop) stop stop)) stop nine22 stop))

private def nine24 : Cut :=
  (node 0xc00c00c00c00c00d0000000000000000000000000000 stop stop (node
    0x100100100100110000000000000000000000000000 (node 0xb76b76b76b76b76a397ed41041041041041041041041 stop
    stop stop (node 0x9249249249249248bfffffffffffffffffffffffffff stop stop (node
    0xfbefbefbefbefbee04b5638e38e38e38e38e38e38e38 stop (node 0x16000000000000000000000000000 stop stop
    stop (node 0xdb6db6db6db6db6cd249249249249249249249249249 stop stop (leaf
    0xa28a28a28a28a28bd249249249249249249249249249) stop)) stop (node 0x0 stop stop (node
    0x20020020020020020000000000000000000000000000 stop stop stop (leaf
    0x80080080080080090000000000000000000000000000)) stop)) stop)) stop stop (node
    0x100100100100118000000000000000000000000000 stop stop stop (node
    0x9249249249249248bfffffffffffffffffffffffffff stop stop (node
    0xdb6db6db6db6db6cd249249249249249249249249249 stop (node
    0x8a28a28a28a28a299b6db6db6db6db6db6db6db6db6d stop stop (node
    0x18618618618618602ff638e38e38e38e38e38e38e38e stop stop stop (node
    0x11511511511511507ea5b9e79e79e79e79e79e79e79e stop stop stop (leaf 0x0))) stop) (node
    0x14514514514514503249249249249249249249249249 (leaf 0xa28a28a28a28a28bd249249249249249249249249249)
    stop stop stop) stop) stop))) (node 0x9249249249249248bfffffffffffffffffffffffffff stop stop (node
    0x8000000000000000000000000000 stop stop stop (node 0xdb6db6db6db6db6cd249249249249249249249249249
    stop (node 0xd34d34d34d34d34cfd14514514514514514514514514 stop stop (leaf
    0x18618618618618602ff638e38e38e38e38e38e38e38e) stop) (node
    0x80080080080080098000000000000000000000000000 stop stop stop (node
    0x1041041041041040d73f119a69a69a69a69a69a69a69 stop (leaf
    0x18618618618618602ff638e38e38e38e38e38e38e38e) stop stop)) stop)) stop))

private def nine25 : Cut :=
  (node 0x49249249249249250000000000000000000000000000 (node
    0xfffffffffffffffe7fffffffffffffffffffffffffff stop (node 0x16000000000000000000000000000 stop stop
    stop (node 0x12000000000000000000000000000 stop stop stop (node 0x14000000000000000000000000000 stop
    stop stop (node 0x1c000000000000000000000000000 stop stop stop (node
    0x8178178178178179aef762e79e79e79e79e79e79e79e stop stop (node
    0xc0bc0bc0bc0bc0bd8b42d41041041041041041041041 stop stop (node
    0x6db6db6db6db6db78924924924924924924924924924 (node 0xbaebaebaebaebaea4d14514514514514514514514514
    stop stop (leaf 0x5145145145145144476db6db6db6db6db6db6db6db6d) stop) stop (leaf
    0x7df7df7df7df7df642f4d34d34d34d34d34d34d34d34) stop) stop) stop))))) (node
    0x9e79e79e79e79e78bfffffffffffffffffffffffffff stop stop stop (node
    0xaebaebaebaebaebb10228a28a28a28a28a28a28a28a2 stop (node
    0x20020020020020030000000000000000000000000000 (leaf 0x28a28a28a28a28a30000000000000000000000000000)
    stop stop stop) stop stop)) stop) stop (node 0x820820820820821cedb6db6db6db6db6db6db6db6db stop nine24
    stop (node 0xc00c00c00c00c00d0000000000000000000000000000 stop stop (node
    0x16000000000000000000000000000 stop (node 0x100100100100110000000000000000000000000000 (node
    0xbc0bc0bc0bc0bc0a7b2e79e79e79e79e79e79e79e79e stop (node
    0x28a28a28a28a28a30000000000000000000000000000 stop stop (node
    0xbaebaebaebaebaea4d14514514514514514514514514 stop (node
    0xfbefbefbefbefbee04b5638e38e38e38e38e38e38e38 stop stop stop (leaf
    0xbc0bc0bc0bc0bc129c2341041041041041041041041)) stop (node
    0x79e79e79e79e79e60314514514514514514514514514 stop (leaf
    0xfbefbefbefbefbee04b5638e38e38e38e38e38e38e38) stop stop)) stop) stop stop) (node
    0x4104104104104117d14514514514514514514514514 (node 0xbaebaebaebaebaea4d14514514514514514514514514
    stop stop stop (leaf 0xb2cb2cb2cb2cb2ca0b006c71c71c71c71c71c71c71c7)) stop stop (node
    0xc30c30c30c30c316f534d34d34d34d34d34d34d34d3 stop (leaf 0x12000000000000000000000000000) stop stop))
    stop stop) stop stop) stop)) stop)

private def nine26 : Cut :=
  (node 0x24924924924924930000000000000000000000000000 (node 0x11000000000000000000000000000 stop (node
    0x41041041041041050000000000000000000000000000 nine17 stop (node 0x18000000000000000000000000000 stop
    nine23 stop nine25) stop) stop stop) stop stop stop)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem nine_valid : check 4 nine26 allSlots allSlots allSlots allSlots = true := by
  decide +kernel

private def five1 : Cut :=
  (node 0x41041041041041050000000000000000000000000000 stop (node
    0x820820820820821cedb6db6db6db6db6db6db6db6db stop stop (node
    0xdb6db6db6db6db6cd249249249249249249249249249 stop (node
    0x1041041041041040d73f119a69a69a69a69a69a69a69 stop stop (node
    0x18618618618618602ff638e38e38e38e38e38e38e38e stop stop (node
    0xbaebaebaebaebaea4d14514514514514514514514514 (node 0x1c71c71c71c71c703ecfc4669a69a69a69a69a69a69a
    stop stop (node 0x4104104104104117d14514514514514514514514514 stop stop (node
    0x8a28a28a28a28a299b6db6db6db6db6db6db6db6db6d stop (node
    0x14514514514514503249249249249249249249249249 stop stop (node
    0x12912912912912907fbfac71c71c71c71c71c71c71c7 (leaf 0xa44a44a44a44a44bbfbfac71c71c71c71c71c71c71c7)
    stop stop stop) stop) stop stop) stop) stop) stop (node 0xa28a28a28a28a28bd249249249249249249249249249
    stop stop (leaf 0xb2cb2cb2cb2cb2ca0b006c71c71c71c71c71c71c71c7) stop) stop) stop) stop) (node
    0xd34d34d34d34d34cfd14514514514514514514514514 stop stop (node
    0xd75d75d75d75d75c9514514514514514514514514514 (node 0x38e38e38e38e38e24a1f4d34d34d34d34d34d34d34d3
    stop stop (node 0xfbefbefbefbefbee04b5638e38e38e38e38e38e38e38 stop stop (node
    0x20820820820820834ce0dd75d75d75d75d75d75d75d7 stop (node
    0x8a28a28a28a28a299b6db6db6db6db6db6db6db6db6d stop stop (node
    0x8178178178178179aef762e79e79e79e79e79e79e79e (leaf 0x5e05e05e05e05e046ef762e79e79e79e79e79e79e79e)
    stop stop stop) stop) stop stop) stop) stop) stop (leaf
    0x5d75d75d75d75d743f31451451451451451451451451) stop) stop) stop) stop) (node
    0xdb6db6db6db6db6cd249249249249249249249249249 stop (node
    0xc30c30c30c30c30d64e4f70ac71c71c71c71c71c71c7 stop stop (node
    0x9249249249249248bfffffffffffffffffffffffffff stop (node
    0xbc0bc0bc0bc0bc0a7b2e79e79e79e79e79e79e79e79e (node 0x8178178178178179aef762e79e79e79e79e79e79e79e
    stop stop (node 0xc0bc0bc0bc0bc0bd8b42d41041041041041041041041 stop stop (node
    0x6186186186186187b3e9a69a69a69a69a69a69a69a69 (node 0x15b15b15b15b15b0189478cd51151151151151151151
    stop stop (leaf 0x14514514514514503249249249249249249249249249) stop) stop stop stop) stop) stop) stop
    (leaf 0x5e05e05e05e05e046ef762e79e79e79e79e79e79e79e) stop) (node
    0x5145145145145144476db6db6db6db6db6db6db6db6d stop stop (leaf
    0x1041041041041040d73f119a69a69a69a69a69a69a69) stop) stop) stop) (node
    0x9a69a69a69a69a6827cc514514514514514514514514 stop stop (node
    0xbaebaebaebaebaea4d14514514514514514514514514 (node 0x1041041041041040d73f119a69a69a69a69a69a69a69
    stop (leaf 0x4104104104104117d14514514514514514514514514) stop stop) stop stop stop) stop) stop) stop)

private def five2 : Cut :=
  (node 0xb6db6db6db6db6da3249249249249249249249249249 stop (node
    0xd75d75d75d75d75c9514514514514514514514514514 stop stop (node
    0xfbefbefbefbefbee04b5638e38e38e38e38e38e38e38 stop stop (node
    0xf7df7df7df7df7de89a3fd638e38e38e38e38e38e38e stop stop (node
    0x757757757757757619a73e097e97e97e97e97e97e97e stop stop (node
    0x4104104104104117d14514514514514514514514514 stop stop (node
    0xd34d34d34d34d34cfd14514514514514514514514514 stop stop (node
    0x4cd4cd4cd4cd4cd50000000000000000000000000000 (node 0xba8ba8ba8ba8ba8adc377b3a18618618618618618618
    stop stop (node 0x8948948948948949de80a69a69a69a69a69a69a69a69 stop (leaf
    0xb62b62b62b62b62ad0c2d41041041041041041041041) stop stop) stop) stop stop stop) stop) stop) stop)
    stop) stop) stop) (node 0x8a28a28a28a28a299b6db6db6db6db6db6db6db6db6d stop stop (node
    0xdb6db6db6db6db6cd249249249249249249249249249 stop stop (node
    0x34d34d34d34d34d25249249249249249249249249249 stop stop (node
    0xb2cb2cb2cb2cb2ca0b006c71c71c71c71c71c71c71c7 stop (node
    0x757757757757757619a73e097e97e97e97e97e97e97e stop stop (node
    0x5e05e05e05e05e1c6a5b9e79e79e79e79e79e79e79e stop stop (node
    0xd5dd5dd5dd5dd5dcbe20a75af720197e97e97e97e97e stop stop (node
    0xdf7df7df7df7df7cf0bfac71c71c71c71c71c71c71c7 stop stop (node
    0x4cd4cd4cd4cd4cd50000000000000000000000000000 (node 0xda4da4da4da4da4cc8ba32bdc8065fa5fa5fa5fa5fa5
    stop stop (leaf 0x88a88a88a88a88a9becd84abefbefbefbefbefbefbef) stop) stop stop stop) stop) stop)
    stop) stop) (node 0xdaddaddaddaddadcd97ed41041041041041041041041 stop stop (node
    0x7df7df7df7df7df642f4d34d34d34d34d34d34d34d34 stop (node
    0xf02f02f02f02f02e442cd41041041041041041041041 stop stop (node
    0x4cd4cd4cd4cd4cd50000000000000000000000000000 (node 0xd2fd2fd2fd2fd2fc2c63fd638e38e38e38e38e38e38e
    stop (node 0x8178178178178179aef762e79e79e79e79e79e79e79e stop stop (node
    0xbbabbabbabbabbaa4522b8cd51151151151151151151 stop stop (leaf
    0x51151151151151149679148655f7df7df7df7df7df7d) stop) stop) (leaf
    0xf4bf4bf4bf4bf4be3930d91befbefbefbefbefbefbef) stop) stop stop stop) stop) stop stop) stop) stop)
    stop) stop) stop) stop)

private def five3 : Cut :=
  (node 0x6db6db6db6db6db78924924924924924924924924924 five2 stop (node
    0x25225225225225230000000000000000000000000000 (node 0xaebaebaebaebaebb10228a28a28a28a28a28a28a28a2
    stop stop (node 0xb2cb2cb2cb2cb2ca0b006c71c71c71c71c71c71c71c7 stop (node
    0xebaebaebaebaebaf698a28a28a28a28a28a28a28a28a stop stop (node
    0x66a66a66a66a66a740eb923041041041041041041041 stop stop (node
    0xaeeaeeaeeaeeaeebb50632bdc8065fa5fa5fa5fa5fa5 stop stop (node
    0xbbabbabbabbabbaa4522b8cd51151151151151151151 stop stop (node
    0x6ed6ed6ed6ed6ed7bd778c1041041041041041041041 stop stop (node
    0x14514514514514503249249249249249249249249249 stop (leaf
    0x4104104104104117d14514514514514514514514514) stop stop) stop) stop) stop) stop) stop) (node
    0xebaebaebaebaebaf698a28a28a28a28a28a28a28a28a stop (node
    0xc30c30c30c30c316f534d34d34d34d34d34d34d34d3 stop stop (node
    0xbaebaebaebaebaea4d14514514514514514514514514 stop stop (node
    0x1041041041041040d73f119a69a69a69a69a69a69a69 stop (leaf
    0xefbefbefbefbefbfffe54d34d34d34d34d34d34d34d3) stop stop) stop) stop) (node
    0x1041041041041040d73f119a69a69a69a69a69a69a69 stop (node
    0x14514514514514503249249249249249249249249249 stop stop (leaf
    0x66a66a66a66a66a740eb923041041041041041041041) stop) stop stop) stop) stop) stop) stop (node
    0x5b15b15b15b15b147105041041041041041041041041 stop stop (node
    0x28a28a28a28a28a30000000000000000000000000000 stop stop (node
    0xdf7df7df7df7df7cf0bfac71c71c71c71c71c71c71c7 stop (leaf
    0xd75d75d75d75d75c9514514514514514514514514514) stop stop) stop) stop) stop) stop)

private def five4 : Cut :=
  (node 0x4104104104104117d14514514514514514514514514 stop (node
    0xb6db6db6db6db6da3249249249249249249249249249 stop stop (node
    0xb2cb2cb2cb2cb2ca0b006c71c71c71c71c71c71c71c7 stop stop (node
    0x5dd5dd5dd5dd5dd4a7e3e8f20197e97e97e97e97e97e (node 0xaebaebaebaebaebb10228a28a28a28a28a28a28a28a2
    stop stop (node 0xea2ea2ea2ea2ea2f763ba20eb76b76b76b76b76b76b7 stop stop (leaf
    0x14514514514514503249249249249249249249249249) stop) stop) stop (node
    0xd5dd5dd5dd5dd5dcbe20a75af720197e97e97e97e97e stop stop (node
    0xd2fd2fd2fd2fd2fc2c63fd638e38e38e38e38e38e38e stop (node
    0xfbefbefbefbefbee04b5638e38e38e38e38e38e38e38 stop stop (node
    0x6ed6ed6ed6ed6ed7bd778c1041041041041041041041 (leaf 0x88a88a88a88a88a9becd84abefbefbefbefbefbefbef)
    stop stop stop) stop) (leaf 0xf7df7df7df7df7de89a3fd638e38e38e38e38e38e38e) stop) stop) stop) stop)
    stop) (node 0x5e05e05e05e05e1c6a5b9e79e79e79e79e79e79e79e stop stop (node
    0x8a28a28a28a28a299b6db6db6db6db6db6db6db6db6d (node 0xab0ab0ab0ab0ab1feab6dc3daddaddaddaddaddadda
    stop stop (node 0xaebaebaebaebaebb10228a28a28a28a28a28a28a28a2 stop (node
    0x14514514514514503249249249249249249249249249 stop stop (node
    0x1041041041041040d73f119a69a69a69a69a69a69a69 stop stop (leaf
    0x12912912912912907fbfac71c71c71c71c71c71c71c7) stop) stop) (node
    0xebaebaebaebaebaf698a28a28a28a28a28a28a28a28a stop (leaf
    0x1041041041041040d73f119a69a69a69a69a69a69a69) stop stop) stop) stop) stop (leaf
    0x8e38e38e38e38e39ad534d34d34d34d34d34d34d34d3) stop) stop) stop)

private def five5 : Cut :=
  (node 0xfbefbefbefbefbee04b5638e38e38e38e38e38e38e38 stop (node
    0x7817817817817816c6a5b9e79e79e79e79e79e79e79e stop stop (node
    0x4104104104104117d14514514514514514514514514 (node 0x4d34d34d34d34d350000000000000000000000000000
    stop (node 0x48948948948948950000000000000000000000000000 stop stop (node
    0x20820820820820834ce0dd75d75d75d75d75d75d75d7 stop stop (leaf
    0x38e38e38e38e38e24a1f4d34d34d34d34d34d34d34d3) stop) stop) (node
    0x2f02f02f02f02f038b42d41041041041041041041041 stop stop (node
    0x5335335335335334689478cd51151151151151151151 stop stop (node
    0x6db6db6db6db6db78924924924924924924924924924 stop (leaf
    0xdb6db6db6db6db6cd249249249249249249249249249) stop stop) stop) stop) stop) stop (node
    0xc30c30c30c30c316f534d34d34d34d34d34d34d34d3 stop stop (node
    0xbc0bc0bc0bc0bc0a7b2e79e79e79e79e79e79e79e79e stop stop (node
    0x8a28a28a28a28a299b6db6db6db6db6db6db6db6db6d (leaf 0xac2ac2ac2ac2ac2b27a2171ddaddaddaddaddaddadda)
    stop stop stop) stop) stop) stop) stop) (node 0xf3cf3cf3cf3cf3cecedb6db6db6db6db6db6db6db6db stop stop
    (node 0xdb6db6db6db6db6cd249249249249249249249249249 (node
    0xa28a28a28a28a28bd249249249249249249249249249 stop stop (node
    0xba8ba8ba8ba8ba8adc377b3a18618618618618618618 stop stop (node
    0x6ed6ed6ed6ed6ed7bd778c1041041041041041041041 stop (node
    0xbaebaebaebaebaea4d14514514514514514514514514 stop (leaf
    0x15b15b15b15b15b0189478cd51151151151151151151) stop stop) stop stop) stop) stop) stop (node
    0xd75d75d75d75d75c9514514514514514514514514514 stop (node
    0x30c30c30c30c30c2d1baebaebaebaebaebaebaebaeba stop (node
    0x77577577577577569a6aa75af720197e97e97e97e97e stop stop (node
    0x5d45d45d45d45d447008c01847c0bc0bc0bc0bc0bc0b (node 0x28a28a28a28a28a30000000000000000000000000000
    stop stop (leaf 0x20820820820820834ce0dd75d75d75d75d75d75d75d7) stop) stop stop stop) stop) (node
    0x5d75d75d75d75d743f31451451451451451451451451 stop (node
    0xd34d34d34d34d34cfd14514514514514514514514514 stop stop (node
    0x20820820820820834ce0dd75d75d75d75d75d75d75d7 (node 0x8a28a28a28a28a299b6db6db6db6db6db6db6db6db6d
    stop stop (node 0x8178178178178179aef762e79e79e79e79e79e79e79e stop (leaf
    0x5e05e05e05e05e046ef762e79e79e79e79e79e79e79e) stop stop) stop) stop stop stop) stop) (node
    0xdaddaddaddaddadcd97ed41041041041041041041041 (leaf 0xefbefbefbefbefbfffe54d34d34d34d34d34d34d34d3)
    stop stop stop) stop) stop) stop stop) stop) stop) stop)

private def five6 : Cut :=
  (node 0xf7df7df7df7df7de89a3fd638e38e38e38e38e38e38e stop (node
    0xbc0bc0bc0bc0bc0a7b2e79e79e79e79e79e79e79e79e (node 0x28a28a28a28a28a30000000000000000000000000000
    stop stop (leaf 0xd75d75d75d75d75c9514514514514514514514514514) stop) stop (node
    0x4104104104104117d14514514514514514514514514 stop stop (node
    0xb6db6db6db6db6da3249249249249249249249249249 stop (node
    0x44544544544544550000000000000000000000000000 (node 0x4cd4cd4cd4cd4cd50000000000000000000000000000
    (node 0xf4bf4bf4bf4bf4be3930d91befbefbefbefbefbefbef stop stop (node
    0xba8ba8ba8ba8ba8adc377b3a18618618618618618618 stop stop (node
    0xda4da4da4da4da4cc8ba32bdc8065fa5fa5fa5fa5fa5 (leaf 0x6db6db6db6db6db78924924924924924924924924924)
    stop stop stop) stop) stop) stop stop stop) stop stop stop) stop stop) stop) stop) (node
    0x6db6db6db6db6db78924924924924924924924924924 (node 0x8178178178178179aef762e79e79e79e79e79e79e79e
    stop stop (node 0xbb5bb5bb5bb5bb5ab713b9e79e79e79e79e79e79e79e stop stop (node
    0xd4cd4cd4cd4cd4cc8e9e79e79e79e79e79e79e79e79e stop stop (node
    0xba8ba8ba8ba8ba8adc377b3a18618618618618618618 (node 0x4cd4cd4cd4cd4cd50000000000000000000000000000
    stop stop (node 0x4104104104104117d14514514514514514514514514 stop (leaf
    0x8a28a28a28a28a299b6db6db6db6db6db6db6db6db6d) stop stop) stop) (node
    0x51151151151151149679148655f7df7df7df7df7df7d stop stop (leaf
    0x561561561561561432e1f62cde05e05e05e05e05e05e) stop) stop stop) stop) stop) stop) stop (node
    0x18618618618618602ff638e38e38e38e38e38e38e38e stop stop (node
    0x1781781781781780d69e79e79e79e79e79e79e79e79e stop (node
    0xb5bb5bb5bb5bb5ba106cd41041041041041041041041 (leaf 0x28a28a28a28a28a30000000000000000000000000000)
    stop stop stop) stop stop) stop) stop) stop)

private def five7 : Cut :=
  (node 0xb2cb2cb2cb2cb2ca0b006c71c71c71c71c71c71c71c7 stop (node
    0x7df7df7df7df7df642f4d34d34d34d34d34d34d34d34 stop stop (node
    0x79e79e79e79e79e60314514514514514514514514514 stop stop (node
    0xb6db6db6db6db6da3249249249249249249249249249 stop (node
    0xc30c30c30c30c316f534d34d34d34d34d34d34d34d3 stop stop (node
    0x44544544544544550000000000000000000000000000 (node 0x4cd4cd4cd4cd4cd50000000000000000000000000000
    (node 0x75175175175175167b0099423e05e05e05e05e05e05e stop stop (node
    0x820820820820821cedb6db6db6db6db6db6db6db6db stop (node
    0xd26d26d26d26d26cef4f10daf720197e97e97e97e97e (leaf 0x1041041041041040d73f119a69a69a69a69a69a69a69)
    stop stop stop) stop stop) stop) stop stop stop) stop stop stop) stop) (node
    0xfbefbefbefbefbee04b5638e38e38e38e38e38e38e38 stop stop (node
    0x44544544544544550000000000000000000000000000 (node 0x4cd4cd4cd4cd4cd50000000000000000000000000000
    (node 0xab0ab0ab0ab0ab1feab6dc3daddaddaddaddaddadda stop (node
    0x4104104104104117d14514514514514514514514514 stop (node 0x5e05e05e05e05e1c6a5b9e79e79e79e79e79e79e79e
    stop stop (leaf 0xfd2fd2fd2fd2fd2e369e79e79e79e79e79e79e79e79e) stop) (node
    0xba8ba8ba8ba8ba8adc377b3a18618618618618618618 stop (node
    0x5d75d75d75d75d743f31451451451451451451451451 (leaf 0x1c71c71c71c71c703ecfc4669a69a69a69a69a69a69a)
    stop stop stop) stop stop) stop) stop stop) stop stop stop) stop stop stop) stop) stop) stop) stop)
    (node 0xc30c30c30c30c316f534d34d34d34d34d34d34d34d3 stop (node
    0xd5dd5dd5dd5dd5dcbe20a75af720197e97e97e97e97e (node 0x75175175175175167b0099423e05e05e05e05e05e05e
    stop stop (node 0x4104104104104117d14514514514514514514514514 stop (node
    0xefbefbefbefbefbfffe54d34d34d34d34d34d34d34d3 stop stop (leaf
    0x14514514514514503249249249249249249249249249) stop) (node
    0x76b76b76b76b76b6fd9c341041041041041041041041 stop stop (leaf
    0x15b15b15b15b15b0189478cd51151151151151151151) stop) stop) stop) stop (node
    0x4104104104104117d14514514514514514514514514 stop (node
    0xbefbefbefbefbefa7263fd638e38e38e38e38e38e38e stop stop (leaf
    0x5e05e05e05e05e1c6a5b9e79e79e79e79e79e79e79e) stop) (node
    0x71c71c71c71c71c60e334d34d34d34d34d34d34d34d3 stop (node
    0x7df7df7df7df7df642f4d34d34d34d34d34d34d34d34 stop stop (node
    0xb6db6db6db6db6da3249249249249249249249249249 stop (node
    0x30c30c30c30c30c2d1baebaebaebaebaebaebaebaeba (leaf 0x6db6db6db6db6db78924924924924924924924924924)
    stop stop stop) stop stop) stop) stop stop) stop) stop) (node
    0xbaebaebaebaebaea4d14514514514514514514514514 stop stop (node
    0xb6db6db6db6db6da3249249249249249249249249249 stop (node
    0x6db6db6db6db6db78924924924924924924924924924 (node 0xdd5dd5dd5dd5dd5c4bbaa75af720197e97e97e97e97e
    stop (node 0xdaddaddaddaddadcd97ed41041041041041041041041 stop stop (leaf
    0xdf7df7df7df7df7cf0bfac71c71c71c71c71c71c71c7) stop) stop stop) stop stop stop) stop stop) stop)
    stop) stop)

private def five8 : Cut :=
  (node 0xf02f02f02f02f02e442cd41041041041041041041041 stop (node
    0xfbefbefbefbefbee04b5638e38e38e38e38e38e38e38 stop (node
    0x820820820820821cedb6db6db6db6db6db6db6db6db stop (node
    0xf3cf3cf3cf3cf3cecedb6db6db6db6db6db6db6db6db stop stop (node
    0xf7df7df7df7df7de89a3fd638e38e38e38e38e38e38e stop stop (node
    0x7817817817817816c6a5b9e79e79e79e79e79e79e79e stop stop (node
    0xb6db6db6db6db6da3249249249249249249249249249 (node 0x45145145145145150000000000000000000000000000
    stop stop (leaf 0x1041041041041040d73f119a69a69a69a69a69a69a69) stop) stop (leaf
    0x4104104104104117d14514514514514514514514514) stop) stop) stop) stop) (node
    0xc30c30c30c30c316f534d34d34d34d34d34d34d34d3 (node 0x28a28a28a28a28a30000000000000000000000000000
    stop stop (node 0x1781781781781780d69e79e79e79e79e79e79e79e79e stop stop (leaf
    0x38e38e38e38e38e24a1f4d34d34d34d34d34d34d34d3) stop) stop) stop (node
    0x4104104104104117d14514514514514514514514514 stop stop (node
    0x79e79e79e79e79e60314514514514514514514514514 stop stop (node
    0x76b76b76b76b76b6fd9c341041041041041041041041 (node 0x2a22a22a22a22a232acd84abefbefbefbefbefbefbef
    stop stop (leaf 0x2ac2ac2ac2ac2ac34a5d03e05e05e05e05e05e05e05e) stop) stop (node
    0x1781781781781780d69e79e79e79e79e79e79e79e79e (leaf 0x5d45d45d45d45d447008c01847c0bc0bc0bc0bc0bc0b)
    stop stop stop) stop) stop) stop) stop) stop) five6 stop) (node
    0x45145145145145150000000000000000000000000000 five7 stop (node
    0x25225225225225230000000000000000000000000000 stop stop (node
    0xd75d75d75d75d75c9514514514514514514514514514 stop (node
    0xf7df7df7df7df7de89a3fd638e38e38e38e38e38e38e stop (node
    0xdd5dd5dd5dd5dd5c4bbaa75af720197e97e97e97e97e stop stop (leaf
    0x20820820820820834ce0dd75d75d75d75d75d75d75d7) stop) stop stop) stop stop) stop) stop) stop)

private def five9 : Cut :=
  (node 0x2f02f02f02f02f038b42d41041041041041041041041 stop (node
    0x8178178178178179aef762e79e79e79e79e79e79e79e stop (node
    0xefbefbefbefbefbfffe54d34d34d34d34d34d34d34d3 stop stop (node
    0xb6db6db6db6db6da3249249249249249249249249249 (node 0xbaebaebaebaebaea4d14514514514514514514514514
    stop stop (leaf 0x28a28a28a28a28a30000000000000000000000000000) stop) stop (node
    0x8a28a28a28a28a299b6db6db6db6db6db6db6db6db6d (leaf 0x7df7df7df7df7df642f4d34d34d34d34d34d34d34d34)
    stop stop stop) stop) stop) (node 0xc0bc0bc0bc0bc0bd8b42d41041041041041041041041 stop (node
    0xefbefbefbefbefbfffe54d34d34d34d34d34d34d34d3 stop stop (node
    0x5e05e05e05e05e046ef762e79e79e79e79e79e79e79e stop stop (node
    0xdb6db6db6db6db6cd249249249249249249249249249 (node 0xb6db6db6db6db6da3249249249249249249249249249
    stop stop (leaf 0x14514514514514503249249249249249249249249249) stop) stop (leaf
    0xbaebaebaebaebaea4d14514514514514514514514514) stop) stop) stop) (node
    0x6186186186186187b3e9a69a69a69a69a69a69a69a69 (node 0x5e05e05e05e05e1c6a5b9e79e79e79e79e79e79e79e
    stop (node 0xbaebaebaebaebaea4d14514514514514514514514514 stop stop (leaf
    0xdb6db6db6db6db6cd249249249249249249249249249) stop) (node
    0x5d75d75d75d75d743f31451451451451451451451451 stop (leaf
    0xc71c71c71c71c71d461f4d34d34d34d34d34d34d34d3) stop stop) stop) (node
    0xcf3cf3cf3cf3cf3d4ce0dd75d75d75d75d75d75d75d7 stop stop (leaf
    0x1781781781781780d69e79e79e79e79e79e79e79e79e) stop) stop stop) stop) stop) (node
    0xbefbefbefbefbefa7263fd638e38e38e38e38e38e38e stop (node
    0x5e05e05e05e05e046ef762e79e79e79e79e79e79e79e stop (node
    0xc0bc0bc0bc0bc0bd8b42d41041041041041041041041 stop stop (node
    0xb6db6db6db6db6da3249249249249249249249249249 (node 0xbaebaebaebaebaea4d14514514514514514514514514
    stop stop (leaf 0x28a28a28a28a28a30000000000000000000000000000) stop) stop (node
    0xd75d75d75d75d75c9514514514514514514514514514 stop stop (node
    0x9a69a69a69a69a6827cc514514514514514514514514 (leaf 0x3cf3cf3cf3cf3cf24280a69a69a69a69a69a69a69a69)
    stop stop stop) stop) stop) stop) (node 0x6186186186186187b3e9a69a69a69a69a69a69a69a69 (node
    0x7817817817817816c6a5b9e79e79e79e79e79e79e79e stop (node
    0xbaebaebaebaebaea4d14514514514514514514514514 stop stop (leaf
    0xdb6db6db6db6db6cd249249249249249249249249249) stop) (node
    0xc71c71c71c71c71d461f4d34d34d34d34d34d34d34d3 stop (leaf
    0x6db6db6db6db6db78924924924924924924924924924) stop stop) stop) (node
    0xcf3cf3cf3cf3cf3d4ce0dd75d75d75d75d75d75d75d7 stop stop (node
    0xf7df7df7df7df7de89a3fd638e38e38e38e38e38e38e stop (leaf
    0xe05e05e05e05e05f569e79e79e79e79e79e79e79e79e) stop stop) stop) stop stop) stop) (leaf
    0xefbefbefbefbefbfffe54d34d34d34d34d34d34d34d3) stop) stop)

private def five10 : Cut :=
  (node 0x8178178178178179aef762e79e79e79e79e79e79e79e stop (node
    0xb62b62b62b62b62ad0c2d41041041041041041041041 (node 0x3cf3cf3cf3cf3cf24280a69a69a69a69a69a69a69a69
    stop (node 0x6db6db6db6db6db78924924924924924924924924924 stop stop (node
    0x7df7df7df7df7df642f4d34d34d34d34d34d34d34d34 stop (leaf
    0xbc0bc0bc0bc0bc0a7b2e79e79e79e79e79e79e79e79e) stop stop) stop) (node
    0xbc0bc0bc0bc0bc0a7b2e79e79e79e79e79e79e79e79e stop (node
    0x5d75d75d75d75d743f31451451451451451451451451 stop (node
    0xbaebaebaebaebaea4d14514514514514514514514514 (leaf 0xd75d75d75d75d75c9514514514514514514514514514)
    stop stop stop) (node 0xfbefbefbefbefbee04b5638e38e38e38e38e38e38e38 (leaf
    0x14514514514514503249249249249249249249249249) stop stop stop) stop) stop stop) stop) stop (node
    0x8e38e38e38e38e39ad534d34d34d34d34d34d34d34d3 stop (node
    0xd75d75d75d75d75c9514514514514514514514514514 stop stop (node
    0x30c30c30c30c30c2d1baebaebaebaebaebaebaebaeba (leaf 0x3cf3cf3cf3cf3cf24280a69a69a69a69a69a69a69a69)
    stop stop stop) stop) (node 0xc71c71c71c71c71d461f4d34d34d34d34d34d34d34d3 (node
    0x5d75d75d75d75d743f31451451451451451451451451 stop (leaf
    0x5e05e05e05e05e046ef762e79e79e79e79e79e79e79e) stop stop) stop stop stop) stop) stop) (node
    0x6186186186186187b3e9a69a69a69a69a69a69a69a69 (node 0x6db6db6db6db6db78924924924924924924924924924
    stop stop (node 0x4104104104104117d14514514514514514514514514 stop (leaf
    0x79e79e79e79e79e60314514514514514514514514514) stop stop) stop) stop stop stop) stop)

private def five11 : Cut :=
  (node 0x2f02f02f02f02f038b42d41041041041041041041041 stop (node
    0xdf7df7df7df7df7cf0bfac71c71c71c71c71c71c71c7 stop (node
    0x8178178178178179aef762e79e79e79e79e79e79e79e stop stop (node
    0xd75d75d75d75d75c9514514514514514514514514514 (node 0xfbefbefbefbefbee04b5638e38e38e38e38e38e38e38
    stop stop (leaf 0xbaebaebaebaebaea4d14514514514514514514514514) stop) stop (leaf
    0x9659659659659658f90d638e38e38e38e38e38e38e38) stop) stop) (node
    0x5b15b15b15b15b147105041041041041041041041041 (node 0x20820820820820834ce0dd75d75d75d75d75d75d75d7
    stop (node 0xdd5dd5dd5dd5dd5c4bbaa75af720197e97e97e97e97e stop stop (node
    0xd5dd5dd5dd5dd5dcbe20a75af720197e97e97e97e97e stop stop (node
    0xb6db6db6db6db6da3249249249249249249249249249 stop (node
    0x6db6db6db6db6db78924924924924924924924924924 (leaf 0x912912912912912891014d34d34d34d34d34d34d34d3)
    stop stop stop) stop stop) stop) stop) stop stop) stop (node
    0xfbefbefbefbefbee04b5638e38e38e38e38e38e38e38 stop (node
    0xd6ed6ed6ed6ed6ec7713b9e79e79e79e79e79e79e79e (leaf 0xbb5bb5bb5bb5bb5ab713b9e79e79e79e79e79e79e79e)
    stop stop stop) stop stop) stop) stop) (node 0xdf7df7df7df7df7cf0bfac71c71c71c71c71c71c71c7 stop
    five10 (node 0x20820820820820834ce0dd75d75d75d75d75d75d75d7 (node
    0x6db6db6db6db6db78924924924924924924924924924 stop stop (node
    0xbaebaebaebaebaea4d14514514514514514514514514 stop (node
    0x7e97e97e97e97e968f2fcc8655f7df7df7df7df7df7d (leaf 0xa5fa5fa5fa5fa5fb372fcc8655f7df7df7df7df7df7d)
    stop stop stop) stop stop) stop) (leaf 0x6186186186186187b3e9a69a69a69a69a69a69a69a69) stop stop)
    stop) stop)

private def five12 : Cut :=
  (node 0x41041041041041050000000000000000000000000000 (node
    0x75d75d75d75d75d6a7cc514514514514514514514514 stop (node
    0x820820820820821cedb6db6db6db6db6db6db6db6db stop five3 (node
    0xf02f02f02f02f02e442cd41041041041041041041041 stop (node
    0xc30c30c30c30c316f534d34d34d34d34d34d34d34d3 (node 0x45145145145145150000000000000000000000000000
    stop (node 0x28a28a28a28a28a30000000000000000000000000000 stop stop (node
    0x1781781781781780d69e79e79e79e79e79e79e79e79e stop stop (leaf
    0x38e38e38e38e38e24a1f4d34d34d34d34d34d34d34d3) stop) stop) (node
    0x4d34d34d34d34d350000000000000000000000000000 stop stop (node
    0x48948948948948950000000000000000000000000000 stop stop (node
    0xdf7df7df7df7df7cf0bfac71c71c71c71c71c71c71c7 stop (node
    0xebaebaebaebaebaf698a28a28a28a28a28a28a28a28a stop stop (leaf
    0x20820820820820834ce0dd75d75d75d75d75d75d75d7) stop) stop stop) stop) stop) stop) stop five4 stop)
    five5 stop) stop) five8 stop) (node 0x9e79e79e79e79e78bfffffffffffffffffffffffffff stop stop (node
    0xaebaebaebaebaebb10228a28a28a28a28a28a28a28a2 stop stop (node
    0xbefbefbefbefbefa7263fd638e38e38e38e38e38e38e stop stop (node
    0xbaebaebaebaebaea4d14514514514514514514514514 (node 0x14514514514514503249249249249249249249249249
    stop stop (leaf 0x20820820820820834ce0dd75d75d75d75d75d75d75d7) stop) stop (node
    0x1041041041041040d73f119a69a69a69a69a69a69a69 (node 0x28a28a28a28a28a30000000000000000000000000000
    stop stop (leaf 0x4104104104104117d14514514514514514514514514) stop) stop stop stop) stop) stop) stop)
    stop) (node 0xaebaebaebaebaebb10228a28a28a28a28a28a28a28a2 stop five9 (node
    0xbefbefbefbefbefa7263fd638e38e38e38e38e38e38e stop five11 (node
    0x2f02f02f02f02f038b42d41041041041041041041041 stop (node
    0x1781781781781780d69e79e79e79e79e79e79e79e79e (node 0x5fa5fa5fa5fa5fa482a5b9e79e79e79e79e79e79e79e
    stop stop (leaf 0x28a28a28a28a28a30000000000000000000000000000) stop) stop stop stop) stop stop) stop)
    stop) stop)

private def five13 : Cut :=
  (node 0x24924924924924930000000000000000000000000000 (node
    0xfffffffffffffffe7fffffffffffffffffffffffffff (node 0x49249249249249250000000000000000000000000000
    stop five1 stop stop) five12 stop stop) stop stop stop)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem five_valid : check 2 five13 allSlots allSlots allSlots (2^2160) = true := by
  decide +kernel

/-! ### Consequences for arbitrary finite lists of clues -/

private theorem small {α : Type} (a : α) (C : List α) (h : C.length ≤ 3) :
    ∃ i j k, ∀ x ∈ C, x = i ∨ x = j ∨ x = k := by
  match C with
  | [] => exact ⟨a,a,a,by simp⟩
  | [p] => exact ⟨p,a,a,by simp⟩
  | [p,q] => exact ⟨p,q,a,by simp⟩
  | [p,q,r] => exact ⟨p,q,r,by simp⟩
  | _::_::_::_::_ => simp at h

private theorem escape_four (i j k l : Nat × Int) :
    Escapes 4 (code i) (code j) (code k) (code l) :=
  sound _ nine_valid _ _ _ _ (coded i) (coded j) (coded k) (coded l)

set_option exponentiation.threshold 2200 in
private theorem escape_three (i j k : Nat × Int) :
    Escapes 2 (code i) (code j) (code k) 2160 :=
  sound _ five_valid _ _ _ _ (coded i) (coded j) (coded k) (by rw [Nat.testBit_two_pow]; decide)

/-- Even among arbitrarily many later readings, four readings strictly before
tick 15 are necessary to pin the five initial positions from −2 to 2. -/
theorem early_four {C : List (Nat × Int)} (h : PinsRow C 2) :
    4 ≤ (C.filter (fun c => c.1 < 15)).length := by
  apply Classical.byContradiction
  intro hsmall
  obtain ⟨i,j,k,sub⟩ := small (0,0) (C.filter (fun c => c.1 < 15)) (by omega)
  obtain ⟨z,hz,hd,a,b,c,d⟩ := escape_three i j k
  apply changes_spec (by decide : 2 ≤ 4) hd
  apply h
  intro u hu
  apply match_of_miss hz
  by_cases H : u.1 < 15
  · rcases sub u (List.mem_filter.mpr ⟨hu,decide_eq_true H⟩) with rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
  · simpa [code, H] using d

/-- Four readings, anywhere and at any dates, do not suffice for radius four. -/
theorem row_four_lower {C : List (Nat × Int)} (h : PinsRow C 4) : 5 ≤ C.length := by
  apply Classical.byContradiction
  intro hsmall
  let D := C.drop 1
  let l := C.headD (0,0)
  obtain ⟨i,j,k,sub⟩ := small (0,0) D (by simp [D]; omega)
  obtain ⟨z,hz,hd,a,b,c,d⟩ := escape_four i j k l
  apply changes_spec (by decide : 4 ≤ 4) hd
  apply h
  intro u hu
  apply match_of_miss hz
  have e : u = l ∨ u ∈ D := by
    cases C <;> simp_all [D, l]
  rcases e with rfl|hu'
  · exact d
  rcases sub u hu' with rfl|rfl|rfl
  · exact a
  · exact b
  · exact c

/-- All positive-depth cones require at least four readings before tick 15. -/
theorem cone_early {C : List (Nat × Int)} {n : Nat} (hn : 1 ≤ n) (h : PinsCone C n) :
    4 ≤ (C.filter (fun c => c.1 < 15)).length := by
  apply early_four
  intro x hx p lo hi
  exact pinsCone_iff.mp h x hx p (by omega) (by omega)

/-- Every cone through depth at least two requires at least five readings. -/
theorem cone_lower {C : List (Nat × Int)} {n : Nat} (hn : 2 ≤ n) (h : PinsCone C n) :
    5 ≤ C.length := by
  apply row_four_lower
  intro x hx p lo hi
  exact pinsCone_iff.mp h x hx p (by omega) (by omega)

/-! ### Sharpness at depths one and two -/

private def third (a b c d e f g : Bool) : Bool :=
  rule (rule (rule a b c) (rule b c d) (rule c d e))
    (rule (rule b c d) (rule c d e) (rule d e f))
    (rule (rule c d e) (rule d e f) (rule e f g))

private theorem five_bits : ∀ a b c d e : Bool,
    a = false → b = false → rule a b c = true → rule c d e = true →
    a = false ∧ b = false ∧ c = true ∧ d = false ∧ e = false := by decide +kernel

private theorem nine_bits : ∀ a b c d e f g h i : Bool,
    a = false → rule a b c = false → rule e f g = true →
    third a b c d e f g = false → third c d e f g h i = true →
    a = false ∧ b = false ∧ c = false ∧ d = false ∧ e = true ∧
    f = false ∧ g = false ∧ h = false ∧ i = false := by
  intro a b c d e f g h i ha hb
  subst a
  obtain ⟨rfl,rfl⟩ := right_zero hb
  revert d e f g h i
  decide +kernel

/-- Four clues inside the first triangle suffice. -/
theorem first_upper : PinsCone [(0,-2), (0,-1), (1,-1), (1,1)] 1 := by
  apply pinsCone_iff.mpr
  intro x H p lo hi
  obtain ⟨a,b,c,d,e⟩ := five_bits (x (-2)) (x (-1)) (x 0) (x 1) (x 2)
    (H (0,-2) (by simp)) (H (0,-1) (by simp)) (H (1,-1) (by simp)) (H (1,1) (by simp))
  have : p = -2 ∨ p = -1 ∨ p = 0 ∨ p = 1 ∨ p = 2 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> assumption

/-- Five clues inside the second triangle suffice. -/
theorem second_upper : PinsCone [(0,-4), (1,-3), (1,1), (3,-1), (3,1)] 2 := by
  apply pinsCone_iff.mpr
  intro x H p lo hi
  obtain ⟨a,b,c,d,e,f,g,h,i⟩ := nine_bits (x (-4)) (x (-3)) (x (-2)) (x (-1)) (x 0)
    (x 1) (x 2) (x 3) (x 4) (H (0,-4) (by simp)) (H (1,-3) (by simp))
    (H (1,1) (by simp)) (H (3,-1) (by simp)) (H (3,1) (by simp))
  have : p = -4 ∨ p = -3 ∨ p = -2 ∨ p = -1 ∨ p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

end Rule30ClueBounds
end Ruliology.CellularAutomata
