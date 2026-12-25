module

public import Ruliology.CellularAutomata.Rule30ApexModels

@[expose] public section

/-!
# Apex obstructions, eastern-derivative rank cap, and clearing non-monotonicity

Results extending `Rule30ApexModels` on finite-row light-cone apex computation and eastern
sensitivity `InG0`:

1. Exact bijection of `InG0`: every row `w` of length `2 * n` satisfying `InG0 w` is uniquely
   determined by its even-indexed bits via `Rule30ApexModels.makeG0` (`makeG0_unique`,
   `makeG0_iff_inG0`), so exactly `2 ^ n` rows of length `2 * n` satisfy `InG0`
   (`inG0_count_eq_pow`). This is the finite-list analogue of
   `Rule30ApexTransducer.g0_solution_unique`.
2. Universal eastern-derivative rank cap: for every `r : Nat`, the map `(L, S) ↦ delta (L ++ S)`
   over prefixes `L` of length `2 * r` and even-length suffixes `S` factors over `F2` through
   dimension `(4 ^ r + 2) / 3` (`delta_f2_factor_cut_even`), bounding every eastern-derivative
   triangular family at cut `2 * r` by `(4 ^ r + 2) / 3` (`delta_triangular_rank_cap`,
   `cut_even_f2_rank_cap`). The bound is tight at `r = 0, 1, 2` (`1, 2, 6`, not proved here);
   arbitrary `TriangularApexFamily` instances can exceed it because `apex (a :: b :: R)` does not
   discard the leftmost bit `a` (not proved here).
3. Non-monotonicity of fixed-length even-zero clearing: the set of length-10 prefixes, white at
   all even indices, that are cleared by an exact length-`2 * d` `InG0` suffix has cardinality 28
   at `d = 7` and 26 at `d = 8` (`fixed_suffix_image_not_monotone`).
4. Infinite OR-absorption collision family: for every `k ≥ 1`, the two distinct length-`(6 * k + 5)`
   even-bit vectors supported at east indices `(0, 6 * k + 4)` and `(4, 6 * k + 4)` generate
   `InG0` suffixes whose evolutions coincide identically after 4 steps under any number of leading
   white cells, and therefore force the exact same length-`2 * r` prefix for every `r : Nat`
   (`or_absorption_collision_family`).
-/

namespace Ruliology.CellularAutomata.Rule30ApexObstructions

open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30CoarseGraining
open Ruliology.CellularAutomata.Rule30ApexModels

/-! ## 0. Private List and Bitwise Helpers -/

private theorem list_eq_of_length_eq_of_getD {u v : List Bool} {b : Nat}
    (hu : u.length = b) (hv : v.length = b)
    (hget : ∀ i : Nat, i < b → u.getD i false = v.getD i false) : u = v := by
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  have h := hget i (by omega)
  simpa [List.getD_eq_getElem?_getD, hi1, hi2] using h

private theorem list_length_filter_eq_countP {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = l.countP p := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons, List.countP_cons]
    cases p a <;> simp [ih]

private theorem list_nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction h with
  | nil => simp
  | @cons a rest ha _ ih =>
    simp only [List.filter_cons]
    split
    · simp only [List.nodup_cons]
      exact ⟨fun hm => ha a (List.mem_filter.mp hm).1 rfl, ih⟩
    · exact ih

private theorem list_nodup_map_on {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (h : l.Nodup) :
    (l.map f).Nodup := by
  induction h with
  | nil => simp
  | @cons a rest ha _ ih =>
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih (fun x hx y hy hxy =>
      hinj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy) hxy)⟩
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
    have heq := hinj b (List.Mem.tail _ hb) a (List.Mem.head _) hfb
    exact ha b hb heq.symm

private theorem list_drop_append_of_ge_length {α : Type} {u v : List α} {n : Nat}
    (h : u.length ≤ n) : (u ++ v).drop n = v.drop (n - u.length) := by
  induction u generalizing n with
  | nil => simp
  | cons a rest ih =>
    cases n with
    | zero => simp at h
    | succ n' =>
      simp only [List.cons_append, List.drop_succ_cons, List.length_cons]
      rw [ih (by simp at h; omega), show n' + 1 - (rest.length + 1) = n' - rest.length by omega]

private theorem nat_testBit_lt_of_ge {k x : Nat} (hx : x < 2 ^ k) {i : Nat} (hi : k ≤ i) :
    x.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))

private theorem nat_lt_of_testBit_false : ∀ (k x : Nat),
    (∀ i : Nat, k ≤ i → x.testBit i = false) → x < 2 ^ k
  | 0, x, h => by
    have hz : x = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      simp [h i (Nat.zero_le _)]
    rw [hz]; decide
  | k + 1, x, h => by
    have hdiv : x / 2 < 2 ^ k := nat_lt_of_testBit_false k (x / 2) (fun i hi => by
      have := h (i + 1) (by omega)
      rw [show i + 1 = 1 + i by omega, ← Nat.testBit_shiftRight] at this
      simpa [Nat.shiftRight_eq_div_pow] using this)
    rw [Nat.pow_succ]; omega

private theorem nat_shiftRight_shiftRight (x a b : Nat) : (x >>> a) >>> b = x >>> (a + b) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_shiftRight, Nat.add_assoc]

/-! ## 1. `InG0` Bijection and Exact `2 ^ n` Count -/

/-- Extract the even-indexed entries (`0, 2, 4, ...`) of a Boolean list. -/
def evenBits : List Bool → List Bool
  | [] => []
  | [a] => [a]
  | a :: _ :: rest => a :: evenBits rest

private theorem length_evenBits_even : ∀ (n : Nat) (w : List Bool),
    w.length = 2 * n → (evenBits w).length = n
  | 0, [], _ => rfl
  | 0, _ :: _, hw => by simp at hw
  | _ + 1, [], hw => by simp at hw
  | _ + 1, [_], hw => by simp at hw; omega
  | n + 1, _ :: _ :: rest, hw => by
    simp only [evenBits, List.length_cons]
    have ih := length_evenBits_even n rest (by simp at hw; omega)
    omega

private theorem evenBits_makeG0 : ∀ ev : List Bool, evenBits (makeG0 ev) = ev
  | [] => rfl
  | a :: ev => by
    simp only [makeG0, evenBits, evenBits_makeG0 ev]

/-- Every even-length row `w` of length `2 * n` satisfying `InG0 w` equals `makeG0 (evenBits w)`. -/
theorem makeG0_unique : ∀ (n : Nat) (w : List Bool),
    w.length = 2 * n → InG0 w → w = makeG0 (evenBits w)
  | 0, [], _, _ => rfl
  | 0, _ :: _, hw, _ => by simp at hw
  | _ + 1, [], hw, _ => by simp at hw
  | _ + 1, [_], hw, _ => by simp at hw; omega
  | n + 1, a :: b :: rest, hw, hg => by
    have hrestLen : rest.length = 2 * n := by simp at hw; omega
    have hall := (apex_flip_last_iff (n + 1) (a :: b :: rest) hw).mp hg
    have h0 : apex (b :: rest) = false := hall 0 (by omega)
    have hb : b = apex (false :: rest) := by
      cases b with
      | false => exact h0.symm
      | true =>
        have hf := apex_flip_head false rest (by omega)
        change apex (true :: rest) = !apex (false :: rest) at hf
        rw [h0] at hf
        cases hap : apex (false :: rest) with
        | true => rfl
        | false => rw [hap] at hf; cases hf
    have hrestG0 : InG0 rest := by
      unfold InG0
      rw [apex_flip_last_iff n rest hrestLen]
      intro j hj
      have h := hall (j + 1) (by omega)
      have hdrop : (a :: b :: rest).drop (2 * (j + 1) + 1) = rest.drop (2 * j + 1) := by
        simp [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega]
      rwa [hdrop] at h
    have ih := makeG0_unique n rest hrestLen hrestG0
    simp only [evenBits, makeG0]
    rw [← ih, ← hb]

private theorem makeG0_injective {ev1 ev2 : List Bool} (h : makeG0 ev1 = makeG0 ev2) : ev1 = ev2 := by
  have := congrArg evenBits h
  rwa [evenBits_makeG0, evenBits_makeG0] at this

theorem makeG0_iff_inG0 (n : Nat) (w : List Bool) (hw : w.length = 2 * n) :
    InG0 w ↔ w = makeG0 (evenBits w) := by
  constructor
  · exact makeG0_unique n w hw
  · intro h; rw [h]; exact makeG0_inG0 _

/-- Canonical duplicate-free list of all `2 ^ n` Boolean lists of length `n`. -/
def allBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBoolLists n).map (false :: ·) ++ (allBoolLists n).map (true :: ·)

private theorem length_allBoolLists : ∀ n : Nat, (allBoolLists n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [allBoolLists, List.length_append, List.length_map, length_allBoolLists n,
      Nat.pow_succ]
    omega

private theorem mem_allBoolLists : ∀ (n : Nat) (w : List Bool), w ∈ allBoolLists n ↔ w.length = n
  | 0, [] => by simp [allBoolLists]
  | 0, _ :: _ => by simp [allBoolLists]
  | n + 1, [] => by simp [allBoolLists]
  | n + 1, b :: bs => by
    cases b <;> simp [allBoolLists, mem_allBoolLists n]

private theorem nodup_map_cons (b : Bool) {l : List (List Bool)} (h : l.Nodup) :
    (l.map (b :: ·)).Nodup := by
  induction h with
  | nil => simp
  | @cons a rest ha _ ih =>
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih⟩
    obtain ⟨a', hm', heq⟩ := List.mem_map.mp hm
    cases heq
    exact ha a hm' rfl

private theorem nodup_allBoolLists : ∀ n : Nat, (allBoolLists n).Nodup
  | 0 => by simp [allBoolLists]
  | n + 1 => by
    simp only [allBoolLists, List.nodup_append]
    refine ⟨nodup_map_cons false (nodup_allBoolLists n),
      nodup_map_cons true (nodup_allBoolLists n), ?_⟩
    intro x hx y hy hxy
    subst hxy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, heq⟩ := List.mem_map.mp hy
    cases heq

private theorem delta_cons_two (a b : Bool) (u : List Bool) (hu : u.length % 2 = 0) :
    delta (a :: b :: u) = (delta u && !(apex (b :: u))) := by
  have huLen : u.length = 2 * (u.length / 2) := by omega
  have hlen : (a :: b :: u).length = 2 * (u.length / 2 + 1) := by simp; omega
  cases hd : delta (a :: b :: u) with
  | true =>
    have hall := (apex_flip_last_iff (u.length / 2 + 1) (a :: b :: u) hlen).mp hd
    have h0 : apex (b :: u) = false := hall 0 (by omega)
    have hdu : delta u = true := by
      rw [apex_flip_last_iff (u.length / 2) u huLen]
      intro j hj
      have h := hall (j + 1) (by omega)
      have hdrop : (a :: b :: u).drop (2 * (j + 1) + 1) = u.drop (2 * j + 1) := by
        simp [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega]
      rwa [hdrop] at h
    simp [h0, hdu]
  | false =>
    cases hdu : delta u with
    | false => simp
    | true =>
      cases hb : apex (b :: u) with
      | true => simp
      | false =>
        exfalso
        have htrue : delta (a :: b :: u) = true := by
          rw [apex_flip_last_iff (u.length / 2 + 1) (a :: b :: u) hlen]
          intro j hj
          cases j with
          | zero => exact hb
          | succ j' =>
            have hdrop : (a :: b :: u).drop (2 * (j' + 1) + 1) = u.drop (2 * j' + 1) := by
              simp [show 2 * (j' + 1) + 1 = (2 * j' + 1) + 2 by omega]
            rw [hdrop]
            exact (apex_flip_last_iff (u.length / 2) u huLen).mp hdu j' (by omega)
        rw [htrue] at hd
        cases hd

private theorem countP_delta_cons_two (u : List Bool) (hu : u.length % 2 = 0) :
    (if delta (false :: false :: u) then 1 else 0) +
      (if delta (false :: true :: u) then 1 else 0) +
      (if delta (true :: false :: u) then 1 else 0) +
      (if delta (true :: true :: u) then 1 else 0) =
      2 * (if delta u then 1 else 0) := by
  rw [delta_cons_two false false u hu, delta_cons_two false true u hu,
      delta_cons_two true false u hu, delta_cons_two true true u hu,
      show apex (true :: u) = !apex (false :: u) from apex_flip_head false u hu]
  cases delta u <;> cases apex (false :: u) <;> decide

private theorem countP_append {α : Type} (l1 l2 : List α) (p : α → Bool) :
    (l1 ++ l2).countP p = l1.countP p + l2.countP p := by
  induction l1 with
  | nil => simp
  | cons a rest ih =>
    simp only [List.cons_append, List.countP_cons, ih]
    cases p a <;> omega

private theorem countP_map {α β : Type} (l : List α) (f : α → β) (p : β → Bool) :
    (l.map f).countP p = l.countP (fun x => p (f x)) := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp only [List.map_cons, List.countP_cons, ih]

private theorem countP_delta_allBoolLists : ∀ n : Nat,
    (allBoolLists (2 * n)).countP delta = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    have hstep : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [hstep, allBoolLists, countP_append, countP_map, countP_map]
    change ((allBoolLists (2 * n)).map (false :: ·) ++
              (allBoolLists (2 * n)).map (true :: ·)).countP (fun x => delta (false :: x)) +
           ((allBoolLists (2 * n)).map (false :: ·) ++
              (allBoolLists (2 * n)).map (true :: ·)).countP (fun x => delta (true :: x)) =
           2 ^ (n + 1)
    rw [countP_append, countP_append, countP_map, countP_map, countP_map, countP_map]
    have hsum : ∀ l : List (List Bool), (∀ u ∈ l, u.length = 2 * n) →
        l.countP (fun u => delta (false :: false :: u)) +
          l.countP (fun u => delta (false :: true :: u)) +
          l.countP (fun u => delta (true :: false :: u)) +
          l.countP (fun u => delta (true :: true :: u)) =
          2 * l.countP delta := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons u rest ih =>
        intro hall
        have hu : u.length % 2 = 0 := by have := hall u (List.Mem.head _); omega
        have hih := ih (fun v hv => hall v (List.Mem.tail _ hv))
        have hpair := countP_delta_cons_two u hu
        simp only [List.countP_cons]
        omega
    have h := hsum (allBoolLists (2 * n)) (fun u hu => (mem_allBoolLists (2 * n) u).mp hu)
    rw [show (allBoolLists (2 * n)).countP (fun u => delta (false :: false :: u)) +
            (allBoolLists (2 * n)).countP (fun u => delta (false :: true :: u)) +
            ((allBoolLists (2 * n)).countP (fun u => delta (true :: false :: u)) +
             (allBoolLists (2 * n)).countP (fun u => delta (true :: true :: u))) =
          (allBoolLists (2 * n)).countP (fun u => delta (false :: false :: u)) +
            (allBoolLists (2 * n)).countP (fun u => delta (false :: true :: u)) +
            (allBoolLists (2 * n)).countP (fun u => delta (true :: false :: u)) +
            (allBoolLists (2 * n)).countP (fun u => delta (true :: true :: u)) by omega]
    rw [h, countP_delta_allBoolLists n, Nat.pow_succ]
    omega

/-- Exactly `2 ^ n` Boolean rows of length `2 * n` satisfy `InG0`. -/
theorem inG0_count_eq_pow (n : Nat) :
    ((allBoolLists (2 * n)).filter delta).length = 2 ^ n := by
  rw [list_length_filter_eq_countP]
  exact countP_delta_allBoolLists n

/-! ## 2. Bit Encoding (`natToBits` / `bitsToNat`) and Universal `(4 ^ r + 2) / 3` Rank Cap -/

/-- Decode the low `n` bits of `x` as a length-`n` Boolean list with bit 0 at the right end. -/
private def natToBits : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, x => x.testBit n :: natToBits n x

/-- Encode a Boolean list into a `Nat` with the last element at bit 0. -/
private def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 <<< bs.length else 0) ||| bitsToNat bs

private theorem length_natToBits : ∀ (n x : Nat), (natToBits n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [natToBits, length_natToBits n x]

private theorem natToBits_congr : ∀ (n x y : Nat),
    (∀ i, i < n → x.testBit i = y.testBit i) → natToBits n x = natToBits n y
  | 0, _, _, _ => rfl
  | n + 1, x, y, h => by
    simp only [natToBits, h n (by omega),
      natToBits_congr n x y (fun i hi => h i (by omega))]

private theorem natToBits_testBit_eq (n x i : Nat) (hi : i < n) :
    (natToBits n x).getD (n - 1 - i) false = x.testBit i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases htop : i = n
    · subst htop; simp [natToBits]
    · have : n + 1 - 1 - i = (n - 1 - i) + 1 := by omega
      rw [this, natToBits, List.getD_cons_succ]
      exact ih (by omega)

private theorem bitsToNat_lt : ∀ (L : List Bool), bitsToNat L < 2 ^ L.length
  | [] => by simp [bitsToNat]
  | b :: bs => by
    have ih := bitsToNat_lt bs
    apply nat_lt_of_testBit_false
    intro i hi
    have hsh : 1 <<< bs.length = 2 ^ bs.length := by simp [Nat.shiftLeft_eq]
    simp only [bitsToNat, Nat.testBit_or]
    have hlo : (bitsToNat bs).testBit i = false :=
      nat_testBit_lt_of_ge ih (by simp at hi; omega)
    cases b with
    | false => simp [hlo]
    | true =>
      simp only [↓reduceIte, hsh, Nat.testBit_two_pow, hlo, Bool.or_false]
      simp only [List.length_cons] at hi
      have : bs.length ≠ i := by omega
      simp [this]

private theorem testBit_bitsToNat : ∀ (L : List Bool) (i : Nat),
    (bitsToNat L).testBit i = if i < L.length then L.getD (L.length - 1 - i) false else false
  | [], i => by simp [bitsToNat]
  | b :: bs, i => by
    have ih := testBit_bitsToNat bs i
    have hsh : 1 <<< bs.length = 2 ^ bs.length := by simp [Nat.shiftLeft_eq]
    simp only [bitsToNat, List.length_cons, Nat.testBit_or, ih]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_or]
      by_cases hi : i < bs.length
      · have h1 : i < bs.length + 1 := by omega
        have h2 : bs.length - i = (bs.length - 1 - i) + 1 := by omega
        simp [hi, h1, h2]
      · by_cases heq : i = bs.length
        · subst heq; simp
        · simp [hi, show ¬ (i < bs.length + 1) by omega]
    | true =>
      simp only [↓reduceIte, hsh, Nat.testBit_two_pow]
      by_cases heq : i = bs.length
      · subst heq; simp
      · have hne : bs.length ≠ i := fun h => heq h.symm
        simp only [hne, decide_false, Bool.false_or]
        by_cases hi : i < bs.length
        · have h1 : i < bs.length + 1 := by omega
          have h2 : bs.length - i = (bs.length - 1 - i) + 1 := by omega
          simp [hi, h1, h2]
        · simp [hi, show ¬ (i < bs.length + 1) by omega]

private theorem natToBits_bitsToNat (L : List Bool) : natToBits L.length (bitsToNat L) = L := by
  apply list_eq_of_length_eq_of_getD (length_natToBits _ _) rfl
  intro j hj
  have h := natToBits_testBit_eq L.length (bitsToNat L) (L.length - 1 - j) (by omega)
  rw [show L.length - 1 - (L.length - 1 - j) = j by omega] at h
  rw [h, testBit_bitsToNat]
  simp [show L.length - 1 - j < L.length by omega,
        show L.length - 1 - (L.length - 1 - j) = j by omega]

private theorem xor_eq_false_iff_eq (a b : Bool) : xor a b = false ↔ b = a := by
  cases a <;> cases b <;> decide

private theorem finXor_congr : ∀ {n : Nat} {f g : Fin n → Bool},
    (∀ i, f i = g i) → finXor n f = finXor n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [finXor, h ⟨0, by omega⟩]
    rw [finXor_congr (fun i => h ⟨i.val + 1, by omega⟩)]

private theorem finXor_false : ∀ (n : Nat), finXor n (fun _ => false) = false
  | 0 => rfl
  | n + 1 => by simp only [finXor, finXor_false n]; rfl

private theorem finXor_xor : ∀ (n : Nat) (f g : Fin n → Bool),
    finXor n (fun i => xor (f i) (g i)) = xor (finXor n f) (finXor n g)
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [finXor, finXor_xor n]
    cases f ⟨0, by omega⟩ <;> cases g ⟨0, by omega⟩ <;>
      cases finXor n (fun i => f ⟨i.val + 1, by omega⟩) <;>
      cases finXor n (fun i => g ⟨i.val + 1, by omega⟩) <;> rfl

private theorem finXor_and_left : ∀ (n : Nat) (c : Bool) (f : Fin n → Bool),
    finXor n (fun i => c && f i) = (c && finXor n f)
  | 0, c, _ => by cases c <;> rfl
  | n + 1, c, f => by
    simp only [finXor, finXor_and_left n]
    cases c <;> cases f ⟨0, by omega⟩ <;> cases finXor n (fun i => f ⟨i.val + 1, by omega⟩) <;> rfl

private theorem finXor_cast {n1 n2 : Nat} (h : n1 = n2) (f : Fin n1 → Bool) :
    finXor n1 f = finXor n2 (fun i => f ⟨i.val, by omega⟩) := by
  subst h; rfl

private theorem finXor_add (n m : Nat) (f : Fin (n + m) → Bool) :
    finXor (n + m) f = xor (finXor n (fun i => f ⟨i.val, by omega⟩))
                           (finXor m (fun j => f ⟨n + j.val, by omega⟩)) := by
  induction n with
  | zero =>
    simp only [finXor, Bool.false_xor]
    rw [finXor_cast (Nat.zero_add m) f]
    apply finXor_congr; intro j; congr 1; exact Fin.ext (by dsimp only; omega)
  | succ n ih =>
    have heq : n + 1 + m = (n + m) + 1 := by omega
    rw [finXor_cast heq f]
    simp only [finXor]
    rw [ih (fun i => f ⟨i.val + 1, by omega⟩)]
    have hR : finXor m (fun j => f ⟨n + j.val + 1, by omega⟩) =
              finXor m (fun j => f ⟨n + 1 + j.val, by omega⟩) := by
      apply finXor_congr; intro j; congr 1; exact Fin.ext (by dsimp only; omega)
    rw [hR]
    cases f ⟨0, by omega⟩ <;>
      cases finXor n (fun i => f ⟨i.val + 1, by omega⟩) <;>
      cases finXor m (fun j => f ⟨n + 1 + j.val, by omega⟩) <;> rfl

private theorem finXor_exists_true : ∀ {n : Nat} {f : Fin n → Bool},
    finXor n f = true → ∃ i : Fin n, f i = true
  | 0, _, h => by simp [finXor] at h
  | n + 1, f, h => by
    simp only [finXor] at h
    cases hf0 : f ⟨0, by omega⟩ with
    | true => exact ⟨⟨0, by omega⟩, hf0⟩
    | false =>
      rw [hf0, Bool.false_xor] at h
      obtain ⟨i, hi⟩ := finXor_exists_true h
      exact ⟨⟨i.val + 1, by omega⟩, hi⟩

private def finSkip {n : Nat} (p : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.val < p.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

private theorem finXor_split : ∀ {n : Nat} (p : Fin (n + 1)) (f : Fin (n + 1) → Bool),
    finXor (n + 1) f = xor (f p) (finXor n (fun i => f (finSkip p i)))
  | 0, p, f => by
    have hp : p = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    subst hp; simp [finXor]
  | n + 1, p, f => by
    by_cases hp0 : p.val = 0
    · have hp : p = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := Fin.ext hp0
      subst hp; simp only [finXor]; congr 1
    · let p' : Fin (n + 1) := ⟨p.val - 1, by omega⟩
      have ih := finXor_split p' (fun j : Fin (n + 1) => f ⟨j.val + 1, by omega⟩)
      have hhead : f p = f ⟨p'.val + 1, by omega⟩ := by
        congr 1; exact Fin.ext (by simp [p']; omega)
      have hskip : ∀ i : Fin n,
          f (finSkip p ⟨i.val + 1, by omega⟩) = f ⟨(finSkip p' i).val + 1, by omega⟩ := by
        intro i; congr 1; unfold finSkip
        by_cases hlt : i.val < p'.val
        · have : i.val + 1 < p.val := by simp [p'] at hlt; omega
          simp [hlt, this]
        · have : ¬ (i.val + 1 < p.val) := by simp [p'] at hlt; omega
          simp [hlt, this]
      have hskip0 : finSkip p ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
        unfold finSkip; simp [show 0 < p.val by omega]
      calc finXor (n + 2) f
          = xor (f ⟨0, by omega⟩) (finXor (n + 1) (fun j => f ⟨j.val + 1, by omega⟩)) := rfl
        _ = xor (f ⟨0, by omega⟩)
                (xor (f p) (finXor n (fun i => f ⟨(finSkip p' i).val + 1, by omega⟩))) := by
            rw [ih, ← hhead]
        _ = xor (f p)
                (xor (f ⟨0, by omega⟩) (finXor n (fun i => f (finSkip p ⟨i.val + 1, by omega⟩)))) := by
            rw [← finXor_congr hskip]
            cases f ⟨0, by omega⟩ <;> cases f p <;>
              cases finXor n (fun i => f (finSkip p ⟨i.val + 1, by omega⟩)) <;> rfl
        _ = xor (f p) (finXor (n + 1) (fun i => f (finSkip p i))) := by
            simp only [finXor, hskip0]

private theorem finXor_pick_eq {n : Nat} (p : Fin (n + 1)) (f : Fin (n + 1) → Bool) :
    finXor (n + 1) (fun i => f i && decide (i = p)) = f p := by
  rw [finXor_split p]
  have hzero : finXor n (fun i => f (finSkip p i) && decide (finSkip p i = p)) = false := by
    rw [← finXor_false n]; apply finXor_congr; intro i
    have hne : finSkip p i ≠ p := by
      unfold finSkip; intro heq; have hv := congrArg Fin.val heq
      split at hv <;> dsimp only at hv <;> have := i.isLt <;> omega
    simp [hne]
  rw [hzero]; simp

private theorem f2_factor_triangular_le : ∀ {M S : Nat}
    (P : Fin M → Fin S → Bool) (Q : Fin S → Fin M → Bool),
    (∀ i : Fin M, finXor S (fun s => P i s && Q s i) = true) →
    (∀ i j : Fin M, i.val < j.val → finXor S (fun s => P i s && Q s j) = false) →
    M ≤ S
  | 0, _, _, _, _, _ => Nat.zero_le _
  | _ + 1, 0, _, _, hdiag, _ => by
    have h0 := hdiag ⟨0, by omega⟩; simp [finXor] at h0
  | M + 1, S + 1, P, Q, hdiag, habove => by
    obtain ⟨sStar, hsTrue⟩ := finXor_exists_true (hdiag ⟨0, by omega⟩)
    rw [Bool.and_eq_true] at hsTrue
    obtain ⟨hP0, _⟩ := hsTrue
    have hQelim : ∀ j : Fin M,
        Q sStar ⟨j.val + 1, by omega⟩ =
          finXor S (fun s => P ⟨0, by omega⟩ (finSkip sStar s) &&
            Q (finSkip sStar s) ⟨j.val + 1, by omega⟩) := by
      intro j
      have h0 := habove ⟨0, Nat.zero_lt_succ M⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
        (Nat.zero_lt_succ j.val)
      rw [finXor_split sStar, hP0, Bool.true_and] at h0
      exact ((xor_eq_false_iff_eq _ _).mp h0).symm
    let P' : Fin M → Fin S → Bool := fun i s =>
      xor (P ⟨i.val + 1, by omega⟩ (finSkip sStar s))
          (P ⟨i.val + 1, by omega⟩ sStar && P ⟨0, by omega⟩ (finSkip sStar s))
    let Q' : Fin S → Fin M → Bool := fun s j => Q (finSkip sStar s) ⟨j.val + 1, by omega⟩
    have hfactor : ∀ i j : Fin M,
        finXor S (fun s => P' i s && Q' s j) =
          finXor (S + 1) (fun s => P ⟨i.val + 1, by omega⟩ s && Q s ⟨j.val + 1, by omega⟩) := by
      intro i j
      rw [finXor_split sStar, hQelim j,
          ← finXor_and_left S (P ⟨i.val + 1, by omega⟩ sStar), ← finXor_xor]
      apply finXor_congr; intro s; simp only [P', Q']
      cases P ⟨i.val + 1, by omega⟩ (finSkip sStar s) <;>
        cases P ⟨i.val + 1, by omega⟩ sStar <;>
        cases P ⟨0, by omega⟩ (finSkip sStar s) <;>
        cases Q (finSkip sStar s) ⟨j.val + 1, by omega⟩ <;> rfl
    exact Nat.succ_le_succ (f2_factor_triangular_le P' Q'
      (fun i => by rw [hfactor]; exact hdiag ⟨i.val + 1, by omega⟩)
      (fun i j hij => by
        rw [hfactor]
        exact habove ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
          ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Nat.succ_lt_succ hij)))

private theorem four_pow_add_two_mod_three : ∀ r : Nat, (4 ^ r + 2) % 3 = 0
  | 0 => rfl
  | r + 1 => by
    have ih := four_pow_add_two_mod_three r
    rw [Nat.pow_succ]; omega

private theorem deltaBasisLen_succ (r : Nat) :
    (4 ^ (r + 1) + 2) / 3 = (4 ^ r + 2) / 3 + 4 ^ r := by
  have hm := four_pow_add_two_mod_three r
  have hm1 := four_pow_add_two_mod_three (r + 1)
  rw [Nat.pow_succ] at hm1 ⊢
  omega

private theorem two_pow_two_mul (r : Nat) : 2 ^ (2 * r) = 4 ^ r := by
  rw [Nat.pow_mul]

/-- Universal `F2` factorization of `(L, S) ↦ delta (L ++ S)` over all prefixes `L` of length
`2 * r` and all even-length suffixes `S` through dimension `(4 ^ r + 2) / 3`. -/
theorem delta_f2_factor_cut_even : ∀ r : Nat,
    ∃ B : Fin ((4 ^ r + 2) / 3) → List Bool → Bool,
      ∀ L : List Bool, L.length = 2 * r →
        ∃ c : Fin ((4 ^ r + 2) / 3) → Bool,
          ∀ S : List Bool, S.length % 2 = 0 →
            delta (L ++ S) = finXor ((4 ^ r + 2) / 3) (fun s => c s && B s S)
  | 0 =>
    ⟨fun _ S => delta S, fun L hL => by
      cases L with
      | nil => exact ⟨fun _ => true, fun S _ => by simp [finXor]⟩
      | cons _ _ => simp at hL⟩
  | r + 1 => by
    obtain ⟨Br, hBr⟩ := delta_f2_factor_cut_even r
    let dr := (4 ^ r + 2) / 3
    let B : Fin (dr + 4 ^ r) → List Bool → Bool := fun s S =>
      if h : s.val < dr then Br ⟨s.val, h⟩ S
      else delta (false :: false :: natToBits (2 * r) (s.val - dr) ++ S)
    have hEq := deltaBasisLen_succ r
    refine ⟨fun s S => B ⟨s.val, by omega⟩ S, fun L hL => ?_⟩
    cases L with
    | nil => simp at hL
    | cons a rest =>
      cases rest with
      | nil => simp at hL; omega
      | cons b L' =>
        have hL' : L'.length = 2 * r := by simp at hL; omega
        obtain ⟨c', hc'⟩ := hBr L' hL'
        have hidxLt : bitsToNat L' < 4 ^ r := by
          rw [← two_pow_two_mul, ← hL']; exact bitsToNat_lt L'
        let idx : Fin (4 ^ r) := ⟨bitsToNat L', hidxLt⟩
        let c : Fin (dr + 4 ^ r) → Bool := fun s =>
          if h : s.val < dr then b && c' ⟨s.val, h⟩
          else decide (s.val - dr = idx.val)
        refine ⟨fun s => c ⟨s.val, by omega⟩, fun S hS => ?_⟩
        rw [finXor_cast hEq]
        simp only [c, B]
        rw [finXor_add dr (4 ^ r)]
        have hLpart : finXor dr (fun i => (b && c' i) && Br i S) = (b && delta (L' ++ S)) := by
          rw [hc' S hS, ← finXor_and_left]
          apply finXor_congr; intro i; exact Bool.and_assoc _ _ _
        have hRpart : finXor (4 ^ r) (fun j =>
            decide (dr + j.val - dr = idx.val) &&
              delta (false :: false :: natToBits (2 * r) (dr + j.val - dr) ++ S)) =
            delta (false :: false :: L' ++ S) := by
          have hpos : 0 < 4 ^ r := Nat.pow_pos (by decide)
          have hconv : finXor (4 ^ r) (fun j =>
              decide (dr + j.val - dr = idx.val) &&
                delta (false :: false :: natToBits (2 * r) (dr + j.val - dr) ++ S)) =
              finXor (4 ^ r) (fun j =>
                delta (false :: false :: natToBits (2 * r) j.val ++ S) && decide (j = idx)) := by
            apply finXor_congr; intro j
            simp only [Nat.add_sub_cancel_left]
            rw [Bool.and_comm]
            congr 1
          rw [hconv]
          have hpick : ∀ (n : Nat) (p : Fin n) (f : Fin n → Bool),
              finXor n (fun j => f j && decide (j = p)) = f p := by
            intro n p f
            cases n with
            | zero => exact Fin.elim0 p
            | succ m => exact finXor_pick_eq p f
          rw [hpick (4 ^ r) idx]
          have hnb : natToBits (2 * r) idx.val = L' := by
            rw [show 2 * r = L'.length from hL'.symm]; exact natToBits_bitsToNat L'
          simp [hnb]
        have hsimpL : finXor dr (fun i =>
            (if h : i.val < dr then b && c' ⟨i.val, h⟩ else decide (i.val - dr = idx.val)) &&
              (if h : i.val < dr then Br ⟨i.val, h⟩ S
               else delta (false :: false :: natToBits (2 * r) (i.val - dr) ++ S))) =
            finXor dr (fun i => (b && c' i) && Br i S) := by
          apply finXor_congr; intro i
          have hlt : i.val < dr := i.isLt
          rw [dite_eq_left hlt, dite_eq_left hlt]
        have hsimpR : finXor (4 ^ r) (fun j =>
            (if h : dr + j.val < dr then b && c' ⟨dr + j.val, h⟩
             else decide (dr + j.val - dr = idx.val)) &&
              (if h : dr + j.val < dr then Br ⟨dr + j.val, h⟩ S
               else delta (false :: false :: natToBits (2 * r) (dr + j.val - dr) ++ S))) =
            finXor (4 ^ r) (fun j =>
              decide (dr + j.val - dr = idx.val) &&
                delta (false :: false :: natToBits (2 * r) (dr + j.val - dr) ++ S)) := by
          apply finXor_congr; intro j
          have hnlt : ¬ (dr + j.val < dr) := by omega
          rw [dite_eq_right hnlt, dite_eq_right hnlt]
        dsimp only
        rw [hsimpL, hsimpR, hLpart, hRpart]
        have hLS : (L' ++ S).length % 2 = 0 := by rw [List.length_append, hL']; omega
        change delta (a :: b :: (L' ++ S)) =
          xor (b && delta (L' ++ S)) (delta (false :: false :: (L' ++ S)))
        rw [delta_cons_two a b (L' ++ S) hLS, delta_cons_two false false (L' ++ S) hLS]
        cases b with
        | false => simp
        | true =>
          have hf := apex_flip_head false (L' ++ S) hLS
          change apex (true :: (L' ++ S)) = !apex (false :: (L' ++ S)) at hf
          rw [hf]
          cases delta (L' ++ S) <;> cases apex (false :: (L' ++ S)) <;> rfl

/-- Any `M × M` lower-triangular eastern-derivative matrix at prefix length `2 * r` with
even-length suffixes satisfies `M ≤ (4 ^ r + 2) / 3`. -/
theorem delta_triangular_rank_cap (M r : Nat) (L S : Fin M → List Bool)
    (lenL : ∀ i, (L i).length = 2 * r)
    (evenS : ∀ j, (S j).length % 2 = 0)
    (diag : ∀ i, delta (L i ++ S i) = true)
    (above : ∀ i j : Fin M, i.val < j.val → delta (L i ++ S j) = false) :
    M ≤ (4 ^ r + 2) / 3 := by
  obtain ⟨B, hB⟩ := delta_f2_factor_cut_even r
  let P : Fin M → Fin ((4 ^ r + 2) / 3) → Bool := fun i => Classical.choose (hB (L i) (lenL i))
  let Q : Fin ((4 ^ r + 2) / 3) → Fin M → Bool := fun s j => B s (S j)
  have hprod : ∀ i j : Fin M,
      finXor ((4 ^ r + 2) / 3) (fun s => P i s && Q s j) = delta (L i ++ S j) :=
    fun i j => (Classical.choose_spec (hB (L i) (lenL i)) (S j) (evenS j)).symm
  exact f2_factor_triangular_le P Q
    (fun i => by rw [hprod]; exact diag i)
    (fun i j hij => by rw [hprod]; exact above i j hij)

/-- Every eastern-derivative `TriangularApexFamily` at even cut `2 * r` has order at most
`(4 ^ r + 2) / 3`. -/
theorem cut_even_f2_rank_cap {M r N : Nat} (F : TriangularApexFamily M (2 * r) N)
    (S : Fin M → List Bool)
    (evenS : ∀ j, (S j).length % 2 = 0)
    (hR0 : ∀ j, F.R0 j = S j ++ [false])
    (hR1 : ∀ j, F.R1 j = S j ++ [true]) :
    M ≤ (4 ^ r + 2) / 3 := by
  apply delta_triangular_rank_cap M r F.L S F.lenL evenS
  · intro i
    have hd := F.diag i
    rw [hR0 i, hR1 i] at hd
    unfold delta
    rw [Bool.xor_comm]
    simpa [List.append_assoc] using hd
  · intro i j hij
    have ha := F.above i j hij
    rw [hR0 j, hR1 j] at ha
    unfold delta
    rw [Bool.xor_comm]
    simpa [List.append_assoc] using ha

/-! ## 3. Bit-Parallel `Nat` Bridges and Non-Monotonicity of Fixed-`d` Clearing -/

/-- One unmasked bit-parallel Rule 30 step in LSB-rightmost coordinates. -/
private def stepNat (x : Nat) : Nat := (x >>> 2) ^^^ ((x >>> 1) ||| x)

/-- Evaluate the Rule 30 apex of a `(2 * t + 1)`-bit LSB-rightmost row stored in `x`. -/
private def apexNat : Nat → Nat → Nat
  | 0, x => x &&& 1
  | t + 1, x => apexNat t (stepNat x)

/-- Build the LSB-rightmost encoding of `makeG0` on an `s`-bit even-bit word `ev`. -/
private def makeG0Nat : Nat → Nat → Nat
  | 0, _ => 0
  | s + 1, ev =>
    let w := makeG0Nat s ev
    let b := apexNat s w
    let a := (ev >>> s) &&& 1
    w ||| (b <<< (2 * s)) ||| (a <<< (2 * s + 1))

/-- Bitmask of all `2 ^ k` prefixes of length `2 * (k + 1)` (with leftmost bit `false`) cleared
by a `2 * t`-bit row `w` satisfying `InG0`. -/
private def clearedMaskFrom (t : Nat) (w : Nat) (posL : Nat) : Nat → Nat → Nat
  | 0, curL =>
    let b := apexNat t w
    1 <<< (curL ||| (b <<< posL))
  | k + 1, curL =>
    let b := apexNat t w
    let w0 := w ||| (b <<< (2 * t))
    let L0 := curL ||| (b <<< posL)
    clearedMaskFrom (t + 1) w0 (posL + 2) k L0 |||
      clearedMaskFrom (t + 1) (w0 ||| (1 <<< (2 * t + 1))) (posL + 2) k
        (L0 ||| (1 <<< (posL + 1)))

private theorem testBit_stepNat (x i : Nat) :
    (stepNat x).testBit i = rule (x.testBit (i + 2)) (x.testBit (i + 1)) (x.testBit i) := by
  unfold stepNat rule
  simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight,
    show 2 + i = i + 2 by omega, show 1 + i = i + 1 by omega]

private theorem natToBits_stepNat : ∀ (w x : Nat),
    stepRow (natToBits (w + 2) x) = natToBits w (stepNat x)
  | 0, _ => rfl
  | w + 1, x => by
    change stepRow (x.testBit (w + 2) :: x.testBit (w + 1) :: x.testBit w :: natToBits w x) =
      (stepNat x).testBit w :: natToBits w (stepNat x)
    simp only [stepRow, testBit_stepNat]
    exact congrArg (List.cons _) (natToBits_stepNat w x)

private theorem apex_eq_topCell_eq (t : Nat) (w : List Bool) (hw : w.length = 2 * t + 1) :
    apex w = topCell t w := by
  unfold apex
  rw [show w.length / 2 = t by omega]

private theorem apexNat_eq_apex : ∀ (t x : Nat),
    apexNat t x = (apex (natToBits (2 * t + 1) x)).toNat
  | 0, x => by
    simp only [apexNat, apex, natToBits, List.length_cons, List.length_nil]
    have ht : x &&& 1 = (x.testBit 0).toNat := by
      have h : (x &&& 1).testBit 0 = x.testBit 0 := by simp
      have hlt : x &&& 1 < 2 := by
        have : x &&& 1 ≤ 1 := Nat.and_le_right
        omega
      cases hb : x.testBit 0 with
      | false =>
        rw [hb] at h
        change x &&& 1 = 0
        rcases Nat.eq_zero_or_pos (x &&& 1) with hz | hp
        · exact hz
        · have heq1 : x &&& 1 = 1 := by omega
          rw [heq1] at h; simp at h
      | true =>
        rw [hb] at h
        change x &&& 1 = 1
        have : x &&& 1 ≠ 0 := by intro hz; rw [hz] at h; simp at h
        omega
    rw [ht]; rfl
  | t + 1, x => by
    rw [apexNat, apexNat_eq_apex t (stepNat x)]
    rw [apex_eq_topCell_eq t _ (length_natToBits _ _),
        apex_eq_topCell_eq (t + 1) _ (length_natToBits _ _)]
    change (topCell t (natToBits (2 * t + 1) (stepNat x))).toNat =
      (topCell t (stepRow (natToBits (2 * t + 3) x))).toNat
    rw [natToBits_stepNat (2 * t + 1) x]

private theorem testBit_two_mul_lt_of_lt {k x : Nat} (hx : x < 2 ^ k) {i : Nat} (hi : k ≤ i) :
    x.testBit i = false :=
  nat_testBit_lt_of_ge hx hi

private theorem makeG0Nat_lt : ∀ (s ev : Nat), makeG0Nat s ev < 2 ^ (2 * s)
  | 0, _ => by simp [makeG0Nat]
  | s + 1, ev => by
    have ih := makeG0Nat_lt s ev
    have hblt : apexNat s (makeG0Nat s ev) < 2 := by
      rw [apexNat_eq_apex]; cases apex _ <;> decide
    have halt : (ev >>> s) &&& 1 < 2 := by
      have : (ev >>> s) &&& 1 ≤ 1 := Nat.and_le_right; omega
    simp only [makeG0Nat]
    apply nat_lt_of_testBit_false
    intro i hi
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
    have h1 : (makeG0Nat s ev).testBit i = false :=
      testBit_two_mul_lt_of_lt ih (by omega)
    have h2 : (apexNat s (makeG0Nat s ev)).testBit (i - 2 * s) = false :=
      testBit_two_mul_lt_of_lt (show apexNat s (makeG0Nat s ev) < 2 ^ 1 from hblt) (by omega)
    have h3 : ((ev >>> s) &&& 1).testBit (i - (2 * s + 1)) = false :=
      testBit_two_mul_lt_of_lt (show (ev >>> s) &&& 1 < 2 ^ 1 from halt) (by omega)
    rw [h1, h2, h3]; simp

private theorem testBit_apexNat_zero (t x : Nat) :
    (apexNat t x).testBit 0 = apex (natToBits (2 * t + 1) x) := by
  rw [apexNat_eq_apex]
  cases apex (natToBits (2 * t + 1) x) <;> decide

private theorem testBit_and_one (y : Nat) (i : Nat) :
    (y &&& 1).testBit i = (decide (i = 0) && y.testBit 0) := by
  simp only [Nat.testBit_and]
  cases i with
  | zero => simp
  | succ k =>
    have h1 : (1 : Nat).testBit (k + 1) = false :=
      nat_testBit_lt_of_ge (by decide : 1 < 2 ^ 1) (by omega)
    simp [h1]

private theorem makeG0Nat_eq_makeG0 : ∀ (s ev : Nat),
    natToBits (2 * s) (makeG0Nat s ev) = makeG0 (natToBits s ev)
  | 0, _ => rfl
  | s + 1, ev => by
    have ih := makeG0Nat_eq_makeG0 s ev
    have hlt := makeG0Nat_lt s ev
    have hblt : apexNat s (makeG0Nat s ev) < 2 ^ 1 := by
      rw [apexNat_eq_apex]; cases apex _ <;> decide
    have htop0 : (makeG0Nat s ev).testBit (2 * s) = false :=
      testBit_two_mul_lt_of_lt hlt (Nat.le_refl _)
    have hres_eq : natToBits (2 * (s + 1)) (makeG0Nat (s + 1) ev) =
        ev.testBit s :: apex (false :: makeG0 (natToBits s ev)) :: makeG0 (natToBits s ev) := by
      change (makeG0Nat (s + 1) ev).testBit (2 * s + 1) ::
          (makeG0Nat (s + 1) ev).testBit (2 * s) ::
          natToBits (2 * s) (makeG0Nat (s + 1) ev) = _
      have hb_top : (makeG0Nat (s + 1) ev).testBit (2 * s + 1) = ev.testBit s := by
        simp only [makeG0Nat, Nat.testBit_or, Nat.testBit_shiftLeft]
        have h1 : (makeG0Nat s ev).testBit (2 * s + 1) = false :=
          testBit_two_mul_lt_of_lt hlt (by omega)
        have h2 : (apexNat s (makeG0Nat s ev)).testBit 1 = false :=
          testBit_two_mul_lt_of_lt hblt (Nat.le_refl _)
        have h3 : ((ev >>> s) &&& 1).testBit 0 = ev.testBit s := by
          simp
        rw [h1, show 2 * s + 1 - 2 * s = 1 by omega, Nat.sub_self, h2, h3]; simp
      have hb_mid : (makeG0Nat (s + 1) ev).testBit (2 * s) =
          apex (false :: makeG0 (natToBits s ev)) := by
        simp only [makeG0Nat, Nat.testBit_or, Nat.testBit_shiftLeft]
        have h2 := testBit_apexNat_zero s (makeG0Nat s ev)
        rw [natToBits, htop0, ih] at h2
        simp [htop0, show ¬ (2 * s + 1 ≤ 2 * s) by omega, h2]
      have hb_low : natToBits (2 * s) (makeG0Nat (s + 1) ev) = makeG0 (natToBits s ev) := by
        rw [← ih]
        apply natToBits_congr
        intro i hi
        simp only [makeG0Nat, Nat.testBit_or, Nat.testBit_shiftLeft]
        simp [show ¬ (2 * s ≤ i) by omega, show ¬ (2 * s + 1 ≤ i) by omega]
      rw [hb_top, hb_mid, hb_low]
    rw [hres_eq, natToBits, makeG0]

private theorem testBit_pair_append (w b a : Nat) (tw : Nat) (hw : w < 2 ^ tw)
    (hb : b < 2) :
    natToBits (tw + 2) (w ||| (b <<< tw) ||| (a <<< (tw + 1))) =
      a.testBit 0 :: b.testBit 0 :: natToBits tw w := by
  change (w ||| (b <<< tw) ||| (a <<< (tw + 1))).testBit (tw + 1) ::
      (w ||| (b <<< tw) ||| (a <<< (tw + 1))).testBit tw ::
      natToBits tw (w ||| (b <<< tw) ||| (a <<< (tw + 1))) = _
  have h1 : (w ||| (b <<< tw) ||| (a <<< (tw + 1))).testBit (tw + 1) = a.testBit 0 := by
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
    have hlo : w.testBit (tw + 1) = false := testBit_two_mul_lt_of_lt hw (by omega)
    have hmid : b.testBit 1 = false := testBit_two_mul_lt_of_lt (show b < 2 ^ 1 from hb) (Nat.le_refl _)
    simp [hlo, show tw + 1 - tw = 1 by omega, hmid]
  have h2 : (w ||| (b <<< tw) ||| (a <<< (tw + 1))).testBit tw = b.testBit 0 := by
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
    simp [testBit_two_mul_lt_of_lt hw (Nat.le_refl _), show ¬ (tw + 1 ≤ tw) by omega]
  have h3 : natToBits tw (w ||| (b <<< tw) ||| (a <<< (tw + 1))) = natToBits tw w := by
    apply natToBits_congr; intro i hi
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
    simp [show ¬ (tw ≤ i) by omega, show ¬ (tw + 1 ≤ i) by omega]
  rw [h1, h2, h3]

private theorem testBit_one_shiftLeft (m L : Nat) :
    (1 <<< m).testBit L = decide (m = L) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

private theorem natToBits_succ_pair (posL k L : Nat) :
    natToBits (2 * (k + 1) + 2) (L >>> posL) =
      natToBits (2 * (k + 1)) (L >>> (posL + 2)) ++
        [L.testBit (posL + 1), L.testBit posL] := by
  have haux : ∀ m x : Nat, natToBits (m + 2) x = natToBits m (x >>> 2) ++ [x.testBit 1, x.testBit 0] := by
    intro m; induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      change x.testBit (m + 2) :: natToBits (m + 2) x =
        (x >>> 2).testBit m :: (natToBits m (x >>> 2) ++ [x.testBit 1, x.testBit 0])
      rw [Nat.testBit_shiftRight, show 2 + m = m + 2 by omega, ih x]
  rw [haux (2 * (k + 1)) (L >>> posL), nat_shiftRight_shiftRight]
  simp only [Nat.testBit_shiftRight, Nat.add_zero]

private theorem testBit_pair_append_curL (curL b a posL : Nat) (hcur : curL < 2 ^ posL)
    (hb : b < 2) (ha : a < 2) :
    curL ||| (b <<< posL) ||| (a <<< (posL + 1)) < 2 ^ (posL + 2) := by
  apply nat_lt_of_testBit_false
  intro i hi
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
  have h1 : curL.testBit i = false := testBit_two_mul_lt_of_lt hcur (by omega)
  have h2 : b.testBit (i - posL) = false :=
    testBit_two_mul_lt_of_lt (show b < 2 ^ 1 from hb) (by omega)
  have h3 : a.testBit (i - (posL + 1)) = false :=
    testBit_two_mul_lt_of_lt (show a < 2 ^ 1 from ha) (by omega)
  rw [h1, h2, h3]; simp

private theorem inG0_cons_two_iff (a b : Bool) (u : List Bool) (hu : u.length % 2 = 0) :
    InG0 (a :: b :: u) ↔ InG0 u ∧ b = apex (false :: u) := by
  unfold InG0
  rw [delta_cons_two a b u hu]
  cases delta u with
  | false => simp
  | true =>
    simp only [Bool.true_and, Bool.not_eq_true', true_and]
    cases b with
    | false => constructor <;> intro h <;> exact h.symm
    | true =>
      have hf := apex_flip_head false u hu
      change apex (true :: u) = !apex (false :: u) at hf
      rw [hf]
      cases apex (false :: u) <;> decide

private theorem clearedMaskFrom_testBit_iff :
    ∀ (k t w posL curL L : Nat),
      w < 2 ^ (2 * t) → InG0 (natToBits (2 * t) w) → curL < 2 ^ posL →
      ((clearedMaskFrom t w posL k curL).testBit L = true ↔
        L < 2 ^ (posL + 2 * k + 1) ∧
        (∀ i, i < posL → L.testBit i = curL.testBit i) ∧
        InG0 (natToBits (2 * (k + 1)) (L >>> posL) ++ natToBits (2 * t) w))
  | 0, t, w, posL, curL, L, hw, hg, hcur => by
    simp only [clearedMaskFrom, testBit_one_shiftLeft, decide_eq_true_eq]
    have hblt : apexNat t w < 2 ^ 1 := by rw [apexNat_eq_apex]; cases apex _ <;> decide
    have hbbit : (apexNat t w).testBit 0 = apex (false :: natToBits (2 * t) w) := by
      simp only [testBit_apexNat_zero, natToBits, testBit_two_mul_lt_of_lt hw (Nat.le_refl _)]
    have htarget_lt : curL ||| (apexNat t w <<< posL) < 2 ^ (posL + 1) := by
      apply nat_lt_of_testBit_false; intro i hi
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
      have h1 : curL.testBit i = false := testBit_two_mul_lt_of_lt hcur (by omega)
      have h2 : (apexNat t w).testBit (i - posL) = false :=
        testBit_two_mul_lt_of_lt hblt (by omega)
      rw [h1, h2]; simp
    constructor
    · intro heq; subst heq
      refine ⟨htarget_lt, ?_, ?_⟩
      · intro i hi
        simp only [Nat.testBit_or, Nat.testBit_shiftLeft, show ¬ (posL ≤ i) by omega,
          decide_false, Bool.false_and, Bool.or_false]
      · have hLsh : (curL ||| (apexNat t w <<< posL)) >>> posL = apexNat t w := by
          apply Nat.eq_of_testBit_eq; intro i
          simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
          have h1 : curL.testBit (posL + i) = false := testBit_two_mul_lt_of_lt hcur (by omega)
          rw [h1]; simp
        rw [hLsh]
        change InG0 ((apexNat t w).testBit 1 :: (apexNat t w).testBit 0 :: natToBits (2 * t) w)
        rw [inG0_cons_two_iff _ _ _ (by rw [length_natToBits]; omega)]
        exact ⟨hg, hbbit⟩
    · rintro ⟨hLlt, hlow, hG0⟩
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hi : i < posL
      · simp [hlow i hi, show ¬ (posL ≤ i) by omega]
      · by_cases heq : i = posL
        · subst heq
          have hhi : curL.testBit i = false := testBit_two_mul_lt_of_lt hcur (Nat.le_refl _)
          simp only [hhi, Nat.le_refl, decide_true, Bool.true_and, Nat.sub_self, Bool.false_or]
          have hpair : natToBits 2 (L >>> i) = [L.testBit (i + 1), L.testBit i] := by
            change (L >>> i).testBit 1 :: (L >>> i).testBit 0 :: [] = _
            simp [Nat.testBit_shiftRight]
          rw [hpair] at hG0
          change InG0 (L.testBit (i + 1) :: L.testBit i :: natToBits (2 * t) w) at hG0
          have hb := ((inG0_cons_two_iff _ _ _ (by rw [length_natToBits]; omega)).mp hG0).2
          rw [hb, hbbit]
        · have hge : posL + 1 ≤ i := by omega
          have hL0 : L.testBit i = false := testBit_two_mul_lt_of_lt hLlt hge
          have hC0 : curL.testBit i = false := testBit_two_mul_lt_of_lt hcur (by omega)
          have hB0 : (apexNat t w).testBit (i - posL) = false :=
            testBit_two_mul_lt_of_lt hblt (by omega)
          simp [hL0, hC0, hB0]
  | k + 1, t, w, posL, curL, L, hw, hg, hcur => by
    let b := apexNat t w
    have hblt : b < 2 := by change apexNat t w < 2; rw [apexNat_eq_apex]; cases apex _ <;> decide
    have hbbit : b.testBit 0 = apex (false :: natToBits (2 * t) w) := by
      simp only [b, testBit_apexNat_zero, natToBits, testBit_two_mul_lt_of_lt hw (Nat.le_refl _)]
    let w0 := w ||| (b <<< (2 * t))
    let w1 := w0 ||| (1 <<< (2 * t + 1))
    let L0 := curL ||| (b <<< posL)
    let L1 := L0 ||| (1 <<< (posL + 1))
    have hw0_lt : w0 < 2 ^ (2 * (t + 1)) :=
      testBit_pair_append_curL w b 0 (2 * t) hw hblt (by decide) |> fun h => by
        simpa [w0, show 2 * (t + 1) = 2 * t + 2 by omega] using h
    have hw1_lt : w1 < 2 ^ (2 * (t + 1)) := by
      have := testBit_pair_append_curL w b 1 (2 * t) hw hblt (by decide)
      simpa [w1, w0, show 2 * (t + 1) = 2 * t + 2 by omega] using this
    have hw0_bits : natToBits (2 * (t + 1)) w0 =
        false :: apex (false :: natToBits (2 * t) w) :: natToBits (2 * t) w := by
      have := testBit_pair_append w b 0 (2 * t) hw hblt
      simpa [w0, hbbit, show 2 * (t + 1) = 2 * t + 2 by omega] using this
    have hw1_bits : natToBits (2 * (t + 1)) w1 =
        true :: apex (false :: natToBits (2 * t) w) :: natToBits (2 * t) w := by
      have := testBit_pair_append w b 1 (2 * t) hw hblt
      simpa [w1, w0, hbbit, show 2 * (t + 1) = 2 * t + 2 by omega] using this
    have hg0 : InG0 (natToBits (2 * (t + 1)) w0) := by
      rw [hw0_bits, inG0_cons_two_iff _ _ _ (by rw [length_natToBits]; omega)]
      exact ⟨hg, rfl⟩
    have hg1 : InG0 (natToBits (2 * (t + 1)) w1) := by
      rw [hw1_bits, inG0_cons_two_iff _ _ _ (by rw [length_natToBits]; omega)]
      exact ⟨hg, rfl⟩
    have hL0_lt : L0 < 2 ^ (posL + 2) := by
      have := testBit_pair_append_curL curL b 0 posL hcur hblt (by decide)
      simpa [L0] using this
    have hL1_lt : L1 < 2 ^ (posL + 2) :=
      testBit_pair_append_curL curL b 1 posL hcur hblt (by decide)
    have ih0 := clearedMaskFrom_testBit_iff k (t + 1) w0 (posL + 2) L0 L hw0_lt hg0 hL0_lt
    have ih1 := clearedMaskFrom_testBit_iff k (t + 1) w1 (posL + 2) L1 L hw1_lt hg1 hL1_lt
    simp only [clearedMaskFrom, Nat.testBit_or, Bool.or_eq_true]
    change ((clearedMaskFrom (t + 1) w0 (posL + 2) k L0).testBit L = true ∨
            (clearedMaskFrom (t + 1) w1 (posL + 2) k L1).testBit L = true) ↔ _
    rw [ih0, ih1]
    have hlen_eq : posL + 2 + 2 * k + 1 = posL + 2 * (k + 1) + 1 := by omega
    have hlow_L0 : ∀ i, i < posL → L0.testBit i = curL.testBit i := fun i hi => by
      simp [L0, Nat.testBit_or, Nat.testBit_shiftLeft, show ¬ (posL ≤ i) by omega]
    have hlow_L1 : ∀ i, i < posL → L1.testBit i = curL.testBit i := fun i hi => by
      simp [L1, L0, Nat.testBit_or, Nat.testBit_shiftLeft,
            show ¬ (posL ≤ i) by omega, show ¬ (posL + 1 ≤ i) by omega]
    have hbit_L0_mid : L0.testBit posL = apex (false :: natToBits (2 * t) w) := by
      simp [L0, Nat.testBit_or, Nat.testBit_shiftLeft,
            testBit_two_mul_lt_of_lt hcur (Nat.le_refl _), hbbit]
    have hbit_L1_mid : L1.testBit posL = apex (false :: natToBits (2 * t) w) := by
      simp [L1, L0, Nat.testBit_or, Nat.testBit_shiftLeft,
            testBit_two_mul_lt_of_lt hcur (Nat.le_refl _),
            show ¬ (posL + 1 ≤ posL) by omega, hbbit]
    have hbit_L0_hi : L0.testBit (posL + 1) = false := by
      have h1 : curL.testBit (posL + 1) = false := testBit_two_mul_lt_of_lt hcur (by omega)
      have h2 : b.testBit 1 = false := testBit_two_mul_lt_of_lt (show b < 2 ^ 1 from hblt) (Nat.le_refl _)
      simp only [L0, Nat.testBit_or, Nat.testBit_shiftLeft]
      rw [h1, show posL + 1 - posL = 1 by omega, h2]; simp
    have hbit_L1_hi : L1.testBit (posL + 1) = true := by
      simp [L1]
    have hsplit_append :
        natToBits (2 * (k + 1 + 1)) (L >>> posL) ++ natToBits (2 * t) w =
          natToBits (2 * (k + 1)) (L >>> (posL + 2)) ++
            (L.testBit (posL + 1) :: L.testBit posL :: natToBits (2 * t) w) := by
      rw [show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by omega,
          natToBits_succ_pair posL k L, List.append_assoc]
      rfl
    have hG0_drop : ∀ (a' b' : Bool) (pre : List Bool), pre.length % 2 = 0 →
        (InG0 (pre ++ (a' :: b' :: natToBits (2 * t) w)) →
          InG0 (a' :: b' :: natToBits (2 * t) w)) := by
      intro a' b' pre hpre hG
      unfold InG0 at hG ⊢
      let q := pre.length / 2
      have hlenG : (pre ++ (a' :: b' :: natToBits (2 * t) w)).length = 2 * (q + (t + 1)) := by
        simp [length_natToBits]; omega
      rw [apex_flip_last_iff (t + 1) (a' :: b' :: natToBits (2 * t) w) (by simp [length_natToBits]; omega)]
      intro j hj
      have h := (apex_flip_last_iff (q + (t + 1)) _ hlenG).mp hG (q + j) (by omega)
      have hdrop : (pre ++ (a' :: b' :: natToBits (2 * t) w)).drop (2 * (q + j) + 1) =
          (a' :: b' :: natToBits (2 * t) w).drop (2 * j + 1) := by
        rw [list_drop_append_of_ge_length (by omega)]
        congr 1; omega
      rwa [hdrop] at h
    constructor
    · rintro (⟨hLlt, hall, hG⟩ | ⟨hLlt, hall, hG⟩)
      · rw [hlen_eq] at hLlt
        refine ⟨hLlt, fun i hi => (hall i (by omega)).trans (hlow_L0 i hi), ?_⟩
        rw [hsplit_append, hall posL (by omega), hall (posL + 1) (by omega),
            hbit_L0_mid, hbit_L0_hi, ← hw0_bits]
        exact hG
      · rw [hlen_eq] at hLlt
        refine ⟨hLlt, fun i hi => (hall i (by omega)).trans (hlow_L1 i hi), ?_⟩
        rw [hsplit_append, hall posL (by omega), hall (posL + 1) (by omega),
            hbit_L1_mid, hbit_L1_hi, ← hw1_bits]
        exact hG
    · rintro ⟨hLlt, hlow, hG⟩
      rw [hsplit_append] at hG
      have htail := hG0_drop _ _ _ (by rw [length_natToBits]; omega) hG
      have hb_eq := ((inG0_cons_two_iff _ _ _ (by rw [length_natToBits]; omega)).mp htail).2
      cases ha : L.testBit (posL + 1) with
      | false =>
        left
        refine ⟨by rwa [hlen_eq], ?_, ?_⟩
        · intro i hi
          by_cases h1 : i < posL
          · rw [hlow i h1, hlow_L0 i h1]
          · by_cases h2 : i = posL
            · subst h2; rw [hb_eq, hbit_L0_mid]
            · have : i = posL + 1 := by omega
              subst this; rw [ha, hbit_L0_hi]
        · rw [hw0_bits]; rwa [ha, hb_eq] at hG
      | true =>
        right
        refine ⟨by rwa [hlen_eq], ?_, ?_⟩
        · intro i hi
          by_cases h1 : i < posL
          · rw [hlow i h1, hlow_L1 i h1]
          · by_cases h2 : i = posL
            · subst h2; rw [hb_eq, hbit_L1_mid]
            · have : i = posL + 1 := by omega
              subst this; rw [ha, hbit_L1_hi]
        · rw [hw1_bits]; rwa [ha, hb_eq] at hG

/-- All length-`2 * r` Boolean prefixes, white at all even indices, cleared by some exact
length-`2 * d` suffix satisfying `InG0`. -/
def fixedClearingImage (r d : Nat) : List (List Bool) :=
  (allBoolLists (2 * r)).filter (fun L =>
    decide (L ∈ (allBoolLists d).map (fun ev => (makeG0 (List.replicate r false ++ ev)).take (2 * r))))

private theorem makeG0_append_take_prefix (r : Nat) (ev : List Bool) :
    ((makeG0 (List.replicate r false ++ ev)).take (2 * r)).length = 2 * r ∧
    makeG0 (List.replicate r false ++ ev) =
      (makeG0 (List.replicate r false ++ ev)).take (2 * r) ++ makeG0 ev := by
  have hsplit : ∀ (ev1 ev2 : List Bool),
      ∃ P : List Bool, P.length = 2 * ev1.length ∧ makeG0 (ev1 ++ ev2) = P ++ makeG0 ev2 := by
    intro ev1; induction ev1 with
    | nil => intro ev2; exact ⟨[], rfl, rfl⟩
    | cons a ev1 ih =>
      intro ev2
      obtain ⟨P, hlen, heq⟩ := ih ev2
      exact ⟨a :: apex (false :: (P ++ makeG0 ev2)) :: P, by simp [hlen]; omega,
        by simp [makeG0, heq]⟩
  obtain ⟨P, hlen, heq⟩ := hsplit (List.replicate r false) ev
  rw [List.length_replicate] at hlen
  have htake : (makeG0 (List.replicate r false ++ ev)).take (2 * r) = P := by
    rw [heq, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  rw [htake]; exact ⟨hlen, heq⟩

/-- Membership characterization of `fixedClearingImage r d`: `L` is an even-white row of length
`2 * r` admitting some suffix `S` of exact length `2 * d` with `InG0 (L ++ S)`. -/
theorem mem_fixedClearingImage_iff (r d : Nat) (L : List Bool) :
    L ∈ fixedClearingImage r d ↔
      L.length = 2 * r ∧ (∀ k : Nat, k < r → L.getD (2 * k) false = false) ∧
      ∃ S : List Bool, S.length = 2 * d ∧ InG0 (L ++ S) := by
  unfold fixedClearingImage
  simp only [List.mem_filter, mem_allBoolLists, decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨hLlen, ev, hevLen, rfl⟩
    have ⟨hlen, heq⟩ := makeG0_append_take_prefix r ev
    refine ⟨hlen, ?_, makeG0 ev, by rw [length_makeG0, hevLen], ?_⟩
    · intro k hk
      have hget : ((makeG0 (List.replicate r false ++ ev)).take (2 * r)).getD (2 * k) false =
          (makeG0 (List.replicate r false ++ ev)).getD (2 * k) false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show 2 * k < 2 * r by omega)]
      rw [hget, makeG0_even_bit _ k (by simp; omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
      simp [hk]
    · rw [← heq]; exact makeG0_inG0 _
  · rintro ⟨hLlen, hwhite, S, hSlen, hG0⟩
    have huniq := makeG0_unique (r + d) (L ++ S) (by simp [hLlen, hSlen]; omega) hG0
    have hevSplit : evenBits (L ++ S) = evenBits L ++ evenBits S := by
      have haux : ∀ (n : Nat) (u v : List Bool), u.length = 2 * n →
          evenBits (u ++ v) = evenBits u ++ evenBits v := by
        intro n; induction n with
        | zero =>
          intro u _ hu
          cases u with
          | nil => rfl
          | cons _ _ => simp at hu
        | succ n ih =>
          intro u v hu
          cases u with
          | nil => simp at hu
          | cons a rest =>
            cases rest with
            | nil => simp at hu; omega
            | cons b rest' =>
              simp only [List.cons_append, evenBits]
              exact congrArg (List.cons a) (ih rest' v (by simp at hu; omega))
      exact haux r L S hLlen
    have hevL : evenBits L = List.replicate r false := by
      apply list_eq_of_length_eq_of_getD (length_evenBits_even r L hLlen) (List.length_replicate)
      intro k hk
      have hget : (evenBits L).getD k false = L.getD (2 * k) false := by
        have haux : ∀ (n : Nat) (u : List Bool) (j : Nat), u.length = 2 * n → j < n →
            (evenBits u).getD j false = u.getD (2 * j) false := by
          intro n; induction n with
          | zero => intro _ _ _ hj; omega
          | succ n ih =>
            intro u j hu hj
            cases u with
            | nil => simp at hu
            | cons a rest =>
              cases rest with
              | nil => simp at hu; omega
              | cons b rest' =>
                cases j with
                | zero => rfl
                | succ j' =>
                  have h := ih rest' j' (by simp at hu; omega) (by omega)
                  simpa [evenBits, show 2 * (j' + 1) = 2 * j' + 1 + 1 by omega] using h
        exact haux r L k hLlen hk
      rw [hget, hwhite k hk]
      simp [List.getD_eq_getElem?_getD, hk]
    rw [hevSplit, hevL] at huniq
    refine ⟨hLlen, evenBits S, length_evenBits_even d S hSlen, ?_⟩
    have := congrArg (List.take (2 * r)) huniq
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at this
    exact this.symm

private def rangeMask5 (d : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, start =>
    let code := makeG0Nat (5 + d) (start + n) >>> (2 * d)
    (1 <<< code) ||| rangeMask5 d n start

private def popcountBits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => (if m.testBit n then 1 else 0) + popcountBits n m

private theorem testBit_rangeMask5 : ∀ (d n start L : Nat),
    (rangeMask5 d n start).testBit L = true ↔
      ∃ j, j < n ∧ makeG0Nat (5 + d) (start + j) >>> (2 * d) = L
  | _, 0, _, _ => by simp [rangeMask5]
  | d, n + 1, start, L => by
    simp only [rangeMask5, Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft,
      decide_eq_true_eq, testBit_rangeMask5 d n start L]
    constructor
    · rintro (heq | ⟨j, hj, hjeq⟩)
      · exact ⟨n, by omega, heq⟩
      · exact ⟨j, by omega, hjeq⟩
    · rintro ⟨j, hj, hjeq⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · exact Or.inr ⟨j, hlt, hjeq⟩
      · exact Or.inl hjeq

private theorem makeG0Nat_prefix_bits (d ev : Nat) (hev : ev < 2 ^ d) :
    makeG0Nat (5 + d) ev >>> (2 * d) < 512 ∧
    natToBits 10 (makeG0Nat (5 + d) ev >>> (2 * d)) =
      (makeG0 (List.replicate 5 false ++ natToBits d ev)).take 10 := by
  have hlt := makeG0Nat_lt (5 + d) ev
  have hevBits : natToBits (5 + d) ev = List.replicate 5 false ++ natToBits d ev := by
    have haux : ∀ (r : Nat), natToBits (r + d) ev = List.replicate r false ++ natToBits d ev := by
      intro r; induction r with
      | zero => simp
      | succ r ih =>
        rw [Nat.succ_add, natToBits, testBit_two_mul_lt_of_lt hev (by omega), ih,
            List.replicate_succ, List.cons_append]
    exact haux 5
  have htop_zero : (makeG0Nat (5 + d) ev >>> (2 * d)).testBit 9 = false := by
    rw [Nat.testBit_shiftRight]
    have hbit : (makeG0Nat (5 + d) ev).testBit (2 * d + 9) =
        (natToBits (2 * (5 + d)) (makeG0Nat (5 + d) ev)).getD 0 false := by
      have := natToBits_testBit_eq (2 * (5 + d)) (makeG0Nat (5 + d) ev) (2 * d + 9) (by omega)
      simpa [show 2 * (5 + d) - 1 - (2 * d + 9) = 0 by omega] using this.symm
    rw [hbit, makeG0Nat_eq_makeG0, hevBits, makeG0_even_bit _ 0 (by simp)]
    rfl
  have hcode_lt : makeG0Nat (5 + d) ev >>> (2 * d) < 512 := by
    change makeG0Nat (5 + d) ev >>> (2 * d) < 2 ^ 9
    apply nat_lt_of_testBit_false; intro i hi
    by_cases h9 : i = 9
    · subst h9; exact htop_zero
    · rw [Nat.testBit_shiftRight]; exact testBit_two_mul_lt_of_lt hlt (by omega)
  refine ⟨hcode_lt, ?_⟩
  apply list_eq_of_length_eq_of_getD (length_natToBits 10 _)
  · rw [List.length_take, length_makeG0, List.length_append, List.length_replicate,
        length_natToBits]; omega
  · intro j hj
    have h1 := natToBits_testBit_eq 10 (makeG0Nat (5 + d) ev >>> (2 * d)) (9 - j) (by omega)
    rw [show 10 - 1 - (9 - j) = j by omega] at h1
    rw [h1, Nat.testBit_shiftRight]
    have h2 := natToBits_testBit_eq (2 * (5 + d)) (makeG0Nat (5 + d) ev) (2 * d + (9 - j)) (by omega)
    rw [show 2 * (5 + d) - 1 - (2 * d + (9 - j)) = j by omega] at h2
    rw [← h2, makeG0Nat_eq_makeG0, hevBits]
    simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]

private theorem popcountBits_eq_filter_length : ∀ (n m : Nat),
    popcountBits n m = ((List.range n).filter (fun L => m.testBit L)).length
  | 0, _ => rfl
  | n + 1, m => by
    rw [popcountBits, List.range_succ, List.filter_append, List.length_append,
        ← popcountBits_eq_filter_length n m]
    cases hb : m.testBit n <;> simp [hb, Nat.add_comm]

private theorem length_fixedClearingImage_5 (d : Nat) (mask : Nat)
    (hmask : ∀ L, mask.testBit L = true ↔
      ∃ ev, ev < 2 ^ d ∧ makeG0Nat (5 + d) ev >>> (2 * d) = L) :
    (fixedClearingImage 5 d).length = popcountBits 512 mask := by
  have hbits10 : ∀ x < 512, bitsToNat (natToBits 10 x) = x := fun x hx => by
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_bitsToNat, length_natToBits]
    by_cases hi : i < 10
    · simp only [hi, ↓reduceIte]; exact natToBits_testBit_eq 10 x i hi
    · simp only [hi, ↓reduceIte]
      have hx' : x < 2 ^ 10 := Nat.lt_trans hx (by decide : 512 < 1024)
      exact (testBit_two_mul_lt_of_lt hx' (by omega)).symm
  have hmem_range : ∀ L : Nat, L < 512 →
      (mask.testBit L = true ↔ natToBits 10 L ∈ fixedClearingImage 5 d) := by
    intro L hL
    rw [hmask L]
    unfold fixedClearingImage
    simp only [List.mem_filter, mem_allBoolLists, length_natToBits, true_and,
      decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨ev, hev, rfl⟩
      exact ⟨natToBits d ev, length_natToBits d ev, (makeG0Nat_prefix_bits d ev hev).2.symm⟩
    · rintro ⟨evL, hevL, heq⟩
      have hevLen : evL.length = d := hevL
      have hevLt : bitsToNat evL < 2 ^ d := by rw [← hevLen]; exact bitsToNat_lt evL
      refine ⟨bitsToNat evL, hevLt, ?_⟩
      have hnb := natToBits_bitsToNat evL; rw [hevLen] at hnb
      have ⟨hcode_lt, hbits⟩ := makeG0Nat_prefix_bits d (bitsToNat evL) hevLt
      rw [hnb, heq] at hbits
      have := congrArg bitsToNat hbits
      rwa [hbits10 _ hcode_lt, hbits10 _ hL] at this
  have hnodup_f : (fixedClearingImage 5 d).Nodup :=
    list_nodup_filter _ (nodup_allBoolLists 10)
  have hnodup_m : ((List.range 512).filter (fun L => mask.testBit L)).Nodup :=
    list_nodup_filter _ List.nodup_range
  rw [popcountBits_eq_filter_length]
  have hlen_le1 : ((List.range 512).filter (fun L => mask.testBit L)).length ≤
      (fixedClearingImage 5 d).length := by
    have hmap_nodup : (((List.range 512).filter (fun L => mask.testBit L)).map (natToBits 10)).Nodup := by
      apply list_nodup_map_on _ hnodup_m
      intro x hx y hy heq
      have hx' : x < 512 := List.mem_range.mp (List.mem_filter.mp hx).1
      have hy' : y < 512 := List.mem_range.mp (List.mem_filter.mp hy).1
      have := congrArg bitsToNat heq
      rwa [hbits10 x hx', hbits10 y hy'] at this
    have hsub : ∀ w ∈ ((List.range 512).filter (fun L => mask.testBit L)).map (natToBits 10),
        w ∈ fixedClearingImage 5 d := by
      intro w hw
      obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hw
      have ⟨hLr, hLm⟩ := List.mem_filter.mp hL
      exact (hmem_range L (List.mem_range.mp hLr)).mp hLm
    rw [← List.length_map (natToBits 10)]
    exact List.Nodup.length_le_of_subset hmap_nodup hsub
  have hlen_le2 : (fixedClearingImage 5 d).length ≤
      ((List.range 512).filter (fun L => mask.testBit L)).length := by
    have hmap_nodup : ((fixedClearingImage 5 d).map bitsToNat).Nodup := by
      apply list_nodup_map_on _ hnodup_f
      intro x hx y hy heq
      have hxlen : x.length = 10 := (mem_allBoolLists 10 x).mp (List.mem_filter.mp hx).1
      have hylen : y.length = 10 := (mem_allBoolLists 10 y).mp (List.mem_filter.mp hy).1
      have := congrArg (natToBits 10) heq
      have hx_eq : natToBits 10 (bitsToNat x) = x := by
        have := natToBits_bitsToNat x; rwa [hxlen] at this
      have hy_eq : natToBits 10 (bitsToNat y) = y := by
        have := natToBits_bitsToNat y; rwa [hylen] at this
      rwa [hx_eq, hy_eq] at this
    have hsub : ∀ L ∈ (fixedClearingImage 5 d).map bitsToNat,
        L ∈ (List.range 512).filter (fun L => mask.testBit L) := by
      intro L hL
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hL
      have ⟨hwA, hwF⟩ := List.mem_filter.mp hw
      have hwLen : w.length = 10 := (mem_allBoolLists 10 w).mp hwA
      obtain ⟨ev, hevMem, heq⟩ := List.mem_map.mp (of_decide_eq_true hwF)
      have hevLen : ev.length = d := (mem_allBoolLists d ev).mp hevMem
      have hevLt : bitsToNat ev < 2 ^ d := by rw [← hevLen]; exact bitsToNat_lt ev
      have hcode := makeG0Nat_prefix_bits d (bitsToNat ev) hevLt
      have hnb := natToBits_bitsToNat ev; rw [hevLen] at hnb
      rw [hnb, heq] at hcode
      have hbw : bitsToNat w = makeG0Nat (5 + d) (bitsToNat ev) >>> (2 * d) := by
        have := congrArg bitsToNat hcode.2
        rw [hbits10 _ hcode.1] at this
        exact this.symm
      have hblt : bitsToNat w < 512 := by rw [hbw]; exact hcode.1
      rw [List.mem_filter, List.mem_range]
      refine ⟨hblt, ?_⟩
      exact (hmem_range (bitsToNat w) hblt).mpr (by
        rw [show 10 = w.length from hwLen.symm, natToBits_bitsToNat]; exact hw)
    rw [← List.length_map bitsToNat]
    exact List.Nodup.length_le_of_subset hmap_nodup hsub
  omega

private def popcountRange (m start : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (if m.testBit (start + n) then 1 else 0) + popcountRange m start n

private theorem popcountBits_eq_sum8 (m : Nat) :
    popcountBits 512 m =
      popcountRange m 0 64 + popcountRange m 64 64 +
      popcountRange m 128 64 + popcountRange m 192 64 +
      popcountRange m 256 64 + popcountRange m 320 64 +
      popcountRange m 384 64 + popcountRange m 448 64 := by
  have hadd : ∀ (a b s : Nat),
      popcountRange m s (a + b) = popcountRange m s a + popcountRange m (s + a) b := by
    intro a b s; induction b with
    | zero => simp [popcountRange]
    | succ b ih =>
      rw [Nat.add_succ, popcountRange, ih, popcountRange,
          show s + (a + b) = s + a + b by omega]; omega
  have hzero : ∀ n : Nat, popcountBits n m = popcountRange m 0 n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [popcountBits, popcountRange, ih]
  rw [hzero 512, show (512 : Nat) = 64 + 448 by rfl, hadd 64 448 0,
      show (448 : Nat) = 64 + 384 by rfl, hadd 64 384 (0 + 64),
      show (384 : Nat) = 64 + 320 by rfl, hadd 64 320 (0 + 64 + 64),
      show (320 : Nat) = 64 + 256 by rfl, hadd 64 256 (0 + 64 + 64 + 64),
      show (256 : Nat) = 64 + 192 by rfl, hadd 64 192 (0 + 64 + 64 + 64 + 64),
      show (192 : Nat) = 64 + 128 by rfl, hadd 64 128 (0 + 64 + 64 + 64 + 64 + 64),
      show (128 : Nat) = 64 + 64 by rfl, hadd 64 64 (0 + 64 + 64 + 64 + 64 + 64 + 64)]
  simp only [Nat.reduceAdd, Nat.add_assoc]

private def mask7Hex : Nat :=
  0x33003300000000003300130000000000000000000000000000000000000000003200130000000000310033
private def mask8Hex : Nat :=
  0x12003000000000003300330000000000000000000000000000000000000000003300330000000000210033

private theorem mask7_eq_hex :
    (rangeMask5 7 32 0 ||| rangeMask5 7 32 32 ||| rangeMask5 7 32 64 ||| rangeMask5 7 32 96) =
      mask7Hex := by
  decide

private theorem mask8_eq_hex :
    (rangeMask5 8 32 0 ||| rangeMask5 8 32 32 ||| rangeMask5 8 32 64 ||| rangeMask5 8 32 96 |||
     rangeMask5 8 32 128 ||| rangeMask5 8 32 160 ||| rangeMask5 8 32 192 ||| rangeMask5 8 32 224) =
      mask8Hex := by
  decide

private theorem mask7_pop :
    popcountBits 512
      (rangeMask5 7 32 0 ||| rangeMask5 7 32 32 ||| rangeMask5 7 32 64 ||| rangeMask5 7 32 96) = 28 := by
  rw [mask7_eq_hex, popcountBits_eq_sum8]
  have p0 : popcountRange mask7Hex 0 64 = 7 := by decide
  have p1 : popcountRange mask7Hex 64 64 = 6 := by decide
  have p2 : popcountRange mask7Hex 128 64 = 0 := by decide
  have p3 : popcountRange mask7Hex 192 64 = 0 := by decide
  have p4 : popcountRange mask7Hex 256 64 = 7 := by decide
  have p5 : popcountRange mask7Hex 320 64 = 8 := by decide
  have p6 : popcountRange mask7Hex 384 64 = 0 := by decide
  have p7 : popcountRange mask7Hex 448 64 = 0 := by decide
  rw [p0, p1, p2, p3, p4, p5, p6, p7]

private theorem mask8_pop :
    popcountBits 512
      (rangeMask5 8 32 0 ||| rangeMask5 8 32 32 ||| rangeMask5 8 32 64 ||| rangeMask5 8 32 96 |||
       rangeMask5 8 32 128 ||| rangeMask5 8 32 160 ||| rangeMask5 8 32 192 ||| rangeMask5 8 32 224) = 26 := by
  rw [mask8_eq_hex, popcountBits_eq_sum8]
  have p0 : popcountRange mask8Hex 0 64 = 6 := by decide
  have p1 : popcountRange mask8Hex 64 64 = 8 := by decide
  have p2 : popcountRange mask8Hex 128 64 = 0 := by decide
  have p3 : popcountRange mask8Hex 192 64 = 0 := by decide
  have p4 : popcountRange mask8Hex 256 64 = 8 := by decide
  have p5 : popcountRange mask8Hex 320 64 = 4 := by decide
  have p6 : popcountRange mask8Hex 384 64 = 0 := by decide
  have p7 : popcountRange mask8Hex 448 64 = 0 := by decide
  rw [p0, p1, p2, p3, p4, p5, p6, p7]

/-- Fixed-length even-zero clearing image size is not monotone in the suffix half-length `d`:
at prefix half-length `r = 5`, 28 prefixes are cleared by exact length-14 `InG0` suffixes,
whereas only 26 are cleared by exact length-16 `InG0` suffixes. -/
theorem fixed_suffix_image_not_monotone :
    (fixedClearingImage 5 7).length = 28 ∧
    (fixedClearingImage 5 8).length = 26 ∧
    (fixedClearingImage 5 8).length < (fixedClearingImage 5 7).length := by
  have h7 : (fixedClearingImage 5 7).length = 28 := by
    let m7 := rangeMask5 7 32 0 ||| rangeMask5 7 32 32 ||| rangeMask5 7 32 64 ||| rangeMask5 7 32 96
    rw [length_fixedClearingImage_5 7 m7 (fun L => by
      simp only [m7, Nat.testBit_or, Bool.or_eq_true, testBit_rangeMask5]
      constructor
      · rintro ((((⟨j, hj, h⟩ | ⟨j, hj, h⟩) | ⟨j, hj, h⟩) | ⟨j, hj, h⟩))
        · exact ⟨0 + j, by omega, h⟩
        · exact ⟨32 + j, by omega, h⟩
        · exact ⟨64 + j, by omega, h⟩
        · exact ⟨96 + j, by omega, h⟩
      · rintro ⟨ev, hev, h⟩
        by_cases h1 : ev < 32
        · left; left; left; exact ⟨ev, h1, by simpa using h⟩
        · by_cases h2 : ev < 64
          · left; left; right; exact ⟨ev - 32, by omega, by rwa [show 32 + (ev - 32) = ev by omega]⟩
          · by_cases h3 : ev < 96
            · left; right; exact ⟨ev - 64, by omega, by rwa [show 64 + (ev - 64) = ev by omega]⟩
            · right; exact ⟨ev - 96, by omega, by rwa [show 96 + (ev - 96) = ev by omega]⟩)]
    exact mask7_pop
  have h8 : (fixedClearingImage 5 8).length = 26 := by
    let m8 := rangeMask5 8 32 0 ||| rangeMask5 8 32 32 ||| rangeMask5 8 32 64 ||| rangeMask5 8 32 96 |||
              rangeMask5 8 32 128 ||| rangeMask5 8 32 160 ||| rangeMask5 8 32 192 ||| rangeMask5 8 32 224
    rw [length_fixedClearingImage_5 8 m8 (fun L => by
      simp only [m8, Nat.testBit_or, Bool.or_eq_true, testBit_rangeMask5]
      constructor
      · rintro ((((((((⟨j, hj, h⟩ | ⟨j, hj, h⟩) | ⟨j, hj, h⟩) | ⟨j, hj, h⟩) | ⟨j, hj, h⟩) |
                 ⟨j, hj, h⟩) | ⟨j, hj, h⟩) | ⟨j, hj, h⟩))
        · exact ⟨0 + j, by omega, h⟩
        · exact ⟨32 + j, by omega, h⟩
        · exact ⟨64 + j, by omega, h⟩
        · exact ⟨96 + j, by omega, h⟩
        · exact ⟨128 + j, by omega, h⟩
        · exact ⟨160 + j, by omega, h⟩
        · exact ⟨192 + j, by omega, h⟩
        · exact ⟨224 + j, by omega, h⟩
      · rintro ⟨ev, hev, h⟩
        by_cases h1 : ev < 32
        · left; left; left; left; left; left; left; exact ⟨ev, h1, by simpa using h⟩
        · by_cases h2 : ev < 64
          · left; left; left; left; left; left; right
            exact ⟨ev - 32, by omega, by rwa [show 32 + (ev - 32) = ev by omega]⟩
          · by_cases h3 : ev < 96
            · left; left; left; left; left; right
              exact ⟨ev - 64, by omega, by rwa [show 64 + (ev - 64) = ev by omega]⟩
            · by_cases h4 : ev < 128
              · left; left; left; left; right
                exact ⟨ev - 96, by omega, by rwa [show 96 + (ev - 96) = ev by omega]⟩
              · by_cases h5 : ev < 160
                · left; left; left; right
                  exact ⟨ev - 128, by omega, by rwa [show 128 + (ev - 128) = ev by omega]⟩
                · by_cases h6 : ev < 192
                  · left; left; right
                    exact ⟨ev - 160, by omega, by rwa [show 160 + (ev - 160) = ev by omega]⟩
                  · by_cases h7' : ev < 224
                    · left; right
                      exact ⟨ev - 192, by omega, by rwa [show 192 + (ev - 192) = ev by omega]⟩
                    · right
                      exact ⟨ev - 224, by omega, by rwa [show 224 + (ev - 224) = ev by omega]⟩)]
    exact mask8_pop
  exact ⟨h7, h8, by omega⟩

/-! ## 4. Infinite Weight-2 OR-Absorption Collision Family -/

/-- Repeat a Boolean block `m` times. -/
private def repeatBlock (blk : List Bool) : Nat → List Bool
  | 0 => []
  | m + 1 => blk ++ repeatBlock blk m

/-- First weight-2 even-bit vector of length `6 * k + 5`: `true` at east indices `0` and
`6 * k + 4`. -/
def orAbsEv1 (k : Nat) : List Bool :=
  true :: List.replicate (6 * k + 3) false ++ [true]

/-- Second weight-2 even-bit vector of length `6 * k + 5`: `true` at east indices `4` and
`6 * k + 4` (for `k ≥ 1`). -/
def orAbsEv2 (k : Nat) : List Bool :=
  true :: List.replicate (6 * (k - 1) + 5) false ++ [true] ++ List.replicate 4 false

private theorem length_repeatBlock (blk : List Bool) :
    ∀ m : Nat, (repeatBlock blk m).length = m * blk.length
  | 0 => by simp [repeatBlock]
  | m + 1 => by
    simp only [repeatBlock, List.length_append, length_repeatBlock blk m, Nat.succ_mul]
    omega

private theorem stepRow_rep_false_append (u : List Bool) :
    ∀ m : Nat, 2 ≤ m →
      stepRow (List.replicate m false ++ u) = List.replicate (m - 2) false ++ stepRow (false :: false :: u)
  | 0, hm => by omega
  | 1, hm => by omega
  | 2, _ => rfl
  | m + 3, _ => by
    have ih := stepRow_rep_false_append u (m + 2) (by omega)
    rw [show m + 3 = (m + 2) + 1 by omega, List.replicate_succ, List.cons_append]
    change rule false false false :: stepRow (false :: (List.replicate (m + 1) false ++ u)) = _
    rw [show rule false false false = false from rfl]
    rw [show false :: (List.replicate (m + 1) false ++ u) = List.replicate (m + 2) false ++ u by
      simp only [List.replicate_succ, List.cons_append]]
    rw [ih, show m + 2 + 1 - 2 = (m + 2 - 2) + 1 by omega, List.replicate_succ, List.cons_append]

private theorem stepRow_sol1 : ∀ m : Nat,
    stepRow (List.replicate (m + 2) false ++ [true, true, false]) =
      List.replicate m false ++ [true, true, false]
  | 0 => rfl
  | m + 1 => by
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, List.replicate_succ, List.cons_append]
    change rule false false false :: stepRow (List.replicate (m + 2) false ++ [true, true, false]) = _
    rw [show rule false false false = false from rfl, stepRow_sol1 m, List.replicate_succ,
        List.cons_append]

private theorem apex_sol1 : ∀ n : Nat,
    apex (List.replicate (2 * n + 2) false ++ [true, true, false]) = false
  | 0 => rfl
  | n + 1 => by
    rw [apex_eq_topCell_eq (n + 3) _ (by simp; omega)]
    change topCell (n + 2) (stepRow (List.replicate (2 * n + 4) false ++ [true, true, false])) = false
    rw [show 2 * n + 4 = (2 * n + 2) + 2 by omega, stepRow_sol1]
    rw [← apex_eq_topCell_eq (n + 2) _ (by simp; omega)]
    exact apex_sol1 n

private theorem makeG0_rep_false_tail : ∀ m : Nat,
    makeG0 (List.replicate (m + 1) false ++ [true]) =
      List.replicate (2 * m) false ++ [false, true, true, false]
  | 0 => rfl
  | m + 1 => by
    rw [List.replicate_succ, List.cons_append, makeG0, makeG0_rep_false_tail m]
    have hzero : apex (false :: (List.replicate (2 * m) false ++ [false, true, true, false])) = false := by
      have hz : List.replicate (2 * m) false ++ [false] = List.replicate (2 * m + 1) false := by
        rw [show [false] = List.replicate 1 false from rfl, List.replicate_append_replicate]
      have hcat : false :: (List.replicate (2 * m) false ++ [false, true, true, false]) =
          List.replicate (2 * m + 2) false ++ [true, true, false] := by
        calc false :: (List.replicate (2 * m) false ++ [false, true, true, false])
            = false :: ((List.replicate (2 * m) false ++ [false]) ++ [true, true, false]) := by
                simp [List.append_assoc]
          _ = false :: (List.replicate (2 * m + 1) false ++ [true, true, false]) := by rw [hz]
          _ = List.replicate (2 * m + 2) false ++ [true, true, false] := by
                simp only [show 2 * m + 2 = (2 * m + 1) + 1 by omega, List.replicate_succ,
                  List.cons_append]
      rw [hcat]; exact apex_sol1 m
    rw [hzero, show 2 * (m + 1) = 2 * m + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]
    rfl

private theorem makeG0_orAbsEv1 (k : Nat) :
    makeG0 (orAbsEv1 k) =
      [true, false] ++ List.replicate (12 * k + 4) false ++ [false, true, true, false] := by
  unfold orAbsEv1
  rw [show 6 * k + 3 = (6 * k + 2) + 1 by omega, List.cons_append, makeG0,
      makeG0_rep_false_tail (6 * k + 2)]
  have hzero : apex (false :: (List.replicate (2 * (6 * k + 2)) false ++ [false, true, true, false])) = false := by
    have h1 : List.replicate (2 * (6 * k + 2)) false ++ [false] =
        List.replicate (2 * (6 * k + 2) + 1) false := by
      rw [show [false] = List.replicate 1 false from rfl, List.replicate_append_replicate]
    have hcat : false :: (List.replicate (2 * (6 * k + 2)) false ++ [false, true, true, false]) =
        List.replicate (2 * (6 * k + 2) + 2) false ++ [true, true, false] := by
      calc false :: (List.replicate (2 * (6 * k + 2)) false ++ [false, true, true, false])
          = false :: ((List.replicate (2 * (6 * k + 2)) false ++ [false]) ++ [true, true, false]) := by
              simp [List.append_assoc]
        _ = false :: (List.replicate (2 * (6 * k + 2) + 1) false ++ [true, true, false]) := by rw [h1]
        _ = List.replicate (2 * (6 * k + 2) + 2) false ++ [true, true, false] := by
              simp only [show 2 * (6 * k + 2) + 2 = (2 * (6 * k + 2) + 1) + 1 by omega,
                List.replicate_succ, List.cons_append]
    rw [hcat]; exact apex_sol1 (6 * k + 2)
  rw [hzero, show 2 * (6 * k + 2) = 12 * k + 4 by omega]
  rfl

private theorem stepRow_append_split : ∀ (p : List Bool) (a b : Bool) (rest : List Bool),
    stepRow (p ++ a :: b :: rest) = stepRow (p ++ [a, b]) ++ stepRow (a :: b :: rest)
  | [], _, _, _ => rfl
  | [_], _, _, _ => rfl
  | x :: y :: zs, a, b, rest => by
    have ih := stepRow_append_split (y :: zs) a b rest
    cases zs with
    | nil =>
      change rule x y a :: stepRow (y :: a :: b :: rest) =
        rule x y a :: (stepRow [y, a, b] ++ stepRow (a :: b :: rest))
      exact congrArg (List.cons _) ih
    | cons z zs' =>
      change rule x y z :: stepRow (y :: z :: (zs' ++ a :: b :: rest)) =
        rule x y z :: (stepRow (y :: z :: (zs' ++ [a, b])) ++ stepRow (a :: b :: rest))
      exact congrArg (List.cons _) ih

private theorem stepRow_or_absorb_left (q : List Bool) (b1 b2 : Bool) :
    stepRow (q ++ [true, b1]) = stepRow (q ++ [true, b2]) := by
  induction q with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil =>
      change [rule x true b1] = [rule x true b2]
      cases x <;> cases b1 <;> cases b2 <;> rfl
    | cons y ys =>
      cases ys with
      | nil =>
        change rule x y true :: stepRow [y, true, b1] = rule x y true :: stepRow [y, true, b2]
        exact congrArg (List.cons _) ih
      | cons z zs =>
        change rule x y z :: stepRow (y :: z :: (zs ++ [true, b1])) =
          rule x y z :: stepRow (y :: z :: (zs ++ [true, b2]))
        exact congrArg (List.cons _) ih

private theorem stepsRow_four_append_tail (p : List Bool) (a b : Bool) (u : List Bool)
    (hu : 8 ≤ u.length) :
    stepsRow 4 (p ++ (a :: b :: u)) =
      stepsRow 4 (p ++ (a :: b :: u).take 8) ++ stepsRow 4 (a :: b :: u) := by
  have hsplit : ∀ (t : Nat) (p0 u0 : List Bool), t ≤ 4 →
      (∀ s < t, 2 ≤ (stepsRow s u0).length) →
      stepsRow t (p0 ++ u0) = stepsRow t (p0 ++ u0.take (2 * t)) ++ stepsRow t u0 := by
    intro t; induction t with
    | zero => intro p0 u0 _ _; simp [stepsRow]
    | succ t ih =>
      intro p0 u0 ht hlen
      have h0len : 2 ≤ u0.length := hlen 0 (by omega)
      cases u0 with
      | nil => simp at h0len
      | cons x rs =>
        cases rs with
        | nil => simp at h0len
        | cons y rest =>
          have htake : (x :: y :: rest).take (2 * (t + 1)) = x :: y :: rest.take (2 * t) := by
            rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega]; rfl
          have ht_take : stepRow ((x :: y :: rest).take (2 * (t + 1))) =
              (stepRow (x :: y :: rest)).take (2 * t) := by
            rw [htake]
            have haux : ∀ (k : Nat) (x' y' : Bool) (zs : List Bool),
                stepRow (x' :: y' :: zs.take k) = (stepRow (x' :: y' :: zs)).take k := by
              intro k; induction k with
              | zero => intro _ _ _; simp [stepRow]
              | succ k ihk =>
                intro x' y' zs
                cases zs with
                | nil => simp [stepRow]
                | cons z zs' =>
                  simp only [List.take_succ_cons, stepRow]
                  exact congrArg (List.cons _) (ihk y' z zs')
            exact haux (2 * t) x y rest
          change stepsRow t (stepRow (p0 ++ x :: y :: rest)) =
            stepsRow t (stepRow (p0 ++ (x :: y :: rest).take (2 * (t + 1)))) ++
              stepsRow t (stepRow (x :: y :: rest))
          rw [stepRow_append_split p0 x y rest,
              show p0 ++ (x :: y :: rest).take (2 * (t + 1)) = p0 ++ x :: y :: rest.take (2 * t) by
                rw [htake],
              stepRow_append_split p0 x y (rest.take (2 * t)),
              show x :: y :: rest.take (2 * t) = (x :: y :: rest).take (2 * (t + 1)) by
                rw [htake],
              ht_take]
          exact ih (stepRow (p0 ++ [x, y])) (stepRow (x :: y :: rest)) (by omega)
            (fun s hs => hlen (s + 1) (by omega))
  exact hsplit 4 p (a :: b :: u) (Nat.le_refl _) (fun s hs => by
    rw [length_stepsRow]; simp; omega)

private theorem stepsRow_four_sol1_tail (m : Nat) :
    stepsRow 4 (List.replicate (m + 8) false ++ [true, true, false]) =
      List.replicate m false ++ [true, true, false] := by
  change stepsRow 3 (stepRow (List.replicate ((m + 6) + 2) false ++ [true, true, false])) = _
  rw [stepRow_sol1 (m + 6)]
  change stepsRow 2 (stepRow (List.replicate ((m + 4) + 2) false ++ [true, true, false])) = _
  rw [stepRow_sol1 (m + 4)]
  change stepRow (stepRow (List.replicate ((m + 2) + 2) false ++ [true, true, false])) = _
  rw [stepRow_sol1 (m + 2), stepRow_sol1 m]

private theorem stepsRow_four_eq_topCell (w : List Bool) (t : Nat) (hw : w.length = 2 * (t + 4) + 1) :
    apex w = apex (stepsRow 4 w) := by
  unfold apex
  rw [show w.length / 2 = t + 4 by omega]
  have hlen : (stepsRow 4 w).length = 2 * t + 1 := by rw [length_stepsRow, hw]; omega
  rw [show (stepsRow 4 w).length / 2 = t by omega]
  change topCell (t + 4) w = topCell t (stepRow (stepRow (stepRow (stepRow w))))
  rfl

private theorem stepsRow_four_drop : ∀ (t : Nat) (w : List Bool) (d : Nat),
    (stepsRow t w).drop d = stepsRow t (w.drop d)
  | 0, _, _ => rfl
  | t + 1, w, d => by
    have hstep : ∀ (u : List Bool) (k : Nat), (stepRow u).drop k = stepRow (u.drop k) := by
      intro u; induction u with
      | nil => intro k; simp [stepRow]
      | cons a rest ih =>
        intro k
        cases k with
        | zero => rfl
        | succ k' =>
          cases rest with
          | nil => simp [stepRow]
          | cons b rest' =>
            cases rest' with
            | nil => cases k' <;> simp [stepRow]
            | cons c rest'' =>
              simp only [stepRow, List.drop_succ_cons]
              exact ih k'
    change (stepsRow t (stepRow w)).drop d = stepsRow t (stepRow (w.drop d))
    rw [stepsRow_four_drop t (stepRow w) d, hstep]

private theorem stepsRow_four_rep_false_append (u : List Bool) (m : Nat) :
    stepsRow 4 (List.replicate (m + 8) false ++ u) =
      List.replicate m false ++ stepsRow 4 (List.replicate 8 false ++ u) := by
  have hlead : ∀ (t : Nat) (v : List Bool) (k : Nat), 2 * t ≤ k →
      stepsRow t (List.replicate k false ++ v) =
        List.replicate (k - 2 * t) false ++ stepsRow t (List.replicate (2 * t) false ++ v) := by
    intro t; induction t with
    | zero => intro v k _; simp [stepsRow]
    | succ t ih =>
      intro v k hk
      change stepsRow t (stepRow (List.replicate k false ++ v)) =
        List.replicate (k - 2 * (t + 1)) false ++
          stepsRow t (stepRow (List.replicate (2 * (t + 1)) false ++ v))
      rw [stepRow_rep_false_append v k (by omega)]
      have heq_rhs : stepRow (List.replicate (2 * (t + 1)) false ++ v) =
          List.replicate (2 * t) false ++ stepRow (false :: false :: v) := by
        simpa [show 2 * (t + 1) - 2 = 2 * t by omega] using
          stepRow_rep_false_append v (2 * (t + 1)) (by omega)
      rw [heq_rhs]
      simpa [show k - 2 - 2 * t = k - 2 * (t + 1) by omega] using
        ih (stepRow (false :: false :: v)) (k - 2) (by omega)
  simpa [show m + 8 - 2 * 4 = m by omega] using hlead 4 u (m + 8) (by omega)

private def g2Block : List Bool := [false, true, false, true, false, false]
private def g2Row1Blk : List Bool := [true, false, true, true, false, true]
private def g2Row2Blk : List Bool := [false, true, false, false, true, false]
private def g2Tail : List Bool := [false, true, true, false] ++ List.replicate 8 false

private theorem stepRow_g2_row1 : ∀ n : Nat,
    stepRow (repeatBlock g2Block (n + 1) ++ g2Tail) =
      repeatBlock g2Row1Blk (n + 1) ++ [true, false, true] ++ List.replicate 7 false
  | 0 => by decide
  | n + 1 => by
    have hsplit : repeatBlock g2Block (n + 2) ++ g2Tail =
        g2Block ++ false :: true ::
          ([false, true, false, false] ++ repeatBlock g2Block n ++ g2Tail) := by
      simp [repeatBlock, g2Block]
    rw [hsplit, stepRow_append_split g2Block false true]
    have hhead : stepRow (g2Block ++ [false, true]) = g2Row1Blk := by decide
    rw [hhead]
    have htail : false :: true :: ([false, true, false, false] ++ repeatBlock g2Block n ++ g2Tail) =
        repeatBlock g2Block (n + 1) ++ g2Tail := by
      simp [repeatBlock, g2Block]
    rw [htail, stepRow_g2_row1 n]
    simp [repeatBlock, List.append_assoc]

private theorem stepRow_g2_row2 : ∀ n : Nat,
    stepRow (repeatBlock g2Row1Blk (n + 1) ++ [true, false, true] ++ List.replicate 7 false) =
      repeatBlock g2Row2Blk (n + 1) ++ [false, true, true] ++ List.replicate 5 false
  | 0 => by decide
  | n + 1 => by
    have hsplit : repeatBlock g2Row1Blk (n + 2) ++ [true, false, true] ++ List.replicate 7 false =
        g2Row1Blk ++ true :: false ::
          ([true, true, false, true] ++ repeatBlock g2Row1Blk n ++ [true, false, true] ++
            List.replicate 7 false) := by
      simp [repeatBlock, g2Row1Blk, List.append_assoc]
    rw [hsplit, stepRow_append_split g2Row1Blk true false]
    have hhead : stepRow (g2Row1Blk ++ [true, false]) = g2Row2Blk := by decide
    rw [hhead]
    have htail : true :: false ::
          ([true, true, false, true] ++ repeatBlock g2Row1Blk n ++ [true, false, true] ++
            List.replicate 7 false) =
        repeatBlock g2Row1Blk (n + 1) ++ [true, false, true] ++ List.replicate 7 false := by
      simp [repeatBlock, g2Row1Blk, List.append_assoc]
    rw [htail, stepRow_g2_row2 n]
    simp [repeatBlock, List.append_assoc]

private theorem stepRow_g2_row3 : ∀ n : Nat,
    stepRow (repeatBlock g2Row2Blk (n + 1) ++ [false, true, true] ++ List.replicate 5 false) =
      List.replicate (6 * (n + 1)) true ++ [true, false, true] ++ List.replicate 3 false
  | 0 => by decide
  | n + 1 => by
    have hsplit : repeatBlock g2Row2Blk (n + 2) ++ [false, true, true] ++ List.replicate 5 false =
        g2Row2Blk ++ false :: true ::
          ([false, false, true, false] ++ repeatBlock g2Row2Blk n ++ [false, true, true] ++
            List.replicate 5 false) := by
      simp [repeatBlock, g2Row2Blk, List.append_assoc]
    rw [hsplit, stepRow_append_split g2Row2Blk false true]
    have hhead : stepRow (g2Row2Blk ++ [false, true]) = List.replicate 6 true := by decide
    rw [hhead]
    have htail : false :: true ::
          ([false, false, true, false] ++ repeatBlock g2Row2Blk n ++ [false, true, true] ++
            List.replicate 5 false) =
        repeatBlock g2Row2Blk (n + 1) ++ [false, true, true] ++ List.replicate 5 false := by
      simp [repeatBlock, g2Row2Blk, List.append_assoc]
    rw [htail, stepRow_g2_row3 n]
    simp only [show 6 * (n + 2) = 6 + 6 * (n + 1) by omega, ← List.replicate_append_replicate,
      List.append_assoc]

private theorem stepRow_g2_row4 : ∀ m : Nat,
    stepRow (List.replicate m true ++ [true, false, true] ++ List.replicate 3 false) =
      List.replicate m false ++ [false, true, true, false]
  | 0 => by decide
  | 1 => by decide
  | m + 2 => by
    have hrep : ∀ k : Nat, List.replicate k true ++ [true] = true :: List.replicate k true := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [List.replicate_succ, List.cons_append, ih]
    have hprev := stepRow_g2_row4 (m + 1)
    have hrew : List.replicate (m + 2) true ++ [true, false, true] ++ List.replicate 3 false =
        true :: true :: true :: (List.replicate m true ++ [false, true] ++ List.replicate 3 false) := by
      calc List.replicate (m + 2) true ++ [true, false, true] ++ List.replicate 3 false
          = true :: true :: ((List.replicate m true ++ [true]) ++ [false, true] ++ List.replicate 3 false) := by
              simp [List.replicate_succ, List.append_assoc]
        _ = true :: true :: true :: (List.replicate m true ++ [false, true] ++ List.replicate 3 false) := by
              rw [hrep m]; simp [List.append_assoc]
    rw [hrew]
    change false :: stepRow (true :: true :: (List.replicate m true ++ [false, true] ++ List.replicate 3 false)) = _
    have hrew2 : true :: true :: (List.replicate m true ++ [false, true] ++ List.replicate 3 false) =
        List.replicate (m + 1) true ++ [true, false, true] ++ List.replicate 3 false := by
      calc true :: true :: (List.replicate m true ++ [false, true] ++ List.replicate 3 false)
          = true :: ((true :: List.replicate m true) ++ [false, true] ++ List.replicate 3 false) := by
              simp [List.append_assoc]
        _ = true :: ((List.replicate m true ++ [true]) ++ [false, true] ++ List.replicate 3 false) := by
              rw [hrep m]
        _ = List.replicate (m + 1) true ++ [true, false, true] ++ List.replicate 3 false := by
              simp [List.replicate_succ, List.append_assoc]
    rw [hrew2, hprev]
    simp only [List.replicate_succ, List.cons_append]

private theorem stepsRow_four_g2_tail (n : Nat) :
    stepsRow 4 (repeatBlock g2Block (n + 1) ++ g2Tail) =
      List.replicate (6 * (n + 1)) false ++ [false, true, true, false] := by
  change stepsRow 3 (stepRow (repeatBlock g2Block (n + 1) ++ g2Tail)) = _
  rw [stepRow_g2_row1 n]
  change stepsRow 2 (stepRow (repeatBlock g2Row1Blk (n + 1) ++ [true, false, true] ++
    List.replicate 7 false)) = _
  rw [stepRow_g2_row2 n]
  change stepRow (stepRow (repeatBlock g2Row2Blk (n + 1) ++ [false, true, true] ++
    List.replicate 5 false)) = _
  rw [stepRow_g2_row3 n, stepRow_g2_row4 (6 * (n + 1))]

private theorem stepsRow_four_pref_g2 (p : List Bool) (n : Nat) :
    stepsRow 4 (p ++ repeatBlock g2Block (n + 1) ++ g2Tail) =
      stepsRow 4 (p ++ [false, true, false, true, false, false, false, true]) ++
        List.replicate (6 * (n + 1)) false ++ [false, true, true, false] := by
  have hsplit : repeatBlock g2Block (n + 1) ++ g2Tail =
      false :: true :: ([false, true, false, false] ++ repeatBlock g2Block n ++ g2Tail) := by
    simp [repeatBlock, g2Block]
  have hlen : 8 ≤ ([false, true, false, false] ++ repeatBlock g2Block n ++ g2Tail).length := by
    simp [g2Tail]
  have htake : (false :: true :: ([false, true, false, false] ++ repeatBlock g2Block n ++ g2Tail)).take 8 =
      [false, true, false, true, false, false, false, true] := by
    cases n with
    | zero => decide
    | succ n' => simp [repeatBlock, g2Block]
  rw [List.append_assoc, hsplit, stepsRow_four_append_tail p false true _ hlen, htake, ← hsplit,
      stepsRow_four_g2_tail n]
  simp [List.append_assoc]

private theorem g2_hb1 (m : Nat) :
    apex (false :: ([false, false] ++ repeatBlock g2Block m ++ g2Tail)) = true := by
  cases m with
  | zero => decide
  | succ n' =>
    have hlen : (false :: ([false, false] ++ repeatBlock g2Block (n' + 1) ++ g2Tail)).length =
        2 * (3 * n' + 6 + 4) + 1 := by
      simp [length_repeatBlock, g2Block, g2Tail]; omega
    rw [stepsRow_four_eq_topCell _ (3 * n' + 6) hlen]
    have heq := stepsRow_four_pref_g2 [false, false, false] n'
    have hhead : stepsRow 4 ([false, false, false] ++
        [false, true, false, true, false, false, false, true]) = [true, false, false] := by decide
    rw [hhead] at heq
    have hstep : apex ([true, false, false] ++ List.replicate (6 * (n' + 1)) false ++
        [false, true, true, false]) = true := by
      have hz : [false, false] ++ List.replicate (6 * (n' + 1)) false ++ [false] =
          List.replicate (6 * (n' + 1) + 3) false := by
        rw [show [false, false] = List.replicate 2 false from rfl,
            show [false] = List.replicate 1 false from rfl,
            List.replicate_append_replicate, List.replicate_append_replicate]
        congr 1; omega
      have hcat : [true, false, false] ++ List.replicate (6 * (n' + 1)) false ++
            [false, true, true, false] =
          true :: (List.replicate (6 * (n' + 1) + 3) false ++ [true, true, false]) := by
        calc [true, false, false] ++ List.replicate (6 * (n' + 1)) false ++ [false, true, true, false]
            = true :: (([false, false] ++ List.replicate (6 * (n' + 1)) false ++ [false]) ++
                [true, true, false]) := by simp [List.append_assoc]
          _ = true :: (List.replicate (6 * (n' + 1) + 3) false ++ [true, true, false]) := by rw [hz]
      have hsol := apex_sol1 (3 * n' + 4)
      rw [show 2 * (3 * n' + 4) + 2 = 6 * (n' + 1) + 4 by omega] at hsol
      have hflip := apex_flip_head false
        (List.replicate (6 * (n' + 1) + 3) false ++ [true, true, false]) (by simp; omega)
      change apex (true :: (List.replicate (6 * (n' + 1) + 3) false ++ [true, true, false])) =
        !apex (false :: (List.replicate (6 * (n' + 1) + 3) false ++ [true, true, false])) at hflip
      have hcat0 : false :: (List.replicate (6 * (n' + 1) + 3) false ++ [true, true, false]) =
          List.replicate (6 * (n' + 1) + 4) false ++ [true, true, false] := by
        simp only [show 6 * (n' + 1) + 4 = (6 * (n' + 1) + 3) + 1 by omega,
          List.replicate_succ, List.cons_append]
      rw [hcat0, hsol] at hflip
      rw [hcat, hflip]; rfl
    simpa [List.append_assoc] using (by rw [heq]; exact hstep :
      apex (stepsRow 4 ([false, false, false] ++ repeatBlock g2Block (n' + 1) ++ g2Tail)) = true)

private theorem g2_hb2 (m : Nat) :
    apex (false :: (false :: true :: ([false, false] ++ repeatBlock g2Block m ++ g2Tail))) = true := by
  cases m with
  | zero => decide
  | succ n' =>
    have hlen : (false :: false :: true :: ([false, false] ++ repeatBlock g2Block (n' + 1) ++ g2Tail)).length =
        2 * (3 * n' + 7 + 4) + 1 := by
      simp [length_repeatBlock, g2Block, g2Tail]; omega
    rw [stepsRow_four_eq_topCell _ (3 * n' + 7) hlen]
    have heq := stepsRow_four_pref_g2 [false, false, true, false, false] n'
    have hhead : stepsRow 4 ([false, false, true, false, false] ++
        [false, true, false, true, false, false, false, true]) =
        [true, false, false, false, false] := by decide
    rw [hhead] at heq
    have hstep : apex ([true, false, false, false, false] ++ List.replicate (6 * (n' + 1)) false ++
        [false, true, true, false]) = true := by
      have hz : [false, false, false, false] ++ List.replicate (6 * (n' + 1)) false ++ [false] =
          List.replicate (6 * (n' + 1) + 5) false := by
        rw [show [false, false, false, false] = List.replicate 4 false from rfl,
            show [false] = List.replicate 1 false from rfl,
            List.replicate_append_replicate, List.replicate_append_replicate]
        congr 1; omega
      have hcat : [true, false, false, false, false] ++ List.replicate (6 * (n' + 1)) false ++
            [false, true, true, false] =
          true :: (List.replicate (6 * (n' + 1) + 5) false ++ [true, true, false]) := by
        calc [true, false, false, false, false] ++ List.replicate (6 * (n' + 1)) false ++
                [false, true, true, false]
            = true :: (([false, false, false, false] ++ List.replicate (6 * (n' + 1)) false ++ [false]) ++
                [true, true, false]) := by simp [List.append_assoc]
          _ = true :: (List.replicate (6 * (n' + 1) + 5) false ++ [true, true, false]) := by rw [hz]
      have hsol := apex_sol1 (3 * n' + 5)
      rw [show 2 * (3 * n' + 5) + 2 = 6 * (n' + 1) + 6 by omega] at hsol
      have hflip := apex_flip_head false
        (List.replicate (6 * (n' + 1) + 5) false ++ [true, true, false]) (by simp; omega)
      change apex (true :: (List.replicate (6 * (n' + 1) + 5) false ++ [true, true, false])) =
        !apex (false :: (List.replicate (6 * (n' + 1) + 5) false ++ [true, true, false])) at hflip
      have hcat0 : false :: (List.replicate (6 * (n' + 1) + 5) false ++ [true, true, false]) =
          List.replicate (6 * (n' + 1) + 6) false ++ [true, true, false] := by
        simp only [show 6 * (n' + 1) + 6 = (6 * (n' + 1) + 5) + 1 by omega,
          List.replicate_succ, List.cons_append]
      rw [hcat0, hsol] at hflip
      rw [hcat, hflip]; rfl
    simpa [List.append_assoc] using (by rw [heq]; exact hstep :
      apex (stepsRow 4 ([false, false, true, false, false] ++ repeatBlock g2Block (n' + 1) ++ g2Tail)) = true)

private theorem g2_hb3 (m : Nat) :
    apex (false :: (false :: true :: false :: true ::
        ([false, false] ++ repeatBlock g2Block m ++ g2Tail))) = false := by
  cases m with
  | zero => decide
  | succ n' =>
    have hlen : (false :: false :: true :: false :: true ::
        ([false, false] ++ repeatBlock g2Block (n' + 1) ++ g2Tail)).length =
        2 * (3 * n' + 8 + 4) + 1 := by
      simp [length_repeatBlock, g2Block, g2Tail]; omega
    rw [stepsRow_four_eq_topCell _ (3 * n' + 8) hlen]
    have heq := stepsRow_four_pref_g2 [false, false, true, false, true, false, false] n'
    have hhead : stepsRow 4 ([false, false, true, false, true, false, false] ++
        [false, true, false, true, false, false, false, true]) =
        [false, false, false, false, false, false, false] := by decide
    rw [hhead] at heq
    have hstep : apex ([false, false, false, false, false, false, false] ++
        List.replicate (6 * (n' + 1)) false ++ [false, true, true, false]) = false := by
      have hz : [false, false, false, false, false, false, false] ++
            List.replicate (6 * (n' + 1)) false ++ [false] =
          List.replicate (2 * (3 * n' + 6) + 2) false := by
        rw [show [false, false, false, false, false, false, false] = List.replicate 7 false from rfl,
            show [false] = List.replicate 1 false from rfl,
            List.replicate_append_replicate, List.replicate_append_replicate]
        congr 1; omega
      have hcat : [false, false, false, false, false, false, false] ++
            List.replicate (6 * (n' + 1)) false ++ [false, true, true, false] =
          List.replicate (2 * (3 * n' + 6) + 2) false ++ [true, true, false] := by
        rw [← hz]; simp [List.append_assoc]
      rw [hcat]; exact apex_sol1 (3 * n' + 6)
    simpa [List.append_assoc] using (by rw [heq]; exact hstep :
      apex (stepsRow 4 ([false, false, true, false, true, false, false] ++
        repeatBlock g2Block (n' + 1) ++ g2Tail)) = false)

private theorem makeG0_orAbsEv2_core : ∀ n : Nat,
    makeG0 (List.replicate (3 * n + 2) false ++ [true] ++ List.replicate 4 false) =
      [false, false] ++ repeatBlock g2Block n ++ g2Tail
  | 0 => by decide
  | n + 1 => by
    have ih := makeG0_orAbsEv2_core n
    rw [show 3 * (n + 1) + 2 = (3 * n + 2) + 3 by omega]
    have hrep3 : List.replicate (3 * n + 2 + 3) false =
        false :: false :: false :: List.replicate (3 * n + 2) false := by
      rw [show 3 * n + 2 + 3 = ((3 * n + 2 + 1) + 1) + 1 by omega,
          List.replicate_succ, List.replicate_succ, List.replicate_succ]
    rw [hrep3]
    simp only [List.cons_append]
    rw [makeG0, makeG0, makeG0, ih]
    have h1 := g2_hb1 n
    have h2 := g2_hb2 n
    have h3 := g2_hb3 n
    simp only [List.cons_append, List.nil_append] at h1 h2 h3 ⊢
    rw [h1, h2, h3]
    simp [repeatBlock, g2Block]

private theorem makeG0_orAbsEv2 (k : Nat) (hk : 1 ≤ k) :
    makeG0 (orAbsEv2 k) =
      [true, true, false, false] ++ repeatBlock g2Block (2 * k - 1) ++ g2Tail := by
  unfold orAbsEv2
  have hrep : 6 * (k - 1) + 5 = 3 * (2 * k - 1) + 2 := by omega
  rw [hrep, List.cons_append, List.cons_append, makeG0, makeG0_orAbsEv2_core (2 * k - 1),
      g2_hb1 (2 * k - 1)]
  simp

private theorem stepsRow_four_seam_eq (p : List Bool) :
    stepsRow 4 (p ++ [false, true, false, false, false, false, false, false, false, false, false, false, false]) =
    stepsRow 4 (p ++ [false, true, true, false, false, false, true, false, true, false, false, false, true]) := by
  change stepsRow 3 (stepRow (p ++ false :: true ::
      [false, false, false, false, false, false, false, false, false, false, false])) =
    stepsRow 3 (stepRow (p ++ false :: true ::
      [true, false, false, false, true, false, true, false, false, false, true]))
  rw [stepRow_append_split p false true,
      stepRow_append_split p false true [true, false, false, false, true, false, true, false, false, false, true]]
  have ht1a : stepRow [false, true, false, false, false, false, false, false, false, false, false, false, false] =
      [true, true, false, false, false, false, false, false, false, false, false] := by decide
  have ht1b : stepRow [false, true, true, false, false, false, true, false, true, false, false, false, true] =
      [true, false, true, false, true, true, false, true, true, false, true] := by decide
  change stepsRow 3 (stepRow (p ++ [false, true]) ++
      stepRow [false, true, false, false, false, false, false, false, false, false, false, false, false]) =
    stepsRow 3 (stepRow (p ++ [false, true]) ++
      stepRow [false, true, true, false, false, false, true, false, true, false, false, false, true])
  rw [ht1a, ht1b]
  change stepsRow 2 (stepRow (stepRow (p ++ [false, true]) ++ true :: true ::
      [false, false, false, false, false, false, false, false, false])) =
    stepsRow 2 (stepRow (stepRow (p ++ [false, true]) ++ true :: false ::
      [true, false, true, true, false, true, true, false, true]))
  rw [stepRow_append_split _ true true, stepRow_append_split _ true false,
      stepRow_or_absorb_left (stepRow (p ++ [false, true])) true false]
  have ht2a : stepRow (true :: true ::
      [false, false, false, false, false, false, false, false, false]) =
      false :: true :: [false, false, false, false, false, false, false] := by decide
  have ht2b : stepRow (true :: false ::
      [true, false, true, true, false, true, true, false, true]) =
      false :: true :: [false, true, false, false, true, false, false] := by decide
  rw [ht2a, ht2b]
  let q := stepRow (stepRow (p ++ [false, true]) ++ [true, false])
  change stepRow (stepRow (q ++ false :: true ::
      [false, false, false, false, false, false, false])) =
    stepRow (stepRow (q ++ false :: true ::
      [false, true, false, false, true, false, false]))
  rw [stepRow_append_split q false true [false, false, false, false, false, false, false],
      stepRow_append_split q false true [false, true, false, false, true, false, false]]
  have ht3a : stepRow (false :: true ::
      [false, false, false, false, false, false, false]) =
      true :: true :: [false, false, false, false, false] := by decide
  have ht3b : stepRow (false :: true ::
      [false, true, false, false, true, false, false]) =
      true :: false :: [true, true, true, true, true] := by decide
  rw [ht3a, ht3b]
  let q2 := stepRow (q ++ [false, true])
  change stepRow (q2 ++ true :: true :: [false, false, false, false, false]) =
    stepRow (q2 ++ true :: false :: [true, true, true, true, true])
  rw [stepRow_append_split q2 true true [false, false, false, false, false],
      stepRow_append_split q2 true false [true, true, true, true, true],
      stepRow_or_absorb_left q2 true false]
  have ht4 : stepRow (true :: true :: [false, false, false, false, false]) =
      stepRow (true :: false :: [true, true, true, true, true]) := by decide
  rw [ht4]

private theorem stepsRow_four_orAbs_p (p : List Bool) (k : Nat) (hk : 1 ≤ k) :
    stepsRow 4 (p ++ [false] ++ makeG0 (orAbsEv1 k)) =
      stepsRow 4 (p ++ [false] ++ makeG0 (orAbsEv2 k)) := by
  rw [makeG0_orAbsEv1 k, makeG0_orAbsEv2 k hk]
  let n := 2 * k - 2
  have hm : 2 * k - 1 = n + 1 := by omega
  rw [hm]
  have h1 : stepsRow 4 (p ++ [false] ++
        ([true, false] ++ List.replicate (12 * k + 4) false ++ [false, true, true, false])) =
      stepsRow 4 (p ++ [false, true, false, false, false, false, false, false, false, false, false, false, false]) ++
        List.replicate (12 * k - 6) false ++ [false, true, true, false] := by
    have hrew : p ++ [false] ++ ([true, false] ++ List.replicate (12 * k + 4) false ++
          [false, true, true, false]) =
        (p ++ [false, true, false, false, false]) ++
          (false :: false :: (List.replicate (12 * k + 1) false ++ [true, true, false])) := by
      have hz : [false] ++ List.replicate (12 * k + 4) false ++ [false] =
          List.replicate (12 * k + 6) false := by
        rw [show [false] = List.replicate 1 false from rfl,
            List.replicate_append_replicate, List.replicate_append_replicate]
        congr 1; omega
      have hcat : [false, false, false] ++ (false :: false :: List.replicate (12 * k + 1) false) =
          List.replicate (12 * k + 6) false := by
        rw [show [false, false, false] = List.replicate 3 false from rfl,
            show false :: false :: List.replicate (12 * k + 1) false =
              List.replicate (12 * k + 3) false by
              simp only [show 12 * k + 3 = ((12 * k + 1) + 1) + 1 by omega,
                List.replicate_succ],
            List.replicate_append_replicate]
        congr 1; omega
      calc p ++ [false] ++ ([true, false] ++ List.replicate (12 * k + 4) false ++ [false, true, true, false])
          = (p ++ [false, true]) ++ ([false] ++ List.replicate (12 * k + 4) false ++ [false]) ++
              [true, true, false] := by simp [List.append_assoc]
        _ = (p ++ [false, true]) ++ ([false, false, false] ++
              (false :: false :: List.replicate (12 * k + 1) false)) ++ [true, true, false] := by
              rw [hz, ← hcat]
        _ = (p ++ [false, true, false, false, false]) ++
              (false :: false :: (List.replicate (12 * k + 1) false ++ [true, true, false])) := by
              simp [List.append_assoc]
    rw [hrew, stepsRow_four_append_tail _ false false _ (by simp; omega)]
    have htake : (false :: false :: (List.replicate (12 * k + 1) false ++ [true, true, false])).take 8 =
        List.replicate 8 false := by
      rw [show List.replicate (12 * k + 1) false =
          List.replicate 6 false ++ List.replicate (12 * k - 5) false by
        rw [List.replicate_append_replicate]; congr 1; omega]
      rfl
    rw [htake]
    have hsol := stepsRow_four_sol1_tail (12 * k - 5)
    rw [show (12 * k - 5) + 8 = ((12 * k + 1) + 1) + 1 by omega] at hsol
    rw [show false :: false :: (List.replicate (12 * k + 1) false ++ [true, true, false]) =
        List.replicate (((12 * k + 1) + 1) + 1) false ++ [true, true, false] by
      rw [List.replicate_succ, List.replicate_succ]; rfl, hsol]
    have htail : List.replicate (12 * k - 5) false ++ [true, true, false] =
        List.replicate (12 * k - 6) false ++ [false, true, true, false] := by
      rw [show List.replicate (12 * k - 5) false = List.replicate (12 * k - 6) false ++ [false] by
        rw [show [false] = List.replicate 1 false from rfl, List.replicate_append_replicate]
        congr 1; omega]
      simp [List.append_assoc]
    rw [htail]
    simp [List.append_assoc]
  have h2 : stepsRow 4 (p ++ [false] ++
        ([true, true, false, false] ++ repeatBlock g2Block (n + 1) ++ g2Tail)) =
      stepsRow 4 (p ++ [false, true, true, false, false, false, true, false, true, false, false, false, true]) ++
        List.replicate (12 * k - 6) false ++ [false, true, true, false] := by
    have h := stepsRow_four_pref_g2 (p ++ [false, true, true, false, false]) n
    have h6 : 6 * (n + 1) = 12 * k - 6 := by omega
    rw [h6] at h
    simpa [List.append_assoc] using h
  rw [h1, h2, stepsRow_four_seam_eq p]

private theorem apex_orAbs_zero_head : ∀ n : Nat,
    apex ([false, true, false] ++ List.replicate (4 * n + 1) false ++ [true, true, false]) = false
  | 0 => by decide
  | n + 1 => by
    have h2 : stepsRow 2 ([false, true, false] ++ List.replicate (4 * (n + 1) + 1) false ++
          [true, true, false]) =
        [false, true, false] ++ List.replicate (4 * n + 1) false ++ [true, true, false] := by
      have hrep : List.replicate (4 * (n + 1) + 1) false =
          List.replicate 4 false ++ List.replicate (4 * n + 1) false := by
        rw [List.replicate_append_replicate]; congr 1; omega
      have hsplit : [false, true, false] ++ List.replicate (4 * (n + 1) + 1) false ++
            [true, true, false] =
          [false, true, false, false, false] ++
            (false :: false :: (List.replicate (4 * n + 1) false ++ [true, true, false])) := by
        rw [hrep]; simp [List.replicate_succ]
      rw [hsplit]
      change stepRow (stepRow ([false, true, false, false, false] ++
          false :: false :: (List.replicate (4 * n + 1) false ++ [true, true, false]))) = _
      rw [stepRow_append_split _ false false]
      have h1a : stepRow ([false, true, false, false, false] ++ [false, false]) =
          [true, true, false, false, false] := by decide
      rw [h1a]
      rw [show false :: false :: (List.replicate (4 * n + 1) false ++ [true, true, false]) =
          List.replicate ((4 * n + 1) + 2) false ++ [true, true, false] by
        rw [show (4 * n + 1) + 2 = ((4 * n + 1) + 1) + 1 by omega,
            List.replicate_succ, List.replicate_succ]; rfl]
      rw [stepRow_sol1 (4 * n + 1)]
      cases n with
      | zero => decide
      | succ n' =>
        have hrep2 : List.replicate (4 * (n' + 1) + 1) false =
            false :: false :: List.replicate (4 * n' + 3) false := by
          rw [show 4 * (n' + 1) + 1 = ((4 * n' + 3) + 1) + 1 by omega,
              List.replicate_succ, List.replicate_succ]
        rw [hrep2, show [true, true, false, false, false] ++
              (false :: false :: List.replicate (4 * n' + 3) false ++ [true, true, false]) =
            [true, true, false, false, false] ++
              false :: false :: (List.replicate (4 * n' + 3) false ++ [true, true, false]) by
          simp]
        rw [stepRow_append_split _ false false]
        have h2a : stepRow ([true, true, false, false, false] ++ [false, false]) =
            [false, true, false, false, false] := by decide
        rw [h2a]
        rw [show false :: false :: (List.replicate (4 * n' + 3) false ++ [true, true, false]) =
            List.replicate ((4 * n' + 3) + 2) false ++ [true, true, false] by
          rw [show (4 * n' + 3) + 2 = ((4 * n' + 3) + 1) + 1 by omega,
              List.replicate_succ, List.replicate_succ]; rfl]
        rw [stepRow_sol1 (4 * n' + 3)]
        simp
    have hstep : apex ([false, true, false] ++ List.replicate (4 * (n + 1) + 1) false ++
          [true, true, false]) =
        apex (stepsRow 2 ([false, true, false] ++ List.replicate (4 * (n + 1) + 1) false ++
          [true, true, false])) := by
      unfold apex
      rw [show ([false, true, false] ++ List.replicate (4 * (n + 1) + 1) false ++
            [true, true, false]).length / 2 = (2 * n + 3) + 2 by simp; omega]
      rw [show (stepsRow 2 ([false, true, false] ++ List.replicate (4 * (n + 1) + 1) false ++
            [true, true, false])).length / 2 = 2 * n + 3 by
        rw [length_stepsRow]; simp; omega]
      rfl
    rw [hstep, h2]
    exact apex_orAbs_zero_head n

private theorem orAbs_prefix_eq (k : Nat) (hk : 1 ≤ k) : ∀ r : Nat,
    (makeG0 (List.replicate r false ++ orAbsEv1 k)).take (2 * r) =
      (makeG0 (List.replicate r false ++ orAbsEv2 k)).take (2 * r)
  | 0 => rfl
  | r + 1 => by
    have ih := orAbs_prefix_eq k hk r
    have ⟨hplen1, hsplit1⟩ := makeG0_append_take_prefix r (orAbsEv1 k)
    have ⟨hplen2, hsplit2⟩ := makeG0_append_take_prefix r (orAbsEv2 k)
    have hstep : ∀ (ev : List Bool),
        (makeG0 (List.replicate (r + 1) false ++ ev)).take (2 * (r + 1)) =
          false :: apex (false :: makeG0 (List.replicate r false ++ ev)) ::
            (makeG0 (List.replicate r false ++ ev)).take (2 * r) := by
      intro ev
      rw [List.replicate_succ, List.cons_append, makeG0]
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega]; rfl
    rw [hstep (orAbsEv1 k), hstep (orAbsEv2 k), ih]
    have hends_false : ∃ p : List Bool,
        false :: (makeG0 (List.replicate r false ++ orAbsEv1 k)).take (2 * r) = p ++ [false] := by
      cases r with
      | zero => exact ⟨[], rfl⟩
      | succ r' =>
        have hlast : ∀ (s : Nat),
            ∃ q : List Bool,
              (makeG0 (List.replicate (s + 1) false ++ orAbsEv1 k)).take (2 * (s + 1)) =
                q ++ [false] := by
          intro s; induction s with
          | zero =>
            refine ⟨[false], ?_⟩
            rw [List.replicate_one, List.singleton_append, makeG0]
            change [false, apex (false :: makeG0 (orAbsEv1 k))] = [false, false]
            have h0 : apex (false :: makeG0 (orAbsEv1 k)) = false := by
              rw [makeG0_orAbsEv1 k]
              have hz : List.replicate (12 * k + 4) false ++ [false] =
                  List.replicate (4 * (3 * k + 1) + 1) false := by
                rw [show [false] = List.replicate 1 false from rfl, List.replicate_append_replicate]
                congr 1; omega
              have hcat : false :: ([true, false] ++ List.replicate (12 * k + 4) false ++
                    [false, true, true, false]) =
                  [false, true, false] ++ List.replicate (4 * (3 * k + 1) + 1) false ++
                    [true, true, false] := by
                calc false :: ([true, false] ++ List.replicate (12 * k + 4) false ++
                        [false, true, true, false])
                    = [false, true, false] ++ (List.replicate (12 * k + 4) false ++ [false]) ++
                        [true, true, false] := by simp [List.append_assoc]
                  _ = [false, true, false] ++ List.replicate (4 * (3 * k + 1) + 1) false ++
                        [true, true, false] := by rw [hz]
              rw [hcat]; exact apex_orAbs_zero_head (3 * k + 1)
            rw [h0]
          | succ s' ihs =>
            obtain ⟨q, hq⟩ := ihs
            refine ⟨false :: apex (false :: makeG0 (List.replicate (s' + 1) false ++ orAbsEv1 k)) :: q, ?_⟩
            have hs_step : (makeG0 (List.replicate (s' + 1 + 1) false ++ orAbsEv1 k)).take (2 * (s' + 1 + 1)) =
                false :: apex (false :: makeG0 (List.replicate (s' + 1) false ++ orAbsEv1 k)) ::
                  (makeG0 (List.replicate (s' + 1) false ++ orAbsEv1 k)).take (2 * (s' + 1)) := by
              rw [List.replicate_succ, List.cons_append, makeG0]
              rw [show 2 * (s' + 1 + 1) = (2 * (s' + 1) + 1) + 1 by omega]; rfl
            rw [hs_step, hq]; rfl
        obtain ⟨q, hq⟩ := hlast r'
        exact ⟨false :: q, by rw [hq]; rfl⟩
    obtain ⟨p, hp⟩ := hends_false
    have hlen1 : (makeG0 (orAbsEv1 k)).length = 12 * k + 10 := by
      rw [length_makeG0]; unfold orAbsEv1; simp; omega
    have hlen2 : (makeG0 (orAbsEv2 k)).length = 12 * k + 10 := by
      rw [length_makeG0]; unfold orAbsEv2; simp; omega
    have hlen_p : p.length = 2 * r := by
      have := congrArg List.length hp
      simp [hplen1] at this; omega
    have hap : apex (false :: makeG0 (List.replicate r false ++ orAbsEv1 k)) =
        apex (false :: makeG0 (List.replicate r false ++ orAbsEv2 k)) := by
      rw [hsplit1, hsplit2, ← ih]
      rw [show false :: ((makeG0 (List.replicate r false ++ orAbsEv1 k)).take (2 * r) ++
            makeG0 (orAbsEv1 k)) =
          (false :: (makeG0 (List.replicate r false ++ orAbsEv1 k)).take (2 * r)) ++
            makeG0 (orAbsEv1 k) from rfl,
          show false :: ((makeG0 (List.replicate r false ++ orAbsEv1 k)).take (2 * r) ++
            makeG0 (orAbsEv2 k)) =
          (false :: (makeG0 (List.replicate r false ++ orAbsEv1 k)).take (2 * r)) ++
            makeG0 (orAbsEv2 k) from rfl,
          hp]
      have hlen_eq1 : (p ++ [false] ++ makeG0 (orAbsEv1 k)).length = 2 * (r + 6 * k + 1 + 4) + 1 := by
        simp [hlen_p, hlen1]; omega
      have hlen_eq2 : (p ++ [false] ++ makeG0 (orAbsEv2 k)).length = 2 * (r + 6 * k + 1 + 4) + 1 := by
        simp [hlen_p, hlen2]; omega
      rw [stepsRow_four_eq_topCell _ (r + 6 * k + 1) hlen_eq1,
          stepsRow_four_eq_topCell _ (r + 6 * k + 1) hlen_eq2,
          stepsRow_four_orAbs_p p k hk]
    rw [hap]

/-- For every `k ≥ 1` and every prefix half-width `r`, the two distinct weight-2 even-bit vectors
of length `6 * k + 5` with `true` at east indices `(0, 6 * k + 4)` and `(4, 6 * k + 4)` generate
`InG0` suffixes whose forced length-`2 * r` even-white prefixes agree identically. -/
theorem or_absorption_collision_family (k r : Nat) (hk : 1 ≤ k) :
    (orAbsEv1 k).length = 6 * k + 5 ∧
    (orAbsEv2 k).length = 6 * k + 5 ∧
    orAbsEv1 k ≠ orAbsEv2 k ∧
    (∀ j : Nat, j < 6 * k + 5 →
      (orAbsEv1 k).getD (6 * k + 4 - j) false = decide (j = 0 ∨ j = 6 * k + 4)) ∧
    (∀ j : Nat, j < 6 * k + 5 →
      (orAbsEv2 k).getD (6 * k + 4 - j) false = decide (j = 4 ∨ j = 6 * k + 4)) ∧
    (makeG0 (List.replicate r false ++ orAbsEv1 k)).take (2 * r) =
      (makeG0 (List.replicate r false ++ orAbsEv2 k)).take (2 * r) ∧
    InG0 ((makeG0 (List.replicate r false ++ orAbsEv1 k)).take (2 * r) ++ makeG0 (orAbsEv1 k)) ∧
    InG0 ((makeG0 (List.replicate r false ++ orAbsEv1 k)).take (2 * r) ++ makeG0 (orAbsEv2 k)) := by
  have hlen1 : (orAbsEv1 k).length = 6 * k + 5 := by unfold orAbsEv1; simp
  have hlen2 : (orAbsEv2 k).length = 6 * k + 5 := by unfold orAbsEv2; simp; omega
  have hne : orAbsEv1 k ≠ orAbsEv2 k := by
    intro heq
    have := congrArg (fun l => l.getD (6 * k + 4) false) heq
    unfold orAbsEv1 orAbsEv2 at this
    have hl1 : (true :: List.replicate (6 * k + 3) false ++ [true]).getD (6 * k + 4) false = true := by
      rw [List.getD_eq_getElem?_getD, List.cons_append, List.getElem?_cons_succ,
          List.getElem?_append_right (by simp)]
      simp
    have hl2 : (true :: List.replicate (6 * (k - 1) + 5) false ++ [true] ++
        List.replicate 4 false).getD (6 * k + 4) false = false := by
      rw [List.getD_eq_getElem?_getD, List.append_assoc, List.cons_append, List.getElem?_cons_succ,
          List.getElem?_append_right (by simp; omega)]
      have hlen_m : (List.replicate (6 * (k - 1) + 5) false).length = 6 * (k - 1) + 5 := by simp
      rw [hlen_m, show 6 * k + 3 - (6 * (k - 1) + 5) = 4 by omega]
      simp
    rw [hl1, hl2] at this; cases this
  have hpos1 : ∀ j : Nat, j < 6 * k + 5 →
      (orAbsEv1 k).getD (6 * k + 4 - j) false = decide (j = 0 ∨ j = 6 * k + 4) := by
    intro j hj
    unfold orAbsEv1
    by_cases htop : j = 6 * k + 4
    · subst htop; simp
    · by_cases hbot : j = 0
      · subst hbot
        rw [List.getD_eq_getElem?_getD, List.cons_append,
            show 6 * k + 4 - 0 = (6 * k + 3) + 1 by omega, List.getElem?_cons_succ,
            List.getElem?_append_right (by simp)]
        simp
      · have hidx : 6 * k + 4 - j = (6 * k + 3 - j) + 1 := by omega
        rw [hidx, List.getD_eq_getElem?_getD, List.cons_append, List.getElem?_cons_succ,
            List.getElem?_append_left (by simp; omega)]
        simp [htop, hbot, List.getElem?_replicate]; split <;> rfl
  have hpos2 : ∀ j : Nat, j < 6 * k + 5 →
      (orAbsEv2 k).getD (6 * k + 4 - j) false = decide (j = 4 ∨ j = 6 * k + 4) := by
    intro j hj
    unfold orAbsEv2
    by_cases htop : j = 6 * k + 4
    · subst htop; simp
    · by_cases h4 : j = 4
      · subst h4
        rw [List.getD_eq_getElem?_getD, List.append_assoc, List.cons_append,
            show 6 * k + 4 - 4 = (6 * k - 1) + 1 by omega, List.getElem?_cons_succ,
            List.getElem?_append_right (by simp; omega)]
        have hlen_m : (List.replicate (6 * (k - 1) + 5) false).length = 6 * (k - 1) + 5 := by simp
        rw [hlen_m, show 6 * k - 1 - (6 * (k - 1) + 5) = 0 by omega]
        simp
      · by_cases hlt4 : j < 4
        · rw [List.getD_eq_getElem?_getD, List.append_assoc, List.cons_append,
              show 6 * k + 4 - j = (6 * k + 3 - j) + 1 by omega, List.getElem?_cons_succ,
              List.getElem?_append_right (by simp; omega)]
          have hlen_m : (List.replicate (6 * (k - 1) + 5) false).length = 6 * (k - 1) + 5 := by simp
          rw [hlen_m, show 6 * k + 3 - j - (6 * (k - 1) + 5) = (3 - j) + 1 by omega]
          have hfalse : [false, false, false, false][3 - j]'(by simp; omega) = false := by
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
          simp [htop, h4, show 3 - j < 4 by omega, hfalse]
        · have hidx : 6 * k + 4 - j = (6 * k + 3 - j) + 1 := by omega
          rw [hidx, List.getD_eq_getElem?_getD, List.append_assoc, List.cons_append,
              List.getElem?_cons_succ, List.getElem?_append_left (by simp; omega)]
          simp [htop, h4, List.getElem?_replicate]; split <;> rfl
  have hpeq := orAbs_prefix_eq k hk r
  have ⟨_, hs1⟩ := makeG0_append_take_prefix r (orAbsEv1 k)
  have ⟨_, hs2⟩ := makeG0_append_take_prefix r (orAbsEv2 k)
  refine ⟨hlen1, hlen2, hne, hpos1, hpos2, hpeq, ?_, ?_⟩
  · rw [← hs1]; exact makeG0_inG0 _
  · rw [hpeq, ← hs2]; exact makeG0_inG0 _

end Ruliology.CellularAutomata.Rule30ApexObstructions
