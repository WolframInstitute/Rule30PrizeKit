module

public import Ruliology.CellularAutomata.Rule30LinearWhitePadding
public import Ruliology.CellularAutomata.Rule30Certificates.RiskyEndings
public import Ruliology.CellularAutomata.Rule30ForbiddenSuffix

/-!
# Endings of every length

The bounds of `Rule30LinearWhitePadding` stop at endings of `1000000` cells, because they need the rows before a wide black row at every
depth. Here there is no limit on the length. One condition on the last cells of one ending takes its place.

**A repeating list of blocks `0^r u` is excluded if every `u` has at most `N` cells, every `r` is at least
`7 ⌈N / 2⌉ + 1 + max B (2 ⌈N / 2⌉ + 1)`, and no row that is black on `B + 1` cells can stand beside the last black cell of one of the `u`**
(`excluded_every_length`, `NoBlackRow`), for all `N` and all `B`. The other endings and all white runs are free. `excluded_tail` is the case of
one block. The result holds in every column of every row with a leftmost black cell, and beside the mixtures of rules of `Rule30StripTrees`.

**The condition is a finite check on the last cells.** For one ending it is the condition of `Rule30ForbiddenSuffix` in another form: a row that is
black on the cells `0, …, K` is white on the cells `1, …, K` one tick later. So every suffix that passes the check there can be used here, after any
word (`noBlackRow_of_forbidden`, `excluded_suffix`), for instance `011`, `001001` and `111001` of `Rule30SuffixFamilies` and the ten words in
`fiveSuffixes`. `Rule30ForbiddenSuffix` needs `10 N + 11` and `K + 9 N + 9` white ticks and one repeating block; here it is `9 N / 2 + 2` for
even `N ≥ B`, and one such ending among any others is enough. For endings in `011`, `Rule30IgnitionRelay` needs fewer white ticks.

Few endings fail. Of the `2 ^ 20` words of 21 cells that end with a black cell, only `48` can stand beside a row that is black on 119 cells
(`noBlackRow_of_safe` with `B = 118`, checked in `Rule30Certificates/RiskyEndings`).

**Proof.** After such an ending the neighbor is black at most `B` ticks later (otherwise the row would be black on `B + 1` cells) and stays
black until the white run ends. From then on no help is needed: if the neighbor was black for `7 ⌈N / 2⌉ + 1` ticks before a block, it is black
again at most `2 ⌈N / 2⌉ + 1` ticks after it (`Block.soon`), whatever the ending is, and so on for ever (`Block.held_again`). The readings depend on
the blocks only, and masked Jen excludes the column (`not_gaps_from`).

For the other endings of more than `1000000` cells there is no linear bound here.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EndingsOfEveryLength

open Rule30StripTrees Rule30LinearWhitePadding
open Rule30Certificates.LinearWhitePadding (code)
open Rule30Certificates.RiskyEndings

/-! ### The check -/

theorem code_zero (f : Nat → Bool) (n : Nat) : code f (n+1) = 2*code (fun i => f (i+1)) n+(f 0).toNat := Nat.eq_of_testBit_eq fun i => by
  cases i with
  | zero => rw [code_bit, Nat.testBit_zero]; cases f 0 <;> simp <;> omega
  | succ i =>
    have : (f 0).toNat < 2 := Bool.toNat_lt _
    rw [code_bit, Nat.testBit_succ, show (2*code (fun i => f (i+1)) n+(f 0).toNat)/2 = code (fun i => f (i+1)) n by omega, code_bit]
    simp

theorem code_mod (f : Nat → Bool) {n m : Nat} (h : m ≤ n) : code f n % 2^m = code f m := Nat.eq_of_testBit_eq fun i => by
  rw [Nat.testBit_mod_two_pow, code_bit, code_bit]
  by_cases hi : i < m
  · simp [hi, show i < n by omega]
  · simp [hi]

theorem code_mod_two (f : Nat → Bool) (n : Nat) : code f (n+1) % 2 = (f 0).toNat := by
  have : (f 0).toNat < 2 := Bool.toNat_lt _
  rw [code_zero]; omega

theorem scan_sound {x y : Nat → Bool} (hb : ∀ k, x k = xor (y (k+1)) (x (k+1) || x (k+2))) {w : Nat} : ∀ j n, j ≤ w →
    scan (code y (w+1)) j (code (fun i => x (j+i)) (n+2)) = code x (n+2+j)
  | 0, n, _ => by simp [scan]
  | j+1, n, hj => by
    have bit : ((code y (w+1) >>> (j+1)) ^^^ (code (fun i => x (j+1+i)) (n+2) ||| (code (fun i => x (j+1+i)) (n+2) >>> 1))) % 2 = (x j).toNat := by
      have : ((code y (w+1) >>> (j+1)) ^^^ (code (fun i => x (j+1+i)) (n+2) ||| (code (fun i => x (j+1+i)) (n+2) >>> 1))).testBit 0 = x j := by
        rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftRight, code_bit, code_bit, code_bit, hb j]
        simp [show j < w by omega]
      rw [Nat.testBit_zero] at this
      rw [← this]
      rcases Nat.mod_two_eq_zero_or_one ((code y (w+1) >>> (j+1)) ^^^
        (code (fun i => x (j+1+i)) (n+2) ||| (code (fun i => x (j+1+i)) (n+2) >>> 1))) with h | h <;> rw [h] <;> rfl
    have next : 2*code (fun i => x (j+1+i)) (n+2)+(x j).toNat = code (fun i => x (j+i)) (n+1+2) := by
      rw [code_zero (fun i => x (j+i)) (n+2)]
      simp only [Nat.add_zero]
      congr 3; funext i; congr 1; omega
    rw [scan, bit, next, scan_sound hb j (n+1) (by omega)]
    congr 1; omega

theorem mem_add {p q : Nat × Nat} {S : List (Nat × Nat)} (h : q = p ∨ q ∈ S) : q ∈ add p S := by
  unfold add
  split
  · rename_i a
    rcases h with rfl | h
    · obtain ⟨r, hr, e⟩ := List.any_eq_true.mp a
      rw [same, Bool.and_eq_true] at e
      rwa [Prod.ext (Nat.eq_of_beq_eq_true e.1) (Nat.eq_of_beq_eq_true e.2)]
    · exact h
  · rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ h

theorem mem_fold {α : Type} (g : α → Nat × Nat) {a : α} : ∀ {l : List α} {L : List (Nat × Nat)}, a ∈ l →
    g a ∈ l.foldr (fun s L => add (g s) L) L
  | b :: l, L, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact mem_add (.inl rfl)
    · exact mem_add (.inr (mem_fold g h))

theorem mem_keep {α : Type} (g : α → Nat × Nat) {q : Nat × Nat} {L : List (Nat × Nat)} (hq : q ∈ L) : ∀ l : List α,
    q ∈ l.foldr (fun s L => add (g s) L) L
  | [] => hq
  | _ :: l => mem_add (.inr (mem_keep g hq l))

theorem mem_back {w v t s : Nat} {p : Nat × Nat} (hs : s ∈ [0, 1, 2, 3]) : ∀ {S : List (Nat × Nat)}, p ∈ S →
    (scan p.1 w s % 2^v, p.2+scan p.1 w s % 2 * 2^t) ∈ back w v t S
  | q :: S, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact mem_fold (fun s => (scan p.1 w s % 2^v, p.2+scan p.1 w s % 2 * 2^t)) hs
    · exact mem_keep (fun s => (scan q.1 w s % 2^v, q.2+scan q.1 w s % 2 * 2^t)) (mem_back hs h) _

/-- The widths never grow by more than one cell. -/
def fine : Nat → List Nat → Bool
  | _, [] => true
  | w, v :: vs => Nat.ble v (w+1) && fine v vs

theorem walk_sound {z : Int → Bool} {e : Nat} : ∀ {vs : List Nat} {w t : Nat} {S : List (Nat × Nat)}, fine w vs = true → t+vs.length ≤ e →
    (code (side z (e-t)) (w+1), code (fun q => side z (e-q) 0) (t+1)) ∈ S →
    ∃ r, (r, code (fun q => side z (e-q) 0) (t+1+vs.length)) ∈ walk w (t+1) vs S
  | [], _, _, _, _, _, h => ⟨_, h⟩
  | v :: vs, w, t, S, hf, he, h => by
    rw [fine, Bool.and_eq_true] at hf
    rw [List.length_cons] at he
    have hb : ∀ k, side z (e-(t+1)) k = xor (side z (e-t) (k+1)) (side z (e-(t+1)) (k+1) || side z (e-(t+1)) (k+2)) := fun k => by
      have := (side_east z).back (e-(t+1)) k
      rwa [show e-(t+1)+1 = e-t by omega] at this
    have sc := scan_sound hb (w := w) w 0 (Nat.le_refl _)
    have lt : code (fun i => side z (e-(t+1)) (w+i)) (0+2) < 4 := code_size _ 2
    have m := mem_back (w := w) (v := v+1) (t := t+1) (s := code (fun i => side z (e-(t+1)) (w+i)) (0+2)) (by
      generalize code (fun i => side z (e-(t+1)) (w+i)) (0+2) = s at lt
      have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
      simpa using this) h
    simp only [sc] at m
    rw [code_mod _ (show v+1 ≤ 0+2+w by have := Nat.le_of_ble_eq_true hf.1; omega), show 0+2+w = (w+1)+1 by omega, code_mod_two] at m
    have word : code (fun q => side z (e-q) 0) (t+1)+(side z (e-(t+1)) 0).toNat*2^(t+1) = code (fun q => side z (e-q) 0) (t+1+1) := by
      have lt := code_size (fun q => side z (e-q) 0) (t+1)
      show _ = code (fun q => side z (e-q) 0) (t+1) ||| ((side z (e-(t+1)) 0).toNat <<< (t+1))
      rw [Nat.or_comm, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt lt, Nat.add_comm]
    rw [word] at m
    obtain ⟨r, hr⟩ := walk_sound (vs := vs) hf.2 (by omega) m
    exact ⟨r, by rw [List.length_cons, show t+1+(vs.length+1) = t+1+1+vs.length by omega]; exact hr⟩

/-- If a row is black on the cells `0, …, B`, the last `n + 1` readings of the column are in the list. -/
theorem mem_of_black {z : Int → Bool} {e n B c : Nat} {L : List Nat} (ok : covers n B c L = true) (hf : fine B (widths n B c) = true)
    (he : n ≤ e) (row : ∀ k, k ≤ B → side z e k = true) : code (fun q => side z (e-q) 0) (n+1) ∈ L := by
  have first : code (side z (e-0)) (B+1) = 2^(B+1)-1 := Nat.eq_of_testBit_eq fun i => by
    rw [code_bit, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < B+1
    · simp [hi, row i (by omega)]
    · simp [hi]
  have word : code (fun q => side z (e-q) 0) (0+1) = 1 := by simp [code, row 0 (by omega)]
  obtain ⟨r, hr⟩ := walk_sound (z := z) (e := e) (vs := widths n B c) (w := B) (t := 0) (S := [(2^(B+1)-1, 1)]) hf
    (by simpa [widths] using he) (by rw [first, word]; simp)
  obtain ⟨s, hs, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok _ hr)
  have := Nat.eq_of_beq_eq_true e
  simp only [widths, List.length_map, List.length_range] at this
  rw [← this, show 0+1+n = n+1 by omega] at hs
  exact hs

/-! ### The theorem -/

/-- The last `m` cells of an ending up to its last black cell, as a binary number in the order of time. Missing cells count as white. -/
def ending (m : Nat) (u : List Bool) : Nat := code (fromLast u) m

/-- No row that is black on `B + 1` cells can stand beside the last black cell of the ending `u`: if the column shows the last `B + 1` cells of
`u` (white before `u`), one of the cells `0, …, B` right of it is white. -/
def NoBlackRow (B : Nat) (u : List Bool) : Prop :=
  true ∈ u ∧ ∀ (z : Int → Bool) (e : Nat), B ≤ e → (∀ q, q ≤ B → side z (e-q) 0 = fromLast u q) → ¬ ∀ k, k ≤ B → side z e k = true

/-- A finite check for `NoBlackRow` (`noBlackRow_of_safe`): the ending `u` has a black cell, and for `B = 15` its last `5` cells are not in
`risky5`, or for `B = 118` its last `21` cells are not in `risky`. -/
def Safe (B : Nat) (u : List Bool) : Bool :=
  u.any (·) && ((Nat.ble 15 B && !(risky5.any (Nat.beq (ending 5 u)))) ||
    (Nat.ble 118 B && !(risky.any (Nat.beq (ending 21 u)))))

/-- **No wide black row after a harmless ending.** -/
theorem not_black {z : Int → Bool} {e B : Nat} {u : List Bool} (safe : Safe B u = true) (he : B ≤ e)
    (read : ∀ q, q ≤ B → side z (e-q) 0 = fromLast u q) (row : ∀ k, k ≤ B → side z e k = true) : False := by
  have word : ∀ m, m ≤ B → code (fun q => side z (e-q) 0) m = ending m u := fun m hm => Nat.eq_of_testBit_eq fun q => by
    rw [ending, code_bit, code_bit]
    by_cases hq : q < m
    · rw [read q (by omega)]
    · simp [hq]
  have out : ∀ {L : List Nat} {m : Nat}, L.any (Nat.beq (ending m u)) = false → ending m u ∈ L → False := fun h hm => by
    rw [List.any_eq_true.mpr ⟨_, hm, Nat.beq_refl _⟩] at h; cases h
  simp only [Safe, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at safe
  rcases safe.2 with ⟨h, s⟩ | ⟨h, s⟩ <;> have h := Nat.le_of_ble_eq_true h
  · exact out s (by rw [← word 5 (by omega)]; exact mem_of_black risky5_walk (by decide) (by omega) fun k hk => row k (by omega))
  · exact out s (by rw [← word 21 (by omega)]; exact mem_of_black risky_walk (by decide) (by omega) fun k hk => row k (by omega))

/-- The check gives the condition. -/
theorem noBlackRow_of_safe {B : Nat} {u : List Bool} (safe : Safe B u = true) : NoBlackRow B u := by
  refine ⟨?_, fun z e he read row => not_black safe he read row⟩
  rw [Safe, Bool.and_eq_true] at safe
  obtain ⟨c, hc, e⟩ := List.any_eq_true.mp safe.1
  have e : c = true := e
  exact e ▸ hc

theorem held_after {z : Int → Bool} {e E a B R : Nat} {u : List Bool} (he : B ≤ e) (h1 : side z e 0 = true) (hE : e+1+R ≤ E)
    (hw : ∀ t, e+1 ≤ t → t < E → side z t 0 = false) (hR : a+B ≤ R) (safe : NoBlackRow B u)
    (read : ∀ q, q ≤ B → side z (e-q) 0 = fromLast u q) : Held z a E := by
  have hblack : ∃ i, i ≤ B ∧ side z (e+1+i) 1 = true := Classical.byContradiction fun hno =>
    safe.2 z e he read (black_row (side_east z) h1 (fun i hi => hw _ (by omega) (by omega)) fun i hi => by
      cases c : side z (e+1+i) 1
      · rfl
      · exact absurd ⟨i, hi, c⟩ hno)
  obtain ⟨i, hi, hb⟩ := hblack
  refine ⟨by omega, fun t _ _ => hw t (by omega) (by omega), fun t _ _ => ?_⟩
  have := side_stays hb (t-(e+1+i)) fun k hk => hw _ (by omega) (by omega)
  rwa [show e+1+i+(t-(e+1+i)) = t by omega] at this

/-- **Endings of every length.** A list of blocks `0^r u` is excluded if every `u` has at most `N` cells, every `r` is at least
`7 ⌈N / 2⌉ + 1 + max B (2 ⌈N / 2⌉ + 1)`, and no row that is black on `B + 1` cells can stand beside the last black cell of one `u`. -/
theorem excluded_every_length {N B : Nat} {bs : List (Nat × List Bool)}
    (hbs : ∀ b, b ∈ bs → 7*((N+1)/2)+1+max B (2*((N+1)/2)+1) ≤ b.1 ∧ b.2.length ≤ N)
    (one : ∃ b, b ∈ bs ∧ NoBlackRow B b.2) : Excluded (bs.flatMap fun b => padded b.1 b.2) := by
  obtain ⟨b, hb, safe⟩ := one
  have black : true ∈ b.2 := safe.1
  generalize hR : 7*((N+1)/2)+1+max B (2*((N+1)/2)+1) = R at hbs
  refine excluded_of_one hb black (fun {x i lo G} r {T P} hP per gaps ⟨e, he, e1, e2, e3⟩ => ?_) (by omega) hbs
  refine not_gaps_from r (S := fun z E => Held z (7*((N+1)/2)+1) E) (fun z hz _ => ?_) (fun b hs => b.held_again (n := (N+1)/2) (by omega) (Nat.le_refl _) (by omega) hs)
    (fun hc b b' hs hs' _ h1 h2 _ => b.agree (n := (N+1)/2) (by omega) (Nat.le_refl _) (by omega) hc b' hs hs' h1 h2) hP per gaps
  have per : ∀ t, T ≤ t → side z (t+P) 0 = side z t 0 := fun t ht => by rw [hz, hz, per t ht]
  have e1 : side z e 0 = true := by rw [hz]; exact e1
  have e2 : ∀ s, s < R → side z (e+1+s) 0 = false := fun s hs => by rw [hz]; exact e2 s hs
  have e3 : ∀ q, q ≤ B → side z (e-q) 0 = fromLast b.2 q := fun q hq => by rw [hz]; exact e3 q (by omega)
  obtain ⟨E, h1, h2, h3⟩ := next_black (c := (side z · 0)) hP per (by omega) e1 e2
  refine ⟨E, by omega, fun t _ _ => h3 t (by omega) (by omega), h2,
    held_after (e := e) (by omega) e1 h1 h3 (by omega) safe e3,
    held_after (e := e+P) (R := R) (by omega) ((per e (by omega)).trans e1) (by omega) (fun t p q => ?_) (by omega) safe fun q hq => ?_⟩
  · have := per (t-P) (by omega)
    rw [show t-P+P = t by omega] at this
    exact this.trans (h3 _ (by omega) (by omega))
  · rw [show e+P-q = e-q+P by omega, per _ (by omega)]; exact e3 q hq

/-- One ending `u` of any length with `NoBlackRow B u`, after at least `7 ⌈|u| / 2⌉ + 1 + max B (2 ⌈|u| / 2⌉ + 1)` white ticks. -/
theorem excluded_tail {B r : Nat} {u : List Bool} (safe : NoBlackRow B u)
    (hr : 7*((u.length+1)/2)+1+max B (2*((u.length+1)/2)+1) ≤ r) : Excluded (padded r u) := by
  have := excluded_every_length (N := u.length) (bs := [(r, u)]) (by simpa using hr) ⟨(r, u), by simp, safe⟩
  simpa using this

/-- **The check of `Rule30ForbiddenSuffix` gives the condition**, whatever stands before the suffix: a row that is black on the cells `0, …, K`
is white on the cells `1, …, K` one tick later. -/
theorem noBlackRow_of_forbidden {K B : Nat} (lead : List Bool) {suffix : List Bool} (last : suffix.getLast? = some true)
    (safe : (Rule30StripCertificates.applyWord K suffix (Rule30StripCertificates.fullSet K)).testBit 0 = false)
    (hK : K ≤ B) (hl : suffix.length ≤ B+1) : NoBlackRow B (lead ++ suffix) := by
  obtain ⟨s, rfl⟩ := List.getLast?_eq_some_iff.mp last
  refine ⟨by simp, fun z e he read row => ?_⟩
  rw [List.length_append, List.length_singleton] at hl
  have drive : ∀ q, q < (s ++ [true]).length → side z (e-s.length+q) 0 = (s ++ [true]).getD q false := fun q hq => by
    rw [List.length_append, List.length_singleton] at hq
    have h := read (s.length-q) (by omega)
    rw [show e-(s.length-q) = e-s.length+q by omega] at h
    refine Eq.trans h ?_
    have rev : (lead ++ (s ++ [true])).reverse.dropWhile (! ·) = (s ++ [true]).reverse ++ lead.reverse := by simp
    rw [fromLast, rev, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
      List.getElem?_reverse (by simp; omega)]
    congr 2
    rw [List.length_append, List.length_singleton]; omega
  have full := Rule30FiniteStrips.enc_encRow (x := z) K (e-s.length) 0
  obtain ⟨v, enc, hv⟩ := Rule30FiniteStrips.enc_applyWord (s ++ [true]) (e-s.length) _ (Rule30StripCertificates.fullSet K) full
    (by unfold Rule30StripCertificates.fullSet; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true full.1) fun q hq => drive q hq
  have hv0 : v ≠ 0 := fun h => by rw [h, safe] at hv; cases hv
  obtain ⟨j, hj, black⟩ := Rule30WhitePaddingVacuumCriterion.enc_nonzero_has_black enc hv0
  have black : side z (e+1) (j+1) = true := by
    have t : e-s.length+(s ++ [true]).length = e+1 := by rw [List.length_append, List.length_singleton]; omega
    rw [t, Int.zero_add] at black
    exact black
  rw [side_east z e j, row j (by omega), row (j+1) (by omega)] at black
  cases black

/-- **Every suffix that passes the check of `Rule30ForbiddenSuffix`**, after any word `lead`: the ending `lead ++ suffix` of `N` cells is excluded
from `7 ⌈N / 2⌉ + 1 + max B (2 ⌈N / 2⌉ + 1)` white ticks on, where `B` is at least the width `K` of the check and at least `|suffix| - 1`. -/
theorem excluded_suffix {K B r : Nat} (lead : List Bool) {suffix : List Bool} (last : suffix.getLast? = some true)
    (safe : (Rule30StripCertificates.applyWord K suffix (Rule30StripCertificates.fullSet K)).testBit 0 = false)
    (hK : K ≤ B) (hl : suffix.length ≤ B+1)
    (hr : 7*(((lead ++ suffix).length+1)/2)+1+max B (2*(((lead ++ suffix).length+1)/2)+1) ≤ r) : Excluded (padded r (lead ++ suffix)) :=
  excluded_tail (noBlackRow_of_forbidden lead last safe hK hl) hr

/-- Ten words of five cells that pass the check, each with a width. -/
def fiveSuffixes : List (Nat × List Bool) := [(5, [false, false, false, true, true]), (13, [false, false, true, false, true]),
  (9, [false, true, false, false, true]), (5, [false, true, false, true, true]), (10, [false, true, true, false, true]),
  (14, [false, true, true, true, true]), (5, [true, false, false, true, true]), (8, [true, false, true, true, true]),
  (9, [true, true, false, false, true]), (5, [true, true, false, true, true])]

theorem fiveSuffixes_check : fiveSuffixes.all (fun p => p.2.getLast? == some true && decide (p.1 ≤ 15) && decide (p.2.length ≤ 16) &&
    !(Rule30StripCertificates.applyWord p.1 p.2 (Rule30StripCertificates.fullSet p.1)).testBit 0) = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30EndingsOfEveryLength
