module

public import Ruliology.CellularAutomata.Rule30DecidedNeighbor

/-!
# Traps for the first cells beside a column, and blocks in any order

Follow a column of rule 30 and the cells to its right. A *group* is the set of all right sides with the same first `n` cells;
`n` differs from group to group, and nothing is said about the cells beyond. A list of groups for every tick of a word is a
*trap* if every group leads into the groups of the next tick, whatever lies beyond (`edge`, `step`). If the groups of a tick
agree on the nearest cell wherever the column is white, the column's past decides its right neighbor, and
`Rule30DecidedNeighbor.no_period_of_decided` applies. No strip width is fixed.

* `no_period_of_pieces`: patterns with a trap (`Cert`), copied in pieces of any lengths, each right after a run of
  `wait m` black cells. By `black_opens`, `wait m` black cells force `m` pairs white-black beside them, whatever was there
  before; `wait 7 = 62` is the least possible number (`Rule30WallPotential.sharpSeven`).
* `no_period_of_blocks`: blocks `word^n joint` that start and end with the ten nearest cells `0101010101` (`Block`, `hub`). They
  can follow each other in any order, with any numbers of copies. One word that forces these ten cells opens the sequence.
* `short_mix`: if the blocks have no run longer than `m`, no sequence of them has one.

`Rule30StripCertificates` and `Rule30LongRunTails` follow all windows of one width. The families are in `Rule30TrapMixtures`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PrefixTraps

open Rule30Realization (evol)
open Rule30DecidedNeighbor
open Rule30Certificates.DecidedNeighbor (next)

/-! ### Bits -/

theorem next_bit {W : Nat} {c e : Bool} {v j : Nat} (hj : j < W) : (next W c e v).testBit j =
    ((if j = 0 then c else v.testBit (j-1)) ^^ (v.testBit j || v.testBit (j+1) || (decide (j = W-1) && e))) := by
  have left : (2 * v + c.toNat).testBit j = if j = 0 then c else v.testBit (j-1) := by
    cases j with
    | zero => cases c <;> simp [Nat.testBit_zero]
    | succ j =>
      rw [Nat.testBit_succ]
      have : (2 * v + c.toNat) / 2 = v := by cases c <;> simp <;> omega
      simp [this]
  have far : (e.toNat <<< (W-1)).testBit j = (decide (j = W-1) && e) := by
    rw [Nat.testBit_shiftLeft]
    by_cases h : j = W-1
    · subst h; cases e <;> simp
    · simp [h, show ¬ W-1 ≤ j by omega]
  rw [next, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or,
    left, far, Nat.testBit_shiftRight, Nat.add_comm 1 j]

theorem low_bits {v n a : Nat} (h : v % 2^n = a) {j : Nat} (hj : j < n) : v.testBit j = a.testBit j := by
  rw [← h, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]

theorem low_eq {v n a : Nat} (ha : a < 2^n) (h : ∀ j, j < n → v.testBit j = a.testBit j) : v % 2^n = a := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow]
  by_cases hj : j < n
  · rw [decide_eq_true hj, Bool.true_and, h j hj]
  · rw [decide_eq_false hj, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj)))).symm

/-- The cells `0101…01`, `2 m` of them; bit `j` is the cell at distance `j + 1`. -/
def pairs : Nat → Nat
  | 0 => 0
  | m+1 => pairs m + 2 * 2^(2*m)

/-! ### Groups -/

/-- The first cells of `v` are the group `z`. -/
def Fits (v z : Nat) : Prop := v % 2^z.log2 + 2^z.log2 = z

/-- Some group of `T` has at most `m` cells and agrees with `y`. -/
def hit (T : List Nat) (y m : Nat) : Bool :=
  T.any fun z => Nat.ble z.log2 m && Nat.beq (y % 2^z.log2 + 2^z.log2) z

/-- The first cells after one tick. -/
def adv (c : Bool) (a : Nat) : Nat := (2*a + c.toNat) ^^^ (a ||| (a >>> 1))

/-- From the `n` first cells `a` the next tick leads into `T`, if necessary after looking at some more cells. -/
def edge (T : List Nat) (c : Bool) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f+1, n, a => hit T (adv c a) (if a.testBit (n-1) then n else n-1) ||
      (edge T c f (n+1) a && edge T c f (n+1) (a + 2^n))

theorem hit_spec {T : List Nat} {y m v : Nat} (h : hit T y m = true) (same : ∀ j, j < m → v.testBit j = y.testBit j) :
    ∃ z ∈ T, Fits v z := by
  simp only [hit, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨z, hz, le, e⟩ := h
  refine ⟨z, hz, ?_⟩
  have le := Nat.le_of_ble_eq_true le
  have e := Nat.eq_of_beq_eq_true e
  unfold Fits
  rw [show v % 2^z.log2 = y % 2^z.log2 from low_eq (Nat.mod_lt _ (Nat.two_pow_pos _)) fun j hj => by
    rw [same j (by omega), Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]]
  exact e

theorem edge_spec {T : List Nat} {W : Nat} {c e : Bool} {v : Nat} : ∀ {f n a : Nat}, edge T c f n a = true → n + f ≤ W + 1 →
    v % 2^n = a → ∃ z ∈ T, Fits (next W c e v) z
  | 0, _, _, h, _, _ => by simp [edge] at h
  | f+1, n, a, h, hW, hv => by
    simp only [edge, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h0, h1⟩
    · apply hit_spec h
      intro j hj
      have lt : j < n := by split at hj <;> omega
      have al : a < 2^n := hv ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
      have adv_bit : (adv c a).testBit j = ((if j = 0 then c else a.testBit (j-1)) ^^ (a.testBit j || a.testBit (j+1))) := by
        rw [adv, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.add_comm 1 j]
        congr 1
        cases j with
        | zero => cases c <;> simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_succ, show (2 * a + c.toNat) / 2 = a by cases c <;> simp <;> omega]; simp
      rw [next_bit (by omega), adv_bit, low_bits hv lt]
      have le : (if j = 0 then c else v.testBit (j-1)) = (if j = 0 then c else a.testBit (j-1)) := by
        split
        · rfl
        · exact low_bits hv (by omega)
      rw [le]; congr 1
      by_cases last : j + 1 = n
      · have one : a.testBit j = true := by
          split at hj
          · rename_i k; rwa [show n - 1 = j by omega] at k
          · omega
        simp [one]
      · rw [low_bits hv (by omega : j+1 < n), show decide (j = W-1) = false by simp; omega]; simp
    · have two : v % 2^(n+1) = a ∨ v % 2^(n+1) = a + 2^n := by
        rw [Nat.pow_succ, Nat.mod_mul, hv]
        have : v / 2^n % 2 = 0 ∨ v / 2^n % 2 = 1 := by omega
        rcases this with k | k <;> rw [k] <;> simp
      rcases two with k | k
      · exact edge_spec h0 (by omega) k
      · exact edge_spec h1 (by omega) k

theorem fits_low {v z : Nat} (h : Fits v z) : v % 2^z.log2 = z - 2^z.log2 := by unfold Fits at h; omega

theorem fits_bit {v z : Nat} (fit : Fits v z) (one : 1 ≤ z.log2) : v.testBit 0 = decide (z % 2 = 1) := by
  unfold Fits at fit
  obtain ⟨l, hl⟩ : ∃ l, z.log2 = l+1 := ⟨z.log2-1, by omega⟩
  rw [hl, Nat.pow_succ] at fit
  have : v % (2^l*2) % 2 = v % 2 := Nat.mod_mod_of_dvd _ ⟨2^l, Nat.mul_comm ..⟩
  rw [Nat.testBit_zero]; congr 1; apply propext; omega

/-! ### The checker

The definitions with recursors are the same functions written so that the kernel evaluates them quickly. -/

/-- `hit`, for the kernel. -/
noncomputable def hitK (T : List Nat) (y m : Nat) : Bool :=
  T.rec false fun z _ ih =>
    Bool.rec ih true (Bool.rec false (Nat.beq (Nat.add (Nat.mod y (Nat.pow 2 (Nat.log2 z))) (Nat.pow 2 (Nat.log2 z))) z)
      (Nat.ble (Nat.log2 z) m))

theorem hitK_eq (T : List Nat) (y m : Nat) : hitK T y m = hit T y m := by
  induction T with
  | nil => rfl
  | cons z T ih =>
    have : hitK (z :: T) y m = Bool.rec (motive := fun _ => Bool) (hitK T y m) true
      (Bool.rec (motive := fun _ => Bool) false (Nat.beq (y % 2^z.log2 + 2^z.log2) z) (Nat.ble z.log2 m)) := rfl
    rw [this, ih, hit, hit, List.any_cons]
    cases Nat.ble z.log2 m <;> cases Nat.beq (y % 2^z.log2 + 2^z.log2) z <;> rfl

/-- `adv`, for the kernel. -/
noncomputable def advK (c : Bool) (a : Nat) : Nat :=
  Nat.xor (Nat.add (Nat.mul 2 a) (Bool.rec 0 1 c)) (Nat.lor a (Nat.shiftRight a 1))

theorem advK_eq (c : Bool) (a : Nat) : advK c a = adv c a := by cases c <;> rfl

/-- `edge`, for the kernel. -/
noncomputable def edgeK (T : List Nat) (c : Bool) (f : Nat) : Nat → Nat → Bool :=
  f.rec (fun _ _ => false) fun _ ih n a =>
    Bool.rec (Bool.rec false (ih (Nat.succ n) (Nat.add a (Nat.pow 2 n))) (ih (Nat.succ n) a)) true
      (hitK T (advK c a) (Bool.rec (Nat.pred n) n (Nat.beq (Nat.land 1 (Nat.shiftRight a (Nat.pred n))) 1)))

theorem edgeK_eq (T : List Nat) (c : Bool) (f : Nat) : ∀ n a, edgeK T c f n a = edge T c f n a := by
  induction f with
  | zero => intro n a; rfl
  | succ f ih =>
    intro n a
    have h : edgeK T c (f+1) n a = Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false (edgeK T c f (n+1) (a + 2^n)) (edgeK T c f (n+1) a)) true
      (hitK T (advK c a) (Bool.rec (motive := fun _ => Nat) (n-1) n (Nat.beq (1 &&& (a >>> (n-1))) 1))) := rfl
    have b : Nat.beq (1 &&& (a >>> (n-1))) 1 = a.testBit (n-1) := by
      rw [Nat.testBit, Nat.one_and_eq_mod_two]
      rcases Nat.mod_two_eq_zero_or_one (a >>> (n-1)) with e | e <;> rw [e] <;> rfl
    have i : (Bool.rec (motive := fun _ => Nat) (n-1) n (a.testBit (n-1))) = if a.testBit (n-1) then n else n-1 := by
      cases a.testBit (n-1) <;> rfl
    rw [h, hitK_eq, advK_eq, ih, ih, b, i, edge]
    generalize hit T (adv c a) (if a.testBit (n-1) then n else n-1) = u
    cases u <;> cases edge T c f (n+1) a <;> cases edge T c f (n+1) (a+2^n) <;> rfl

/-- All groups of `T` lead into `N`. If `d`, each of them contains the nearest cell, with color `b`. -/
noncomputable def step (N : List Nat) (c d : Bool) (b : Nat) (T : List Nat) : Bool :=
  T.rec true fun z _ ih =>
    Bool.rec false (Bool.rec ih (Bool.rec false (Bool.rec false ih (Nat.ble 2 z)) (Nat.beq (Nat.mod z 2) b)) d)
      (edgeK N c (Nat.sub 41 (Nat.log2 z)) (Nat.log2 z) (Nat.sub z (Nat.pow 2 (Nat.log2 z))))

theorem step_spec {N : List Nat} {c d : Bool} {b : Nat} : ∀ {T : List Nat}, step N c d b T = true → ∀ z ∈ T,
    edge N c (41 - z.log2) z.log2 (z - 2^z.log2) = true ∧ (d = true → 2 ≤ z ∧ z % 2 = b)
  | [], _, z, hz => by simp at hz
  | y :: T, h, z, hz => by
    have e : step N c d b (y :: T) = Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) (step N c d b T)
      (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (step N c d b T) (Nat.ble 2 y))
        (Nat.beq (y % 2) b)) d) (edgeK N c (41 - y.log2) y.log2 (y - 2^y.log2)) := rfl
    rw [e, edgeK_eq] at h
    have all : edge N c (41 - y.log2) y.log2 (y - 2^y.log2) = true ∧ (d = true → 2 ≤ y ∧ y % 2 = b) ∧ step N c d b T = true := by
      cases e1 : edge N c (41 - y.log2) y.log2 (y - 2^y.log2) <;> rw [e1] at h
      · exact absurd (show false = true from h) (by decide)
      cases d
      · exact ⟨rfl, fun k => by contradiction, h⟩
      cases e2 : Nat.beq (y % 2) b <;> rw [e2] at h
      · exact absurd (show false = true from h) (by decide)
      cases e3 : Nat.ble 2 y <;> rw [e3] at h
      · exact absurd (show false = true from h) (by decide)
      exact ⟨rfl, fun _ => ⟨Nat.le_of_ble_eq_true e3, Nat.eq_of_beq_eq_true e2⟩, h⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨all.1, all.2.1⟩
    · exact step_spec all.2.2 z hz

/-- Reading the word `w` leads from the groups `T` through `path` to `last`; `dec`: at white cells the nearest cell is known. -/
noncomputable def leads (dec : Bool) (last : List Nat) (T : List Nat) (w : List Bool) (path : List (List Nat)) : Bool :=
  path.rec (motive := fun _ => List Nat → List Bool → Bool)
    (fun T w => w.rec (T.all fun z => hit last (z - 2^z.log2) z.log2) fun _ _ _ => false)
    (fun N _ ih T w => w.rec (T.all fun z => hit last (z - 2^z.log2) z.log2) fun c w _ => Bool.rec false (ih N w)
      (step N c (Bool.rec false (Bool.rec true false c) dec) (Nat.mod (T.headD 0) 2) T)) T w

/-- What `leads` checks: the end, and every tick. -/
theorem leads_iff {dec : Bool} {last : List Nat} : ∀ {w : List Bool} {T : List Nat} {path : List (List Nat)},
    leads dec last T w path = true → (∀ z ∈ (T :: path).getD w.length [], hit last (z - 2^z.log2) z.log2 = true) ∧
      ∀ k, k < w.length → step ((T :: path).getD (k+1) []) (w.getD k false) (dec && !w.getD k false)
        (((T :: path).getD k []).headD 0 % 2) ((T :: path).getD k []) = true
  | [], T, path, h => ⟨by have h : (T.all fun z => hit last (z - 2^z.log2) z.log2) = true := by cases path <;> exact h
                          simpa using h, fun k hk => by simp at hk⟩
  | c :: w, T, [], h => absurd (show false = true from h) (by decide)
  | c :: w, T, N :: path, h => by
    have e : leads dec last T (c :: w) (N :: path) = Bool.rec (motive := fun _ => Bool) false (leads dec last N w path)
      (step N c (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) true false c) dec)
        (T.headD 0 % 2) T) := rfl
    have d : (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) true false c) dec : Bool) = (dec && !c) := by
      cases dec <;> cases c <;> rfl
    rw [e, d] at h
    cases s : step N c (dec && !c) (T.headD 0 % 2) T <;> rw [s] at h
    · exact absurd (show false = true from h) (by decide)
    have ih := leads_iff h
    refine ⟨fun z hz => ih.1 z (by simpa using hz), fun k hk => ?_⟩
    cases k with
    | zero => simpa using s
    | succ k => simpa using ih.2 k (by simpa using hk)

/-- One tick inside a column that reads the word. -/
theorem step_poss {N T : List Nat} {c : Nat → Bool} {d : Bool} {q b : Nat} (h : step N (c q) d b T = true)
    (start : ∀ v, Poss 40 c q v → ∃ z ∈ T, Fits v z) :
    (∀ v, Poss 40 c (q+1) v → ∃ z ∈ N, Fits v z) ∧ (d = true → Decides 40 c q) := by
  refine ⟨?_, fun hd => ⟨decide (b = 1), fun v hv => ?_⟩⟩
  · rintro v ⟨u, e, hu, hv⟩
    obtain ⟨z, hz, fit⟩ := start u hu
    have g := (step_spec h z hz).1
    have : z.log2 ≤ 41 := by
      apply Classical.byContradiction; intro k
      rw [show 41 - z.log2 = 0 by omega] at g; simp [edge] at g
    rw [show v = next 40 (c q) e u from hv]
    exact edge_spec g (by omega) (fits_low fit)
  · obtain ⟨z, hz, fit⟩ := start v hv
    obtain ⟨two, e⟩ := (step_spec h z hz).2 hd
    rw [fits_bit fit ((Nat.le_log2 (by omega)).mpr two), e]

theorem leads_spec {dec : Bool} {last T : List Nat} {w : List Bool} {path : List (List Nat)} {c : Nat → Bool} {q : Nat}
    (h : leads dec last T w path = true) (start : ∀ v, Poss 40 c q v → ∃ z ∈ T, Fits v z) :
    ∀ k, k ≤ w.length → (∀ j, j < k → c (q+j) = w.getD j false) →
      (∀ v, Poss 40 c (q+k) v → ∃ z ∈ (T :: path).getD k [], Fits v z) ∧
      (k = w.length → ∀ v, Poss 40 c (q+k) v → ∃ z ∈ last, Fits v z) ∧
      (dec = true → k < w.length → w.getD k false = false → c (q+k) = false → Decides 40 c (q+k)) := by
  obtain ⟨fin, ticks⟩ := leads_iff h
  have run : ∀ k, k ≤ w.length → (∀ j, j < k → c (q+j) = w.getD j false) →
      ∀ v, Poss 40 c (q+k) v → ∃ z ∈ (T :: path).getD k [], Fits v z := by
    intro k
    induction k with
    | zero => intro _ _; exact start
    | succ k ih =>
      intro hk read
      have s := ticks k (by omega)
      rw [← read k (by omega)] at s
      exact (step_poss s (ih (by omega) fun j hj => read j (by omega))).1
  refine fun k hk read => ⟨run k hk read, fun e v hv => ?_, fun hd hl white w0 => ?_⟩
  · obtain ⟨z, hz, fit⟩ := run k hk read v hv
    subst e
    exact hit_spec (fin z hz) fun j hj => low_bits (fits_low fit) hj
  · have s := ticks k hl
    rw [white, ← w0] at s
    exact (step_poss s (run k hk read)).2 (by rw [hd, w0]; rfl)

/-! ### Certificates -/

/-- Reads a list of lists of positive numbers below `2^21` from one number; the digit `0` ends a list. -/
noncomputable def unpack (f : Nat) : Nat → List Nat → List (List Nat) :=
  f.rec (fun _ _ => []) fun _ ih x T =>
    Bool.rec (Bool.rec (ih (Nat.div x 2097152) (Nat.mod x 2097152 :: T)) (T :: ih (Nat.div x 2097152) [])
      (Nat.beq (Nat.mod x 2097152) 0)) [] (Nat.beq x 0)

/-- The cells of a word, from its decimal digits after a leading `1`: `10111` is the pattern `0111`. -/
def cells : Nat → Nat → List Bool → List Bool
  | 0, _, T => T
  | f+1, x, T => if Nat.ble x 1 then T else cells f (x / 10) (Nat.beq (x % 10) 1 :: T)

/-- `wait m` black cells force `m` pairs white-black to the right of the column. -/
def wait (m : Nat) : Nat := [0, 9, 18, 27, 36, 44, 53, 62].getD m 0

/-- The groups after `1, …, 62` black cells, whatever was there before. -/
noncomputable def blackPath : List (List Nat) := unpack 791 (0x40000006aaa0000001aaa8135540000003555026aa8215540000003555026aa8215541faaa1bd550000000d55409aaa08555052aa83f55437aaa0000001aaa81355410aaa0a555076aa83f55437aaa0000001aaa81155409aaa0a555076aa83f55437aaa0000001aaa81155409aaa07d55052aa83b5540000001555026aa81f5541daaa00000006aa80000001aaa0135500000003554026aa0215500000003554026aa0215501faa81bd540000000d55009aa808554052aa03f55037aa80000001aaa01355010aa80a554076aa03f55037aa80000001aaa01155009aa80a554076aa03f55037aa80000001aaa01155009aa807d54052aa03b5500000001554026aa01f5501daa800000006aa00000001aa80135400000003550026a80215400000003550026a80215401faa01bd500000000d54009aa008550052a803f54037aa00000001aa801354010aa00a550076a803f54037aa00000001aa801154009aa00a550076a803f54037aa00000001aa801154009aa007d50052a803b5400000001550026a801f5401baa00ed5000000003540046a01335000000003540026a0041500f0a80d85400000000d50009a80085400fea00df500cfa80cbd40c5ea000000006a8004d40042a003f50037a8032540312a02e950184a800000001aa001350010a800a54007ea006f5005da8036d40736a04fb5034da800000001aa001350010a800a540076a003f50037a8034540222a0671503c8a831c541b22a000000006a8004540026a00295001da800fd400dea018f50107a8143d40b9ea000000006a8004540026a001f50014a800ed40372a0279501fca81de541a72a000000002a8004d4003ea00375001da8011d4014ea0267509b3a8000000006a0008d00266801f3401b9a00ecd00d66810b343c59a000000001a8001340020a007850054280321401b0a0188500cc280c6140fd0a0de850cf428000000006a0004d000428007f4006fa0067d0065e8036f40317a01abd013de80c2f40a57a060bd0595e8000000006a0004d000428003f40037a0032500312802e940184a017a500c52809a940794a06ca503b52827e941ad4a116a5000000000d40009a00085000528003f40037a002ed001b68039b4027da01a6d0113680a1b4060da03c6d02a3681b1b4198da0f26d0c63686c9b43e8da000000001a8001340010a000a5000768003f40037a003450022280671403c8a031c501b2280ef140838a04fc5032e281d7141438a0c5c506ae286171432b8a305c5000000000d40008a0004d000528003b4001fa001bd0031e8020f40287a0173d0189e813cf40ba7a06d3d03c9e81fcf419a7a0d93d0779e85f4f431a7a30d3d000000000d40008a0004d0003e800294001da006e5004f280339401fca01de5028728163940c1ca068e50447285e394391ca000000000a800134000fa000dd000768004740053a0059d009ce811e740d73a06f9d03bce822e7411f3a0d79d07dce86ee743973a000000000680008c00266001f3001b9800ecc00d66008b300f3980d9cc08ce6054b303e598299cc18966104b3000000000340002600041000f0800a840064200361003108019840134200c61007d08050840374204c21032d081d6840f8420dda10761087f684000000000d00009800084000fe000df000cf800cbc006de005ef00317801abc0185e00caf0078f8042bc0305e01b1f01337818c7c1863e0d31f0c98f8000000001a00013000108000fc000de000c9000c4800ba400612005a9002f48018a400e5200a09009d4807ea404c12027e901e148178240d8520b609000000000340002600021000148000fc000de000bb0006d800e6c009f60061b0034d801c6c0113600c1b0068d803bec0323601afb0108d80a06c07936042fb0364d81cbec1c5f6000000000680004c00042000290001d8000fc000de000d100088800e4400ae200671003788031c4019e201071009f88063c4050e2030f101df88103c40d7e2000000000680004400026000290001d8000fc000de0008f002e7801d3c0189e013cf00c2780793c03f9e0304f01b2780ef3c0c09e0664f0402783193c000000000d0000880004c0003e000290001d8003e400372003390031c8050e4030720303902e1c8180e4180721003900000000014000260001f0001b8000ec0008e000a7000b3800b9c013ce01be700ef3808f9c05fce035e702ff381cf9c3ffce37fe70000000000c000110004c8003e400372001d90011c800d64008b20073900f2c808964054b2036590332c81c96418cb20d2590892c8a496400000000060000480008000120000f0000a80006c000660004d000318001f4001ba0019d00161800cb40075a003ed002b680170c00dda00ced009b68063b403eda03b6d00000000001800012000100001f8001bc0019e000f7000cb8006dc0046e00317001ab80185c00cae0078f0042b802cdc0182e00d8f014c780c63c068ae03817030c781915c0d02e088170622b86115c608ae0000000003000024000200001f0001b8001900018800174000c2000650005a8002f40018a00105000a08009d40070a003f5002608013f4015fa00b75005e0803b0402eea03efd02fba81bbf40000000001800012000100000a00007c0006e0005d000368004340039a0027d001a6800e340089a0068d003be80323401afa0108d008be80793406c9a0388d01cbe8119340d11a0888d05326872234000000000600004800040000280001d0000f8000dc000d0000880007c0007200057000338002dc0018e00107000fb800a1c0130e00f8700ec380000000001800010000090000a0000740003e000370002380029c005ce005e7007f38000000000c000080000480003c000280001d0001e000130001d800001 / 2097152) []

theorem black_check : ((List.range 7).all fun m =>
    leads false [2^(2*(m+1)) + pairs (m+1)] [1] (List.replicate (wait (m+1)) true) blackPath) = true := by decide +kernel

theorem all_fit {W : Nat} {c : Nat → Bool} : ∀ v, Poss W c 0 v → ∃ z ∈ [1], Fits v z :=
  fun v _ => ⟨1, by simp, by simp [Fits, Nat.mod_one]⟩

theorem poss_restart {W : Nat} {c : Nat → Bool} {a : Nat} : ∀ {r v : Nat}, Poss W c (a+r) v → Poss W (fun k => c (a+k)) r v
  | 0, _, h => poss_lt h
  | _+1, _, ⟨u, e, h, g⟩ => ⟨u, e, poss_restart h, g⟩

/-- **A word opens a trap.** After the word `u` the first cells are in `last`, whatever was there before. -/
theorem opens {last : List Nat} {u : List Bool} {path : List (List Nat)} (h : leads false last [1] u path = true)
    {c : Nat → Bool} {q : Nat} (read : ∀ j, j < u.length → c (q+j) = u.getD j false) :
    ∀ v, Poss 40 c (q+u.length) v → ∃ z ∈ last, Fits v z := fun v hv =>
  (leads_spec h (c := fun r => c (q+r)) (q := 0) all_fit u.length (Nat.le_refl _) fun j hj => by
    rw [Nat.zero_add]; exact read j hj).2.1 rfl v (by rw [Nat.zero_add]; exact poss_restart hv)

/-- `wait m` black cells force the `2 m` cells `0101…01` to the right, whatever was there before. -/
theorem black_opens {m : Nat} (seven : m ≤ 7) {c : Nat → Bool} {q : Nat}
    (black : ∀ j, j < wait m → c (q+j) = true) : ∀ v, Poss 40 c (q+wait m) v → Fits v (2^(2*m) + pairs m) := by
  by_cases zero : m = 0
  · subst zero; intro v _; simp [Fits, pairs, Nat.mod_one]
  obtain ⟨n, rfl⟩ : ∃ n, m = n+1 := ⟨m-1, by omega⟩
  have h := List.all_eq_true.mp black_check n (List.mem_range.mpr (by omega))
  have := opens h (c := c) (q := q) fun j hj => by
    rw [List.length_replicate] at hj
    rw [black j hj]; simp [List.getD, hj]
  simpa using this

/-- A certificate for the pattern `word`, repeated: `phases` lists the groups that are possible at tick `0, 1, …`; after the last
phase comes the phase `back`. `starts` lists entries `(s, m)`: the repetition may begin at phase `s` after `wait m` black
cells; with `m = 0` it may begin beside any right side. -/
structure Cert where
  word : List Bool
  back : Nat
  phases : List (List Nat)
  starts : List (Nat × Nat)

/-- A certificate as a row of numbers: the word after a digit `1`, `back`, the number of digits and the digits of `phases`
(see `unpack`, the lowest digit is dropped), `starts`. The kernel reads such rows faster than the arguments of a function. -/
noncomputable def pack (r : Nat × Nat × Nat × Nat × List (Nat × Nat)) : Cert :=
  ⟨cells 30 r.1 [], r.2.1, unpack r.2.2.1 (r.2.2.2.1 / 2097152) [], r.2.2.2.2⟩

/-- The word `w`, `n` times. -/
def copies (w : List Bool) (n : Nat) : List Bool := (List.replicate n w).flatten

theorem copies_length (w : List Bool) (n : Nat) : (copies w n).length = n * w.length := by
  simp [copies, List.length_flatten]

theorem copies_getD (w : List Bool) : ∀ n j, j < n * w.length → (copies w n).getD j false = w.getD (j % w.length) false
  | 0, j, h => by omega
  | n+1, j, h => by
    rw [copies, List.replicate_succ, List.flatten_cons]
    by_cases k : j < w.length
    · rw [Nat.mod_eq_of_lt k]; simp [List.getD, List.getElem?_append_left k]
    · have := copies_getD w n (j - w.length) (by rw [Nat.succ_mul] at h; omega)
      rw [List.getD, List.getElem?_append_right (Nat.le_of_not_lt k), ← List.getD, ← copies, this,
        Nat.mod_eq_sub_mod (Nat.le_of_not_lt k)]

namespace Cert
variable (C : Cert)
def len : Nat := C.phases.length
def nx (t : Nat) : Nat := if Nat.blt (t+1) C.len then t+1 else C.back
def color (t : Nat) : Bool := C.word.getD (t % C.word.length) false
def at_ (t : Nat) : List Nat := C.phases.getD t []

/-- The phases lead around, and at white cells the nearest cell is decided; the entries are reached after black runs. -/
noncomputable def good : Bool := Nat.blt 0 C.word.length && Nat.blt C.back C.len &&
  Nat.beq ((C.len - C.back) % C.word.length) 0 &&
  leads true (C.at_ C.back) (C.at_ 0) ((copies C.word C.len).take C.len) (C.phases.tail ++ [C.at_ C.back]) &&
  C.starts.all fun s => Nat.blt s.1 C.len && Nat.ble s.2 7 && hit (C.at_ s.1) (pairs s.2) (2 * s.2)

/-- The phase after `k` ticks. -/
def go (C : Cert) (s : Nat) : Nat → Nat
  | 0 => s
  | k+1 => C.nx (go C s k)

variable {C}

theorem good_spec (h : C.good = true) : 0 < C.word.length ∧ C.back < C.len ∧ (C.len - C.back) % C.word.length = 0 ∧
    (∀ t, t < C.len → step (C.at_ (C.nx t)) (C.color t) (!C.color t) ((C.at_ t).headD 0 % 2) (C.at_ t) = true) ∧
    ∀ s ∈ C.starts, s.1 < C.len ∧ s.2 ≤ 7 ∧ hit (C.at_ s.1) (pairs s.2) (2 * s.2) = true := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := h
  have a : 0 < C.word.length := Nat.le_of_ble_eq_true a
  have b : C.back < C.len := Nat.le_of_ble_eq_true b
  refine ⟨a, b, Nat.eq_of_beq_eq_true c, fun t ht => ?_,
    fun s hs => ⟨Nat.le_of_ble_eq_true (e s hs).1.1, Nat.le_of_ble_eq_true (e s hs).1.2, (e s hs).2⟩⟩
  have many : C.len ≤ C.len * C.word.length := Nat.le_mul_of_pos_right _ a
  have l : ((copies C.word C.len).take C.len).length = C.len := by rw [List.length_take, copies_length]; omega
  have g := (leads_iff d).2 t (by omega)
  have w : ((copies C.word C.len).take C.len).getD t false = C.color t := by
    rw [List.getD, List.getElem?_take_of_lt ht, ← List.getD, copies_getD _ _ _ (by omega), color]
  have ne : C.phases ≠ [] := fun e => by rw [len, e] at ht; simp at ht
  have p : C.at_ 0 :: (C.phases.tail ++ [C.at_ C.back]) = C.phases ++ [C.at_ C.back] := by
    cases hp : C.phases with
    | nil => exact absurd hp ne
    | cons x l => simp [at_, hp]
  have now : (C.phases ++ [C.at_ C.back]).getD t [] = C.at_ t := by
    rw [List.getD, List.getElem?_append_left (show t < C.phases.length from ht)]; rfl
  have nxt : (C.phases ++ [C.at_ C.back]).getD (t+1) [] = C.at_ (C.nx t) := by
    unfold nx
    split
    · rename_i k
      rw [List.getD, List.getElem?_append_left (show t+1 < C.phases.length from Nat.le_of_ble_eq_true k)]; rfl
    · rename_i k
      have : ¬ t + 1 < C.len := fun l => k (Nat.ble_eq_true_of_le l)
      have e : t + 1 = C.phases.length := by unfold len at *; omega
      rw [List.getD, List.getElem?_append_right (by omega), e]; simp
  rw [w, p, now, nxt, Bool.true_and] at g
  exact g

theorem nx_spec (h : C.good = true) {t : Nat} (ht : t < C.len) : C.nx t < C.len ∧ C.nx t % C.word.length = (t+1) % C.word.length := by
  obtain ⟨_, b, d, _⟩ := good_spec h
  unfold nx
  split
  · rename_i k; exact ⟨Nat.le_of_ble_eq_true k, rfl⟩
  · rename_i k
    have : ¬ t + 1 < C.len := fun l => k (Nat.ble_eq_true_of_le l)
    refine ⟨b, ?_⟩
    rw [show t + 1 = C.back + (C.len - C.back) by omega, Nat.add_mod, d, Nat.add_zero, Nat.mod_mod]

theorem go_spec (h : C.good = true) {s : Nat} (hs : s < C.len) : ∀ k, C.go s k < C.len ∧ C.go s k % C.word.length = (s+k) % C.word.length
  | 0 => ⟨hs, rfl⟩
  | k+1 => by
    have ih := go_spec h hs k
    have n := nx_spec h ih.1
    exact ⟨n.1, by rw [go, n.2, Nat.add_mod, ih.2, ← Nat.add_mod]; rfl⟩

/-- One tick of the repetition. -/
theorem tick (h : C.good = true) {t q : Nat} (ht : t < C.len) {c : Nat → Bool} (now : c q = C.color t)
    (start : ∀ v, Poss 40 c q v → ∃ z ∈ C.at_ t, Fits v z) :
    (∀ v, Poss 40 c (q+1) v → ∃ z ∈ C.at_ (C.nx t), Fits v z) ∧ (c q = false → Decides 40 c q) := by
  have s := (good_spec h).2.2.2.1 t ht
  rw [← now] at s
  have r := step_poss s start
  exact ⟨r.1, fun white => r.2 (by rw [white]; rfl)⟩

end Cert

/-- Along the repetition the first cells stay in the certificate, and the right neighbor is decided at white cells. -/
theorem stays {C : Cert} (h : C.good = true) {c : Nat → Bool} {q s : Nat} (hs : s < C.len)
    (start : ∀ v, Poss 40 c q v → ∃ z ∈ C.at_ s, Fits v z) :
    ∀ k, (∀ j, j < k → c (q+j) = C.color (s+j)) → (∀ v, Poss 40 c (q+k) v → ∃ z ∈ C.at_ (C.go s k), Fits v z) ∧
      (c (q+k) = C.color (s+k) → c (q+k) = false → Decides 40 c (q+k)) := by
  intro k
  have col : ∀ k, C.color (s+k) = C.color (C.go s k) := fun k => by rw [Cert.color, Cert.color, (Cert.go_spec h hs k).2]
  have run : ∀ k, (∀ j, j < k → c (q+j) = C.color (s+j)) → ∀ v, Poss 40 c (q+k) v → ∃ z ∈ C.at_ (C.go s k), Fits v z := by
    intro k
    induction k with
    | zero => intro _; exact start
    | succ k ih =>
      intro read
      exact (Cert.tick h (Cert.go_spec h hs k).1 (by rw [read k (by omega), col]) (ih fun j hj => read j (by omega))).1
  exact fun read => ⟨run k read, fun now => (Cert.tick h (Cert.go_spec h hs k).1 (now.trans (col k)) (run k read)).2⟩

/-- **Pieces of trapped patterns between black runs.** `F` is a list of patterns with certificates. Take any column `i` of any
configuration with a leftmost black cell. Suppose that from some tick `T` on every white cell of the column lies in a piece
that begins right after a run of `wait m` black cells and copies a pattern of `F`, repeated, from one of its entries `(s, m)`.
Then the column is not eventually periodic. The pieces can have any lengths and the patterns can change from piece to piece. -/
theorem no_period_of_pieces {F : List Cert} (good : ∀ C ∈ F, C.good = true) {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) (T : Nat)
    (pieces : ∀ t, T ≤ t → evol x t i = false → ∃ C ∈ F, ∃ s m, (s, m) ∈ C.starts ∧ ∃ q k, t = q+wait m+k ∧
      (∀ j, j < wait m → evol x (q+j) i = true) ∧ ∀ j, j ≤ k → evol x (q+wait m+j) i = C.color (s+j)) :
    ¬ ∃ P U, 0 < P ∧ ∀ t, U ≤ t → evol x (t + P) i = evol x t i := by
  refine no_period_of_decided hlo hzero i (W := 40) (by decide) 0 T fun t ht white => ?_
  simp only [Nat.zero_add] at white ⊢
  obtain ⟨C, hC, s, m, hs, q, k, rfl, black, read⟩ := pieces t ht white
  obtain ⟨lt, seven, ht⟩ := (Cert.good_spec (good C hC)).2.2.2.2 _ hs
  refine (stays (good C hC) lt (c := fun r => evol x r i) (q := q+wait m) (fun v hv => ?_) k
    fun j hj => read j (by omega)).2 (read k (Nat.le_refl _)) white
  have fit := black_opens seven (c := fun r => evol x r i) black v hv
  have l : (2^(2*m) + pairs m).log2 = 2*m := by
    have : ∀ m, m < 8 → (2^(2*m) + pairs m).log2 = 2*m := by decide +kernel
    exact this m (by omega)
  have low := fits_low fit
  rw [l, Nat.add_sub_cancel_left] at low
  exact hit_spec ht fun j hj => low_bits low hj

/-! ### Blocks that can follow each other in any order -/

/-- `2^10 + 0101010101`: the ten nearest cells are `0101010101`. This is the state between two blocks. -/
def hub : List Nat := [2^10 + pairs 5]

/-- The block `word^n joint` with at least `low` copies. `loop` certifies the copies, `exits` the joint after `0, 1, …` copies
(as far as the certificate distinguishes them). -/
structure Block where
  loop : Cert
  low : Nat
  joint : List Bool
  exits : List (List (List Nat))

/-- A block as a row of numbers: the word, `back` and the phases of the copies as for `pack`, `low`, the joint after a digit `1`,
and `exits`, each written as the phases are. -/
noncomputable def packBlock (r : Nat × Nat × Nat × Nat × Nat × Nat × List (Nat × Nat)) : Block :=
  ⟨pack (r.1, r.2.1, r.2.2.1, r.2.2.2.1, []), r.2.2.2.2.1, cells 120 r.2.2.2.2.2.1 [],
    r.2.2.2.2.2.2.map fun y => unpack y.1 (y.2 / 2097152) []⟩

namespace Block
noncomputable def good (B : Block) : Bool :=
  B.loop.good && hit (B.loop.at_ 0) (pairs 5) 10 && Nat.ble (B.low * B.loop.word.length) B.loop.back &&
  (List.range B.loop.len).all fun k => Nat.blt k B.low || Nat.ble B.loop.len (k * B.loop.word.length) ||
    leads true hub (B.loop.at_ (k * B.loop.word.length)) B.joint (B.exits.getD k [])

/-- The cells of the block with `n` copies. -/
def text (B : Block) (n : Nat) : List Bool := copies B.loop.word n ++ B.joint
end Block

/-- Before the cycle the phase counts the ticks. -/
theorem go_early {C : Cert} : ∀ k, k < C.len → C.go 0 k = k
  | 0, _ => rfl
  | k+1, hk => by
    rw [Cert.go, go_early k (by omega), Cert.nx, ite_eq_left (show Nat.blt (k+1) C.len = true from Nat.ble_eq_true_of_le hk)]

/-- The first `m` phases are left after `m` ticks for ever, if they lie before the cycle. -/
theorem go_low {C : Cert} (h : C.good = true) {m : Nat} (hm : m ≤ C.back) : ∀ k, m ≤ k → m ≤ C.go 0 k := by
  have b := (Cert.good_spec h).2.1
  intro k hk
  induction k with
  | zero => exact hk
  | succ k ih =>
    by_cases e : k + 1 < C.len
    · rw [go_early _ e]; exact hk
    · rw [Cert.go, Cert.nx]
      split
      · have := ih (by omega); omega
      · exact hm

/-- One block, from hub to hub. -/
theorem block_spec {B : Block} (h : B.good = true) {c : Nat → Bool} {q n : Nat} (hn : B.low ≤ n)
    (start : ∀ v, Poss 40 c q v → ∃ z ∈ hub, Fits v z) {k : Nat} (hk : k ≤ (B.text n).length)
    (read : ∀ j, j < k → c (q+j) = (B.text n).getD j false) :
    (k = (B.text n).length → ∀ v, Poss 40 c (q+k) v → ∃ z ∈ hub, Fits v z) ∧
    (k < (B.text n).length → c (q+k) = (B.text n).getD k false → c (q+k) = false → Decides 40 c (q+k)) := by
  simp only [Block.good, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨⟨g, h0⟩, hl⟩, ex⟩ := h
  have hl := Nat.le_of_ble_eq_true hl
  obtain ⟨p0, blt, _⟩ := Cert.good_spec g
  have l0 : 0 < B.loop.len := by omega
  have start' : ∀ v, Poss 40 c q v → ∃ z ∈ B.loop.at_ 0, Fits v z := fun v hv => by
    obtain ⟨z, hz, fit⟩ := start v hv
    obtain rfl : z = 2^10 + pairs 5 := by simpa [hub] using hz
    have low := fits_low fit
    have ten : (2^10 + pairs 5).log2 = 10 := by decide +kernel
    rw [ten] at low
    exact hit_spec h0 fun j hj => low_bits (low.trans (by decide)) hj
  have len : (B.text n).length = n * B.loop.word.length + B.joint.length := by
    rw [Block.text, List.length_append, copies_length]
  have front : ∀ j, j < n * B.loop.word.length → (B.text n).getD j false = B.loop.color (0+j) := fun j hj => by
    rw [Block.text, List.getD, List.getElem?_append_left (by rw [copies_length]; exact hj), ← List.getD, copies_getD _ _ _ hj,
      Cert.color, Nat.zero_add]
  have rear : ∀ j, (B.text n).getD (n * B.loop.word.length + j) false = B.joint.getD j false := fun j => by
    rw [Block.text, List.getD, List.getElem?_append_right (by rw [copies_length]; omega), copies_length, Nat.add_sub_cancel_left]; rfl
  by_cases inside : k < n * B.loop.word.length
  · exact ⟨fun e => by omega, fun _ now => (stays g l0 start' k fun j hj => by rw [read j hj, front j (by omega)]).2
      (now.trans (front k inside))⟩
  · obtain ⟨r, rfl⟩ : ∃ r, k = n * B.loop.word.length + r := ⟨k - n * B.loop.word.length, by omega⟩
    have s := Cert.go_spec g l0 (n * B.loop.word.length)
    rw [Nat.zero_add, Nat.mul_mod_left] at s
    have big : B.low * B.loop.word.length ≤ B.loop.go 0 (n * B.loop.word.length) := go_low g hl _ (Nat.mul_le_mul_right _ hn)
    obtain ⟨e, he⟩ : ∃ e, B.loop.go 0 (n * B.loop.word.length) = e * B.loop.word.length :=
      ⟨_, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero s.2)).symm⟩
    rw [he] at s big
    have exit : leads true hub (B.loop.at_ (e * B.loop.word.length)) B.joint (B.exits.getD e []) = true := by
      have : e ≤ e * B.loop.word.length := Nat.le_mul_of_pos_right _ p0
      rcases ex e (by omega) with (e | e) | e
      · have := Nat.le_of_mul_le_mul_right big p0
        have := Nat.le_of_ble_eq_true e; omega
      · have := Nat.le_of_ble_eq_true e; omega
      · exact e
    have r := leads_spec exit (c := c) (q := q + n * B.loop.word.length)
      (by rw [← he]; exact (stays g l0 start' _ fun j hj => by rw [read j (by omega), front j hj]).1) r (by omega) fun j hj => by
        rw [Nat.add_assoc, read _ (by omega), rear]
    rw [Nat.add_assoc] at r
    exact ⟨fun e => r.2.1 (by omega), fun hk now white => r.2.2 rfl (by omega) (by rw [← rear, ← now, white]) white⟩

/-- The cells of a sequence of blocks `(B, n)`. -/
def mix (l : List (Block × Nat)) : List Bool := (l.map fun b => b.1.text b.2).flatten

theorem mix_spec {F : List Block} (good : ∀ B ∈ F, B.good = true) {c : Nat → Bool} : ∀ {l : List (Block × Nat)} {q : Nat},
    (∀ b ∈ l, b.1 ∈ F ∧ b.1.low ≤ b.2) → (∀ v, Poss 40 c q v → ∃ z ∈ hub, Fits v z) → ∀ k, k < (mix l).length →
    (∀ j, j ≤ k → c (q+j) = (mix l).getD j false) → c (q+k) = false → Decides 40 c (q+k)
  | [], _, _, _, k, hk, _, _ => by simp [mix] at hk
  | b :: l, q, all, start, k, hk, read, white => by
    have hb := all b (by simp)
    have cut : mix (b :: l) = b.1.text b.2 ++ mix l := by simp [mix]
    rw [cut] at hk read
    have front : ∀ j, j < (b.1.text b.2).length → (b.1.text b.2 ++ mix l).getD j false = (b.1.text b.2).getD j false := fun j hj => by
      rw [List.getD, List.getElem?_append_left hj]; rfl
    by_cases inside : k < (b.1.text b.2).length
    · exact (block_spec (good _ hb.1) hb.2 start (Nat.le_of_lt inside) fun j hj => by
        rw [read j (by omega), front j (by omega)]).2 inside ((read k (Nat.le_refl _)).trans (front k inside)) white
    · obtain ⟨r, rfl⟩ : ∃ r, k = (b.1.text b.2).length + r := ⟨k - (b.1.text b.2).length, by omega⟩
      have next := (block_spec (good _ hb.1) hb.2 start (Nat.le_refl _) fun j hj => by
        rw [read j (by omega), front j hj]).1 rfl
      rw [← Nat.add_assoc] at white ⊢
      refine mix_spec good (fun b hb => all b (List.mem_cons_of_mem _ hb)) next r ?_ (fun j hj => ?_) white
      · rw [List.length_append] at hk; omega
      · rw [Nat.add_assoc, read _ (by omega), List.getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; rfl

/-- **Blocks in any order.** `F` is a list of certified blocks `word^n joint`. The word `entry` leads, from any right side, to
the state between blocks. Suppose column `i` of a configuration with a leftmost black cell reads `entry` from tick `q` on and
after that a sequence of blocks of `F`, in any order, each with any number `n ≥ low` of copies (`mix`; the condition is on every
beginning of what follows, so a block may also repeat forever). Then the column is not eventually periodic. -/
theorem no_period_of_blocks {F : List Block} (good : ∀ B ∈ F, B.good = true) {entry : List Bool} {path : List (List Nat)}
    (start : leads false hub [1] entry path = true) {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) (q : Nat) (first : ∀ j, j < entry.length → evol x (q+j) i = entry.getD j false)
    (blocks : ∀ N, ∃ l : List (Block × Nat), (∀ b ∈ l, b.1 ∈ F ∧ b.1.low ≤ b.2) ∧ N ≤ (mix l).length ∧
      ∀ j, j < N → evol x (q+entry.length+j) i = (mix l).getD j false) :
    ¬ ∃ P U, 0 < P ∧ ∀ t, U ≤ t → evol x (t + P) i = evol x t i := by
  refine no_period_of_decided hlo hzero i (W := 40) (by decide) 0 (q+entry.length) fun t ht white => ?_
  simp only [Nat.zero_add] at white ⊢
  obtain ⟨k, rfl⟩ : ∃ k, t = q+entry.length+k := ⟨t - (q+entry.length), by omega⟩
  obtain ⟨l, all, hl, read⟩ := blocks (k+1)
  exact mix_spec good (c := fun r => evol x r i) all (opens start (c := fun r => evol x r i) first) k (by omega)
    (fun j hj => read j (by omega)) white

/-! ### Runs -/

/-- The last color and the length of its run, after more cells; `none` when a run gets longer than `m`. -/
def lim (m : Nat) : Bool × Nat → List Bool → Option (Bool × Nat)
  | s, [] => some s
  | s, c :: w => if c = s.1 then (if s.2 < m then lim m (c, s.2+1) w else none) else lim m (c, 1) w

theorem lim_append {m : Nat} : ∀ {u v : List Bool} {s : Bool × Nat}, lim m s (u ++ v) = (lim m s u).bind fun t => lim m t v
  | [], _, _ => rfl
  | c :: u, v, s => by
    simp only [List.cons_append, lim]
    split
    · split
      · exact lim_append
      · rfl
    · exact lim_append

theorem lim_run {m : Nat} : ∀ {w : List Bool} {s t : Bool × Nat} {r : Nat}, lim m s w = some t → s.2 ≤ m → r ≤ w.length →
    (∀ j, j < r → w.getD j false = s.1) → s.2 + r ≤ m
  | _, _, _, 0, _, h, _, _ => h
  | [], _, _, r+1, _, _, h, _ => by simp at h
  | c :: w, s, t, r+1, h, hm, hr, eq => by
    have e : c = s.1 := by simpa using eq 0 (by omega)
    simp only [lim, ite_eq_left e] at h
    split at h
    · have := lim_run (r := r) h (by show s.2 + 1 ≤ m; omega) (by simpa using hr) fun j hj => by
        have := eq (j+1) (by omega); rw [e]; simpa using this
      have : s.2 + 1 + r ≤ m := this
      omega
    · contradiction

/-- If no run gets longer than `m`, there are no `m + 1` equal cells in a row. -/
theorem lim_spec {m : Nat} (hm : 1 ≤ m) : ∀ {w : List Bool} {s t : Bool × Nat}, lim m s w = some t → ∀ k, k + (m+1) ≤ w.length → ∀ c,
    ¬ ∀ j, j < m+1 → w.getD (k+j) false = c
  | [], _, _, _, k, h, _ => by simp at h
  | d :: w, s, t, h, k, hk, c => by
    intro eq
    have rest : ∃ s', s'.1 = d ∧ 1 ≤ s'.2 ∧ s'.2 ≤ m ∧ lim m s' w = some t := by
      simp only [lim] at h
      split at h
      · split at h
        · exact ⟨_, rfl, by show 1 ≤ s.2+1; omega, by show s.2+1 ≤ m; omega, h⟩
        · contradiction
      · exact ⟨_, rfl, Nat.le_refl _, hm, h⟩
    obtain ⟨s', e, one, le, h'⟩ := rest
    cases k with
    | zero =>
      have e0 : d = c := by simpa using eq 0 (by omega)
      have := lim_run (r := m) h' le (by simpa using hk) fun j hj => by
        have := eq (j+1) (by omega); rw [e, e0]; simpa using this
      omega
    | succ k =>
      refine lim_spec hm h' k (by simp at hk; omega) c fun j hj => ?_
      have := eq j hj
      rw [show k + 1 + j = (k+j)+1 by omega] at this
      simpa using this

/-- The block starts with a white cell, ends with a black one, has at least one copy, and has no run longer than `m`. -/
def Block.short (m : Nat) (B : Block) : Bool :=
  B.loop.word.head? == some false && Nat.ble 1 B.low &&
  match lim m (true, m) B.loop.word with
  | none => false
  | some s => lim m s B.loop.word == some s && ((lim m s B.joint).map (·.1)) == some true

theorem lim_copies {m : Nat} {w : List Bool} {s : Bool × Nat} (h : lim m s w = some s) : ∀ n, lim m s (copies w n) = some s
  | 0 => rfl
  | n+1 => by rw [copies, List.replicate_succ, List.flatten_cons, lim_append, h]; exact lim_copies h n

theorem short_text {m : Nat} {B : Block} (h : B.short m = true) {n : Nat} (hn : B.low ≤ n) (r : Nat) :
    ∃ r', lim m (true, r) (B.text n) = some (true, r') := by
  simp only [Block.short, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h0, h1⟩, h⟩ := h
  have h1 := Nat.le_of_ble_eq_true h1
  obtain ⟨n, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  split at h
  · contradiction
  · rename_i s hs
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have first : lim m (true, r) B.loop.word = some s := by
      rw [← hs]
      cases hw : B.loop.word with
      | nil => rw [hw] at h0; simp at h0
      | cons c w => rw [hw] at h0; obtain rfl : c = false := by simpa using h0
                    simp [lim]
    obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.mp h.2
    refine ⟨t.2, ?_⟩
    rw [Block.text, copies, List.replicate_succ, List.flatten_cons, lim_append, lim_append, first]
    simp only [Option.bind_some]
    rw [← copies, lim_copies h.1, Option.bind_some, ht, ← e]

/-- A sequence of short blocks has no run longer than `m`. -/
theorem short_mix {m : Nat} {F : List Block} (short : ∀ B ∈ F, B.short m = true) : ∀ {l : List (Block × Nat)} (r : Nat),
    (∀ b ∈ l, b.1 ∈ F ∧ b.1.low ≤ b.2) → ∃ r', lim m (true, r) (mix l) = some (true, r')
  | [], r, _ => ⟨r, rfl⟩
  | b :: l, r, all => by
    have hb := all b (by simp)
    obtain ⟨s, hs⟩ := short_text (short _ hb.1) hb.2 r
    obtain ⟨t, ht⟩ := short_mix short s (l := l) fun b hb => all b (List.mem_cons_of_mem _ hb)
    refine ⟨t, ?_⟩
    rw [show mix (b :: l) = b.1.text b.2 ++ mix l by simp [mix], lim_append, hs]
    exact ht

end Ruliology.CellularAutomata.Rule30PrefixTraps
