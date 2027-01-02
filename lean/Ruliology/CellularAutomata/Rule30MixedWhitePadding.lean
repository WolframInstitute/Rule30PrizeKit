module

public import Ruliology.CellularAutomata.Rule30LinearWhitePadding
public import Ruliology.CellularAutomata.Rule30Certificates.LinearWhitePaddingTen

/-!
# White padding with freely mixed endings: `17 N / 2 + 38` white ticks

A repeating list of blocks `0^r u` is excluded if every `u` has at most `N` cells and every `r` is at least `17 N / 2 + 38`, for `2 ≤ N ≤ 300`
(`excluded_blocks`). The endings and the white runs may all be different. For at most ten cells `48` white ticks are enough (`excluded_ten`).

**Proof.** From eleven cells on this is `excluded_of_clears` of `Rule30LinearWhitePadding`. For at most ten cells the sets of all strips beside the
column are followed, without stored data. A first check bounds how long the neighbor can stay white after a block (`clears_short`), so it is black for
some ticks before the next block. With this known, a second check gives an earlier black tick, and so on (`black_step`), until the neighbor was black
for so long that the column fixes the readings (`excluded_of_forced`). Masked Jen then excludes the column.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30MixedWhitePadding
open Rule30StripTrees Rule30LinearWhitePadding Rule30FastImage
open Rule30Certificates.LinearWhitePadding

/-! ### No wide black row -/

section
variable {z : Int → Bool}

/-- The cells `m, …, 0` of the row `f` are the bits `r` of the numbers `ys`. -/
def Tab (r : Nat) (f : Nat → Bool) : Nat → List Nat → Prop
  | 0, ys => ∃ y, ys = [y] ∧ y.testBit r = f 0
  | m+1, ys => ∃ y ys', ys = y :: ys' ∧ y.testBit r = f (m+1) ∧ Tab r f m ys'

theorem Tab.get {r : Nat} {f : Nat → Bool} : ∀ {m : Nat} {ys : List Nat}, Tab r f m ys → ∀ j, j ≤ m → (ys.getD (m-j) 0).testBit r = f j
  | 0, _, ⟨y, e, h⟩, j, hj => by obtain rfl : j = 0 := by omega
                                 subst e; simpa using h
  | m+1, _, ⟨y, ys', e, h, t⟩, j, hj => by
    subst e
    by_cases hm : j = m+1
    · subst hm; simpa using h
    · rw [show m+1-j = m-j+1 by omega]; simpa using t.get j (by omega)

theorem Tab.scan {r : Nat} {f g : Nat → Bool} (hb : ∀ k, f k = xor (g (k+1)) (f (k+1) || f (k+2))) : ∀ {m : Nat} {ys : List Nat} {p q : Nat},
    Tab r g m ys → p.testBit r = f (m+1) → q.testBit r = f m → Tab r f m (q :: scan p q ys)
  | 0, _, p, q, ⟨y, e, _⟩, _, hq => by subst e; exact ⟨q, by simp [Rule30Certificates.LinearWhitePadding.scan], hq⟩
  | m+1, _, p, q, ⟨y, ys', e, h, t⟩, hp, hq => by
    subst e
    obtain ⟨y', ys'', e⟩ : ∃ y' ys'', ys' = y' :: ys'' := by
      cases m with
      | zero => obtain ⟨y, e, _⟩ := t; exact ⟨y, [], e⟩
      | succ m => obtain ⟨y, l, e, _⟩ := t; exact ⟨y, l, e⟩
    subst e
    refine ⟨q, _, rfl, hq, ?_⟩
    rw [Rule30Certificates.LinearWhitePadding.scan]
    exact Tab.scan hb t hq (by rw [Nat.testBit_xor, Nat.testBit_or, h, hp, hq, hb m, Bool.or_comm])

theorem member_sound {n m r : Nat} {f : Nat → Bool} {ys : List Nat} (t : Tab r f m ys) (hr : r < 2^n) : ∀ {k S : Nat}, k ≤ m →
    S.testBit (code (fun j => f (j+1)) k) = true → (member n m ys k S).testBit r = true
  | 0, S, _, h => by
    rw [member, ite_eq_left (by simpa [code] using h), testBit_fullSet]; exact decide_eq_true hr
  | k+1, S, hk, h => by
    have h0 : Nat.beq S 0 = false := by
      cases S with
      | zero => simp at h
      | succ S => rfl
    have hc := t.get (k+1) hk
    have lt := code_size (fun j => f (j+1)) k
    rw [member, h0, Bool.cond_false, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, hc, testBit_fullSet, decide_eq_true hr]
    rw [code] at h
    cases c : f (k+1)
    · rw [c, Bool.toNat_false, Nat.zero_shiftLeft, Nat.or_zero] at h
      have := member_sound t hr (k := k) (S := S % 2^(2^k)) (by omega) (by rw [Nat.testBit_mod_two_pow, h]; simpa using lt)
      simp [this]
    · rw [c, Bool.toNat_true, Nat.one_shiftLeft, Nat.or_comm,
        show 2^k ||| code (fun j => f (j+1)) k = 2^k + code (fun j => f (j+1)) k by simpa using (Nat.two_pow_add_eq_or_of_lt lt 1).symm] at h
      have := member_sound t hr (k := k) (S := S >>> 2^k) (by omega) (by rw [Nat.testBit_shiftRight]; exact h)
      simp [this]

theorem dies_sound {l K S B T r E : Nat} (hr : r < 2^(2*T)) (hT : T ≤ E+l)
    (hbit : ∀ t, t < T → r.testBit (2*t) = side z (E+l-(t+1)) (B+t+1) ∧ r.testBit (2*t+1) = side z (E+l-(t+1)) (B+t))
    (hE : side z E 0 = true) (hw : ∀ t, l < t → t ≤ T → side z (E+l-t) 0 = false) (hS : InS z K (E+l-T) S) :
    ∀ c t ys A, t+c = T → Tab r (side z (E+l-t)) (B+t) ys → A.testBit r = true → dies (2*T) l K S c t (B+t) ys A = true → False
  | c, t, ys, A, hc, tab, hA, ok => by
    have al : (alive (2*T) l t (B+t) ys A).testBit r = true := by
      have h0 := tab.get 0 (by omega)
      rw [Nat.sub_zero] at h0
      unfold alive
      split
      · exact hA
      split
      · rename_i h; subst h
        rw [Nat.testBit_and, hA, h0, show E+t-t = E by omega, hE]; rfl
      · rw [Nat.testBit_and, Nat.testBit_xor, hA, h0, hw t (by omega) (by omega), testBit_fullSet, decide_eq_true hr]; rfl
    cases c with
    | zero =>
      obtain rfl : t = T := by omega
      rw [dies, Bool.and_eq_true] at ok
      have := congrArg (fun n => n.testBit r) (Nat.eq_of_beq_eq_true ok.2)
      simp only [Nat.testBit_and, al, member_sound tab hr (Nat.le_of_ble_eq_true ok.1) hS, Nat.zero_testBit] at this
      cases this
    | succ c =>
      rw [dies] at ok
      obtain ⟨h1, h2⟩ := hbit t (by omega)
      have p : (bm (2*t) (2*T)).testBit r = side z (E+l-(t+1)) (B+t+1) := by rw [testBit_bm, decide_eq_true hr, Bool.true_and, h1]
      have q : (bm (2*t+1) (2*T)).testBit r = side z (E+l-(t+1)) (B+t) := by rw [testBit_bm, decide_eq_true hr, Bool.true_and, h2]
      refine dies_sound hr hT hbit hE hw hS c (t+1) _ _ (by omega) ⟨_, _, rfl, p, ?_⟩ al ok
      refine Tab.scan (fun k => ?_) tab p q
      have := (side_east z).back (E+l-(t+1)) k
      rwa [show E+l-(t+1)+1 = E+l-t by omega] at this

theorem near_cell {K : Nat} (hK : 0 < K) (t : Nat) : (code (fun k => side z t (k+1)) K).testBit 0 = side z t 1 := by
  rw [code_bit, decide_eq_true hK]; rfl

theorem black0_sound {K t S : Nat} (hK : 0 < K) (h : black0 K S = true) (hS : InS z K t S) : side z t 1 = true := by
  have := congrArg (fun n => n.testBit (code (fun k => side z t (k+1)) K)) (Nat.eq_of_beq_eq_true h)
  simp only [Nat.testBit_and, Nat.testBit_xor, show S.testBit _ = true from hS, testBit_fullSet, testBit_bm, near_cell hK,
    decide_eq_true (code_lt z K t), Nat.zero_testBit] at this
  simpa using this

theorem white0_sound {K t S : Nat} (hK : 0 < K) (h : white0 K S = true) (hS : InS z K t S) : side z t 1 = false := by
  have := congrArg (fun n => n.testBit (code (fun k => side z t (k+1)) K)) (Nat.eq_of_beq_eq_true h)
  simp only [Nat.testBit_and, show S.testBit _ = true from hS, testBit_bm, near_cell hK, decide_eq_true (code_lt z K t), Nat.zero_testBit] at this
  simpa using this

theorem settles_sound {K : Nat} (hK : 0 < K) : ∀ {f S t t' m : Nat}, settles K f S = true → InS z K t S → InS z K t' S →
    (∀ s, s < m → side z (t+s) 0 = false ∧ side z (t'+s) 0 = false) → ∀ s, s < m → side z (t'+s) 1 = side z (t+s) 1
  | 0, _, _, _, _, h, _, _, _, _, _ => by simp [settles] at h
  | f+1, S, t, t', m, h, h1, h2, hw, s, hs => by
    rw [settles, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h, ih⟩
    · rw [side_stays (black0_sound hK h h1) s fun i hi => (hw i (by omega)).1,
        side_stays (black0_sound hK h h2) s fun i hi => (hw i (by omega)).2]
    · cases s with
      | zero => exact (white0_sound hK h h2).trans (white0_sound hK h h1).symm
      | succ s =>
        have := settles_sound hK (m := m-1) ih (h1.step (hw 0 (by omega)).1) (h2.step (hw 0 (by omega)).2) (fun s hs => by
          have := hw (s+1) (by omega)
          rwa [show t+1+s = t+(s+1) by omega, show t'+1+s = t'+(s+1) by omega]) s (by omega)
        rwa [show t+1+s = t+(s+1) by omega, show t'+1+s = t'+(s+1) by omega] at this

theorem forced_sound {K f : Nat} (hK : 0 < K) : ∀ {n S t t' m : Nat}, forced K f n S = true → InS z K t S → InS z K t' S →
    (∀ s, side z (t'+s) 0 = side z (t+s) 0) → (∀ s, n ≤ s → s < m → side z (t+s) 0 = false) →
      ∀ s, s < m → side z (t+s) 0 = false → side z (t'+s) 1 = side z (t+s) 1
  | 0, _, _, _, _, h, h1, h2, hc, hw, s, hs, _ =>
    settles_sound hK h h1 h2 (fun s hs => ⟨hw s (by omega) hs, (hc s).trans (hw s (by omega) hs)⟩) s hs
  | n+1, S, t, t', m, h, h1, h2, hc, hw, s, hs, h0 => by
    rw [forced, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true] at h
    obtain ⟨h, ht, hf⟩ := h
    cases s with
    | zero =>
      rcases h with h | h
      · exact (black0_sound hK h h2).trans (black0_sound hK h h1).symm
      · exact (white0_sound hK h h2).trans (white0_sound hK h h1).symm
    | succ s =>
      have ok : forced K f n (fimage K (side z t 0) S) = true := by cases side z t 0 <;> assumption
      have := forced_sound hK (m := m-1) ok (h1.step rfl) (h2.step (hc 0)) (fun s => by
        have := hc (s+1)
        rwa [show t+1+s = t+(s+1) by omega, show t'+1+s = t'+(s+1) by omega]) (fun s a b => by
        have := hw (s+1) (by omega) (by omega)
        rwa [show t+1+s = t+(s+1) by omega]) s (by omega) (by rwa [show t+1+s = t+(s+1) by omega])
      rwa [show t+1+s = t+(s+1) by omega, show t'+1+s = t'+(s+1) by omega] at this

/-- No row before a wide black row fits the strips `S`, `i` ticks before the block. -/
theorem no_black {E l i K S B : Nat} (hl : l+i ≤ E+l) (_ : i ≤ E) (hw : ∀ t, E ≤ t+i → t < E → side z t 0 = false) (hb : side z E 0 = true)
    (hS : InS z K (E-i) S) (row : ∀ k, k ≤ B → side z (E+l) k = true)
    (ok : dies (2*(l+i)) l K S (l+i) 0 B (List.replicate (B+1) (Rule30StripCertificates.fullSet (2*(l+i)))) (Rule30StripCertificates.fullSet (2*(l+i))) = true) :
    False := by
  let g : Nat → Bool := fun j => if j % 2 = 0 then side z (E+l-(j/2+1)) (B+j/2+1) else side z (E+l-(j/2+1)) (B+j/2)
  have hr := code_size g (2*(l+i))
  refine dies_sound (z := z) (E := E) (B := B) hr (by omega) (fun t ht => ⟨?_, ?_⟩) hb (fun t h1 h2 => hw _ (by omega) (by omega)) ?_
    (l+i) 0 _ _ (by omega) ?_ (by rw [testBit_fullSet]; exact decide_eq_true hr) ok
  · rw [code_bit, decide_eq_true (by omega : 2*t < 2*(l+i)), Bool.true_and]
    simp [g]
  · rw [code_bit, decide_eq_true (by omega : 2*t+1 < 2*(l+i)), Bool.true_and]
    simp only [g]
    rw [ite_eq_right (by omega), show (2*t+1)/2 = t by omega]
  · rwa [show E+l-(l+i) = E-i by omega]
  · have : ∀ m, m ≤ B → Tab (code g (2*(l+i))) (side z (E+l-0)) m (List.replicate (m+1) (Rule30StripCertificates.fullSet (2*(l+i)))) := fun m => by
      have cell : ∀ k, k ≤ B → (Rule30StripCertificates.fullSet (2*(l+i))).testBit (code g (2*(l+i))) = side z (E+l-0) k := fun k hk => by
        rw [testBit_fullSet, decide_eq_true hr, Nat.sub_zero, row k hk]
      induction m with
      | zero => exact fun hm => ⟨_, rfl, cell 0 hm⟩
      | succ m ih => exact fun hm => ⟨_, _, List.replicate_succ, cell _ hm, ih (by omega)⟩
    exact this B (Nat.le_refl _)

/-- **Short blocks**, from `clear`. -/
theorem clears_short {N R B : Nat} {p : Nat → Nat × Nat × Nat} (ok : ∀ l, l < N → clear B l (p l) = true)
    (hp : ∀ l, l < N → (p l).2.1 + (p l).2.2 ≤ R) : Clears N R B := fun z E l hE hl hw hb row => by
  have ok := ok l hl
  have hp := hp l hl
  generalize p l = p at ok hp
  obtain ⟨K, h, i⟩ := p
  simp only at hp
  have mem := strips_mem (z := z) (s := E-i-h) K h fun q hq => hw _ (by omega) (by omega)
  rw [show E-i-h+h = E-i by omega] at mem
  exact no_black (i := i) (by omega) (by omega) (fun t h1 h2 => hw _ (by omega) (by omega)) hb mem row ok

/-- Every strip is possible. -/
theorem all_mem (K t : Nat) : InS z K t (Rule30StripCertificates.fullSet K) := by
  unfold InS; rw [testBit_fullSet]; exact decide_eq_true (code_lt z K t)

/-! ### Improving the black time step by step -/

theorem roll_mem {K t S : Nat} (h : InS z K t S) : ∀ n, (∀ i, i < n → side z (t+i) 0 = false) → InS z K (t+n) (roll K S n)
  | 0, _ => h
  | n+1, hw => (roll_mem h n fun i hi => hw i (by omega)).step (hw n (by omega))

/-- The strips before a block, if the neighbor was black for the last `a` of `R` white ticks. -/
theorem entering_mem {N R E l E' a K i : Nat} (b : Block (side z · 0) N R E l E') (ha : a ≤ R) (w : Held z a E) (hK : 0 < K) (hi : i ≤ a) :
    InS z K (E-i) (entering K R a i) := by
  have he := b.early
  have h1 := roll_mem (all_mem K (E-R)) (R-a) fun j hj => b.before _ (by omega) (by omega)
  rw [show E-R+(R-a) = E-a by omega] at h1
  have h2 : InS z K (E-a) (Rule30Certificates.LinearWhitePadding.roll K (Rule30StripCertificates.fullSet K) (R-a) &&& bm 0 K) := by
    unfold InS at *
    rw [Nat.testBit_and, testBit_bm, near_cell hK, decide_eq_true (code_lt z K _), w.black _ (by omega) (by omega), h1]; rfl
  have h3 := roll_mem h2 (a-i) fun j hj => b.before _ (by omega) (by omega)
  rwa [show E-a+(a-i) = E-i by omega] at h3

theorem black_start {N R B a : Nat} (cl : Clears N R B) (h : B+a ≤ R) : Black N R a :=
  .base fun b => by obtain ⟨i, hi, hb⟩ := b.neighbor cl (by omega); exact b.held (by omega) hb

/-- From `a` black ticks to `d` black ticks. -/
theorem black_step {N R a B d : Nat} (g : Black N R a) (ha : a ≤ d) (hd : B+d ≤ R) {p : Nat → Nat × Nat}
    (ok : ∀ l, l < N → clean R a B l (p l) = true) : Black N R d := by
  refine .step g (fun w => ⟨Nat.le_trans ha w.early, fun t _ _ => w.white t (by omega) (by omega), fun t _ _ => w.black t (by omega) (by omega)⟩)
    fun {z E l E'} b w => ?_
  have hlong := b.long
  have hE := b.early
  obtain ⟨j, hj, hb⟩ : ∃ j, j ≤ B ∧ side z (E+l+1+j) 1 = true := Classical.byContradiction fun no => by
    have row := black_row (j := B) (side_east z) b.last (fun j hj => b.after _ (by omega) (by omega)) fun j hj => by
      cases h : side z (E+l+1+j) 1
      · rfl
      · exact absurd ⟨j, hj, h⟩ no
    have ok := ok l b.short
    generalize p l = q at ok
    obtain ⟨K, i⟩ := q
    simp only [clean, Nat.blt_eq, Nat.ble_eq, Bool.and_eq_true] at ok
    exact no_black (by omega) (by omega) (fun t _ _ => b.before _ (by omega) (by omega)) b.start (entering_mem b (by omega) w ok.1.1 ok.1.2) row ok.2
  exact b.held (by omega) hb

/-- **From `a` black ticks before every block to an exclusion**, if the column then fixes the readings in all blocks. -/
theorem excluded_of_forced {N R a K f : Nat} (g : Black (N+1) R a) (ha : a ≤ R) (hR : 0 < R) (hK : 0 < K)
    (ok : forced K f N (fimage K true (entering K R a 0)) = true)
    (bs : List (Nat × List Bool)) (hne : bs ≠ []) (hbs : ∀ b, b ∈ bs → R ≤ b.1 ∧ b.2.length ≤ N+1) :
    Excluded (bs.flatMap fun b => padded b.1 b.2) := by
  refine excluded_of_gaps (fun r _ P hP per gaps => not_gaps_of r g ?_ hP per gaps) hR bs hne hbs
  intro z E l E' hc b b' s s' t h1 h2 h0
  have hs := entering_mem b ha s hK (Nat.zero_le _)
  have hs' := entering_mem b' ha s' hK (Nat.zero_le _)
  have hl := b.short
  have hne : t ≠ E := fun h => by subst h; rw [b.start] at h0; cases h0
  have := forced_sound (z := z) (t := E+1) (t' := E+P+1) (m := E'-(E+1)) hK ok (hs.step b.start) (hs'.step b'.start) (fun s => by
    have := hc (s+1)
    rwa [show E+P+1+s = E+P+(s+1) by omega, show E+1+s = E+(s+1) by omega]) (fun s p q => b.after _ (by omega) (by omega))
    (t-(E+1)) (by omega) (by rwa [show E+1+(t-(E+1)) = t by omega])
  rwa [show E+P+1+(t-(E+1)) = t+P by omega, show E+1+(t-(E+1)) = t by omega] at this

/-- Ten cells: the neighbor is black for `14`, `19`, `23`, `26` and then `30` ticks. -/
theorem black10 : Black 10 48 30 := by
  have h14 : Black 10 48 14 := black_start (B := 34) (clears_short start10_ok (by decide)) (by decide)
  have h19 : Black 10 48 19 := black_step (B := 29) h14 (by decide) (by decide) step10_14_ok
  have h23 : Black 10 48 23 := black_step (B := 25) h19 (by decide) (by decide) step10_19_ok
  have h26 : Black 10 48 26 := black_step (B := 22) h23 (by decide) (by decide) step10_23_ok
  exact black_step (B := 18) h26 (by decide) (by decide) step10_26_ok

end

/-! ### The bounds -/

/-- **At most ten cells**: `48` white ticks are enough. -/
theorem excluded_ten (bs : List (Nat × List Bool)) (hne : bs ≠ []) (hbs : ∀ b, b ∈ bs → 48 ≤ b.1 ∧ b.2.length ≤ 10) :
    Excluded (bs.flatMap fun b => padded b.1 b.2) :=
  excluded_of_forced black10 (by decide) (by decide) (by decide) finish10 bs hne hbs

/-- White runs of this length are enough for endings of at most `N` cells. -/
def white (N : Nat) : Nat := if N ≤ 10 then 48 else gap N

/-- **Linear white padding with freely mixed endings.** Every nonempty list of blocks `0^r u` is excluded if every `u` has at most `N` cells and
every `r` is at least `white N`, for all `N ≤ 300`. The endings `u` and the white runs may all be different. For the list `[(r, u)]` this is the
single word `0^r u`. -/
theorem excluded_blocks_white {N : Nat} (hN : N ≤ 300) (bs : List (Nat × List Bool)) (hne : bs ≠ [])
    (hbs : ∀ b, b ∈ bs → white N ≤ b.1 ∧ b.2.length ≤ N) : Excluded (bs.flatMap fun b => padded b.1 b.2) := by
  unfold white at hbs
  split at hbs
  · exact excluded_ten bs hne fun b hb => ⟨(hbs b hb).1, Nat.le_trans (hbs b hb).2 (by assumption)⟩
  refine excluded_of_clears (R := gap N) (by omega) (by decide) (fun k _ hk => clears_near rows_valid (Nat.le_trans hk hN) (Nat.le_refl _))
    (fun m hm => ?_) ?_ ?_ bs hne hbs
  · by_cases h48 : N ≤ 48
    · exact (by decide +kernel : ∀ N, N < 49 → 10 < N → ∀ m, m < 24 → 2*m < N →
        2*m + width (N-2*m) + min (7*((N+1)/2)+1) (40+7*(m+1)) ≤ gap N) N (by omega) (by omega) m (by omega) hm
    · have hw := width_large (N := N) (by omega)
      have hk : 2*width (N-2*m) ≤ 17*(N-2*m) + 132 ∧ (24 < N-2*m → width (N-2*m) = 12*(N-2*m)-9-7*((N-2*m+1)/2)) := by
        by_cases h : 24 < N-2*m
        · have := width_large h
          exact ⟨by omega, fun _ => this⟩
        · exact ⟨(by decide +kernel : ∀ k, k < 25 → 0 < k → 2*width k ≤ 17*k+132) (N-2*m) (by omega) (by omega), fun hh => absurd hh h⟩
      rw [gap, hw]
      have hm1 : min (7*((N+1)/2)+1) (40+7*(m+1)) ≤ 40+7*(m+1) := Nat.min_le_right _ _
      by_cases h : 24 < N-2*m
      · have := hk.2 h; omega
      · have := hk.1; omega
  · by_cases h24 : N ≤ 24
    · exact (by decide +kernel : ∀ N, N < 25 → 10 < N → 9*((N+1)/2)+2 ≤ gap N) N (by omega) (by omega)
    · rw [gap, width_large (by omega)]; omega
  · rw [gap]; omega

/-- In short: `17 N / 2 + 38` from two cells on, and also `23 N / 2` from five cells on. -/
theorem white_le {N : Nat} (h : 1 < N) : white N ≤ 17*N/2+38 ∧ (4 < N → white N ≤ 23*N/2) := by
  by_cases h1 : N ≤ 24
  · exact (by decide +kernel : ∀ N, N < 25 → 1 < N → white N ≤ 17*N/2+38 ∧ (4 < N → white N ≤ 23*N/2)) N (by omega) h
  · rw [white, ite_eq_right (by omega), gap, width_large (by omega)]
    omega

/-- **A linear bound**: white runs of `17 N / 2 + 38` ticks are enough for endings of at most `N` cells, for `2 ≤ N ≤ 300`. -/
theorem excluded_blocks {N : Nat} (h2 : 1 < N) (hN : N ≤ 300) (bs : List (Nat × List Bool)) (hne : bs ≠ [])
    (hbs : ∀ b, b ∈ bs → 17*N/2+38 ≤ b.1 ∧ b.2.length ≤ N) : Excluded (bs.flatMap fun b => padded b.1 b.2) :=
  excluded_blocks_white hN bs hne fun b hb => ⟨Nat.le_trans (white_le h2).1 (hbs b hb).1, (hbs b hb).2⟩

end Ruliology.CellularAutomata.Rule30MixedWhitePadding
