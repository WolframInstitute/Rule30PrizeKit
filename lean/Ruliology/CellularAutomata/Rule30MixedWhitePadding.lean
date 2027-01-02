module

public import Ruliology.CellularAutomata.Rule30LinearWhitePadding
public import Ruliology.CellularAutomata.Rule30Certificates.LinearWhitePaddingShort
public import Ruliology.CellularAutomata.Rule30Certificates.LinearWhitePaddingTen
public import Ruliology.CellularAutomata.Rule30Certificates.LinearWhitePaddingSix
public import Ruliology.CellularAutomata.Rule30Certificates.LinearWhitePaddingEight
public import Ruliology.CellularAutomata.Rule30Certificates.LinearWhitePaddingTwelve

/-!
# White padding with freely mixed endings: `17 N / 2 + 38` white ticks

A repeating list of blocks `0^r u` is excluded if every `u` has at most `N ≤ 300` cells and every `r` is at least `17 N / 2 + 38` (`excluded_blocks`). The
endings and the white runs may all be different. Shorter white runs are enough for many `N` (`excluded_blocks_white`): `10`, `18`, `26`, `36`,
`48`, `75` for `N = 2, 4, 6, 8, 10, 12`.

**Proof.** From thirteen cells on this is `excluded_of_clears` of `Rule30LinearWhitePadding`. For shorter endings the sets of all strips beside the
column are followed, without stored data. For at most four cells there is a small set of strips that every block leads back to (`Strips`, `settled2`,
`settled4`), and on it the column fixes the readings of the next block (`forced_sound`, `excluded_of_strips`). For more cells a first check bounds how
long the neighbor can stay white after a block (`clears_short`), so it is black for some ticks before the next block. With this known, a second check
gives an earlier black tick, and so on (`black_step`), until the neighbor was black for so long that the column fixes the readings
(`excluded_of_forced`, and `excluded_of_black` for twelve cells). Masked Jen then excludes the column. For six cells the steps stop too early, and a set
of strips is used as well (`black6`). For eight cells one step needs a backward search from a black row with lists of possible rows (`not_black_six`).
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

/-- The strips of `S` whose last three cells are those of the strip at tick `t`. -/
theorem part_mem {K t S : Nat} (hK : 3 ≤ K) (h : InS z K t S) :
    ∃ q, q < 8 ∧ InS z K t (S &&& (Rule30StripCertificates.fullSet (K-3) <<< (q*2^(K-3)))) := by
  have hc := code_lt z K t
  unfold InS at *
  generalize code _ K = x at *
  have hp := Nat.two_pow_pos (K-3)
  have e := Nat.div_add_mod x (2^(K-3))
  have l := Nat.mod_lt x hp
  rw [show 2^K = 2^(K-3)*8 by rw [show 8 = 2^3 from rfl, ← Nat.pow_add, Nat.sub_add_cancel hK]] at hc
  rw [Nat.mul_comm] at e
  refine ⟨x/2^(K-3), Nat.div_lt_of_lt_mul hc, ?_⟩
  rw [Nat.testBit_and, h, Nat.testBit_shiftLeft, testBit_fullSet, decide_eq_true (by omega : x ≥ x/2^(K-3)*2^(K-3)), decide_eq_true (by omega)]; rfl

/-- **Short blocks**, from `clear`. -/
theorem clears_short {N R B : Nat} {p : Nat → Nat × Nat × Nat} (ok : ∀ l, l < N → clear B l (p l) = true ∨ ∀ q, q < 8 → clearPart B l (p l) q = true)
    (hp : ∀ l, l < N → (p l).2.1 + (p l).2.2 ≤ R) : Clears N R B := fun z E l hE hl hw hb row => by
  have ok := ok l hl
  have hp := hp l hl
  generalize p l = p at ok hp
  obtain ⟨K, h, i⟩ := p
  simp only at hp
  have mem := strips_mem (z := z) (s := E-i-h) K h fun q hq => hw _ (by omega) (by omega)
  rw [show E-i-h+h = E-i by omega] at mem
  rcases ok with ok | ok
  · exact no_black (i := i) (by omega) (by omega) (fun t h1 h2 => hw _ (by omega) (by omega)) hb mem row ok
  · have hK := ok 0 (by decide)
    rw [clearPart, Bool.and_eq_true] at hK
    obtain ⟨q, hq, mem⟩ := part_mem (Nat.le_of_ble_eq_true hK.1) mem
    have ok := ok q hq
    rw [clearPart, Bool.and_eq_true] at ok
    exact no_black (i := i) (by omega) (by omega) (fun t h1 h2 => hw _ (by omega) (by omega)) hb mem row ok.2

/-- Every strip is possible. -/
theorem all_mem (K t : Nat) : InS z K t (Rule30StripCertificates.fullSet K) := by
  unfold InS; rw [testBit_fullSet]; exact decide_eq_true (code_lt z K t)

/-! ### One backward search -/

private theorem mod_bit (x : Nat) : x%2 = (x.testBit 0).toNat := by
  rcases Nat.mod_two_eq_zero_or_one x with h|h <;> simp [Nat.testBit_zero,h]

private theorem head (f : Nat → Bool) (n : Nat) : code f (n+1)%2 = (f 0).toNat := by
  rw [mod_bit, code_bit]; simp

private theorem tail (f : Nat → Bool) (n : Nat) :
    code f (n+1) >>> 1 = code (fun k => f (1+k)) n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight, code_bit, code_bit]
  by_cases h : i < n <;> simp [h, show (1+i < n+1) ↔ i < n by omega]

private theorem take (f : Nat → Bool) {k n : Nat} (h : k ≤ n) : code f n % 2^k = code f k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,code_bit,code_bit]
  by_cases hi : i < k
  · simp [hi, show i < n by omega]
  · simp [hi]

/-- `back` finds the row before. -/
theorem back_row {y : Nat → Nat → Bool} (hy : East y) (t : Nat) (w j : Nat) :
    back w (code (fun k => y (t+1) (j+k)) (w+1)) (code (fun k => y t (j+w+k)) 2)
      = code (fun k => y t (j+k)) (w+2) := by
  induction w generalizing j with
  | zero => simp [back]
  | succ w ih =>
    rw [back, tail, show j+w.succ = j+1+w by omega]
    simp only [← Nat.add_assoc]
    rw [ih (j+1),prepend,head,mod_bit,Nat.testBit_or,Nat.testBit_shiftRight,code_bit,code_bit]
    have h := tail (fun k => y t (j+k)) (w+2)
    simp only [← Nat.add_assoc, Nat.shiftRight_eq_div_pow, Nat.pow_one] at h
    have h0 := head (fun k => y t (j+k)) (w+2)
    simp only [Nat.add_zero, decide_eq_true (show 0 < w+2 by omega), decide_eq_true (show 1 < w+2 by omega), Bool.true_and, show j+1+1 = j+2 by omega] at *
    rw [← h]
    have e : (y (t+1) (j+1)).toNat ^^^ (y t (j+1) || y t (j+2)).toNat = (y t j).toNat := by
      rw [hy.back t j]
      cases y (t+1) (j+1) <;> cases (y t (j+1) || y t (j+2)) <;> decide
    rw [e, ← h0]
    exact Nat.div_add_mod _ 2

private theorem found {S x n a b} (ok : contains S x n a b = true) :
    ∃ j, a ≤ j ∧ j < b ∧ lookup S j = x := by
  induction n generalizing a b with
  | zero => simp [contains] at ok
  | succ n ih =>
    rw [contains] at ok
    simp only [Bool.cond_eq_ite, Nat.ble_eq, Nat.beq_eq, Nat.blt_eq] at ok
    split at ok
    · contradiction
    · split at ok
      · exact ⟨(a+b)/2,by omega,by omega,by assumption⟩
      · split at ok <;> obtain ⟨j,h1,h2,h3⟩ := ih ok <;> exact ⟨j,by omega,by omega,h3⟩

/-- The first `w + 1` cells of the row `f`, with the column, are one of the first `n` rows of the table `S`. -/
def Has (S n w : Nat) (f : Nat → Bool) := ∃ j, j < n ∧ lookup S j = code f (w+1)

private theorem accept {M S size c w n : Nat} {f : Nat → Bool} (hn : 19 ≤ n) (hw : w ≤ n)
    (hc : (f 0).toNat = c) (hm : M.testBit (code (fun k => f (1+k)) 19) = true)
    (ok : allowed M S size c w (code f (n+1)) = true) : Has S size w f := by
  rw [allowed,head,hc,tail,show 524288 = 2^19 from rfl,take _ hn,hm,
    take _ (show w+1 ≤ n+1 by omega)] at ok
  simp only [Nat.beq_refl,Bool.and_self,Bool.not_true,Bool.false_or] at ok
  obtain ⟨j,_,hj,h⟩ := found ok
  exact ⟨j,hj,h⟩

private theorem pick {f : Nat → Bool} (ok : four f = true) {p : Nat} (hp : p < 4) : f p = true := by
  simp only [four, Bool.and_eq_true] at ok
  rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 by omega) with h|h|h|h <;> subst p <;> simp_all

theorem begins_sound {S size M E : Nat}
    (hc : side z E 0 = true) (hm : InS z 19 E M) :
    ∀ n w, 19 ≤ w+n → begins M S size n w (code (side z (E+n)) (w+1)) = true →
     Has S size (w+n) (side z E) := by
  intro n; induction n with
  | zero =>
    intro w h ok
    apply accept h (Nat.le_refl _) (by simp [hc]) _ ok
    simpa only [InS,Nat.add_zero,Nat.add_comm 1] using hm
  | succ n ih =>
    intro w h ok
    rw [begins] at ok
    have k := pick ok (code_size (fun i => side z (E+n) (w+i)) 2)
    have r := back_row (side_east z) (E+n) w 0
    simp only [Nat.zero_add] at r
    rw [← Nat.add_assoc E n 1, r] at k
    rw [show w+n.succ = w+1+n by omega]
    exact ih (w+1) (by omega) k

theorem leads_sound {M S size X w n t : Nat}
    (hw : 18 ≤ w) (hc : side z t 0 = false) (hm : InS z 19 t M)
    (ok : leads M S size X w n = true)
    (mem : Has X n w (side z (t+1))) :
    Has S size (min 28 (w+1)) (side z t) := by
  obtain ⟨j,hj,he⟩ := mem
  have all : ∀ k, j < k → leads M S size X w k = true →
      four (fun p => allowed M S size 0 (min 28 (w+1)) (back w (lookup X j) p)) = true := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro lt a
      rw [leads, Bool.and_eq_true] at a
      by_cases h : j = k
      · subst j; exact a.2
      · exact ih (by omega) a.1
  have k := pick (all n hj ok) (code_size (fun i => side z t (w+i)) 2)
  have r := back_row (side_east z) t w 0
  simp only [Nat.zero_add] at r
  rw [he,r] at k
  apply accept (n := w+1) (by omega) (by omega) (by simp [hc]) _ k
  simpa only [InS,Nat.add_zero,Nat.add_comm 1] using hm

private theorem black_code {f : Nat → Bool} (h : ∀ k, k ≤ 18 → f k = true) : code f 19 = 524287 := by
  rw [show 524287 = 2^19-1 from rfl]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [code_bit,Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 19
  · simp [h i (by omega)]
  · simp [hi]

/-- After `36` white ticks and six more, the row is not black on `19` cells. -/
theorem not_black_six {E : Nat} (hE : 36 ≤ E) (hw : ∀ t, E ≤ t+36 → t < E → side z t 0 = false) (hb : side z E 0 = true)
    (row : ∀ k, k ≤ 18 → side z (E+6) k = true) : False := by
  have mask : ∀ h, h ≤ 36 → InS z 19 (E-36+h) (masks.getD h 0) := fun h => by
    induction h with
    | zero => intro _; rw [masks_first]; exact all_mem 19 _
    | succ h ih => intro hh; rw [← masks_step h (by omega)]; exact (ih (by omega)).step (hw _ (by omega) (by omega))
  have all : ∀ i, i ≤ 33 → Has (tables.getD i (0, 0)).1 (tables.getD i (0, 0)).2 (min 28 (24+i)) (side z (E-i)) := fun i => by
    induction i with
    | zero =>
      intro _
      have m := mask 36 (Nat.le_refl _)
      rw [show E-36+36 = E by omega] at m
      exact begins_sound hb m 6 18 (by decide) (by rw [black_code row]; exact tables_first)
    | succ i ih =>
      intro hi
      have m := mask (35-i) (by omega)
      rw [show E-36+(35-i) = E-(i+1) by omega] at m
      have g := ih (by omega)
      rw [show E-i = E-(i+1)+1 by omega] at g
      have := leads_sound (by omega) (hw _ (by omega) (by omega)) m (tables_step i (by omega)) g
      rwa [show min 28 (min 28 (24+i)+1) = min 28 (24+(i+1)) by omega] at this
  obtain ⟨j, hj, _⟩ := all 33 (Nat.le_refl _)
  exact Nat.not_lt_zero _ hj

/-! ### Improving the black time step by step -/

theorem roll_mem {K t S : Nat} (h : InS z K t S) : ∀ n, (∀ i, i < n → side z (t+i) 0 = false) → InS z K (t+n) (roll K S n)
  | 0, _ => h
  | n+1, hw => (roll_mem h n fun i hi => hw i (by omega)).step (hw n (by omega))

theorem or_left {K t S S' : Nat} (h : InS z K t S) : InS z K t (S ||| S') := by
  unfold InS at *; rw [Nat.testBit_or, h, Bool.true_or]

theorem or_right {K t S S' : Nat} (h : InS z K t S') : InS z K t (S ||| S') := by
  unfold InS at *; rw [Nat.testBit_or, h, Bool.or_true]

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

/-- From `a` black ticks to `d` black ticks. For each last black tick `l` of the block, either the check passes or a wide black row is excluded directly. -/
theorem black_step {N R a B d : Nat} (g : Black N R a) (ha : a ≤ d) (hd : B+d ≤ R) {p : Nat → Nat × Nat}
    (ok : ∀ l, l < N → clean R a B l (p l) = true ∨ ∀ {z : Int → Bool} {E : Nat}, R ≤ E → (∀ t, E ≤ t+R → t < E → side z t 0 = false) →
      side z E 0 = true → (∀ k, k ≤ B → side z (E+l) k = true) → False) : Black N R d := by
  refine .step g (fun w => ⟨Nat.le_trans ha w.early, fun t _ _ => w.white t (by omega) (by omega), fun t _ _ => w.black t (by omega) (by omega)⟩)
    fun {z E l E'} b w => ?_
  have hlong := b.long
  have hE := b.early
  obtain ⟨j, hj, hb⟩ : ∃ j, j ≤ B ∧ side z (E+l+1+j) 1 = true := Classical.byContradiction fun no => by
    have row := black_row (j := B) (side_east z) b.last (fun j hj => b.after _ (by omega) (by omega)) fun j hj => by
      cases h : side z (E+l+1+j) 1
      · rfl
      · exact absurd ⟨j, hj, h⟩ no
    have ok := (ok l b.short).resolve_right fun no => no b.early b.before b.start row
    generalize p l = q at ok
    obtain ⟨K, i⟩ := q
    simp only [clean, Nat.blt_eq, Nat.ble_eq, Bool.and_eq_true] at ok
    exact no_black (by omega) (by omega) (fun t _ _ => b.before _ (by omega) (by omega)) b.start (entering_mem b (by omega) w ok.1.1 ok.1.2) row ok.2
  exact b.held (by omega) hb

/-- **Short endings**, from a set `X` of strips at the start of every block and a check of all blocks. -/
theorem excluded_of_strips {N R K f X : Nat} {S : (Int → Bool) → Nat → Prop} (g : Reached (N+1) R S)
    (mem : ∀ {z E l E'}, Block (side z · 0) (N+1) R E l E' → S z E → InS z K E X) (hR : 0 < R) (hK : 0 < K)
    (ok : forced K f N (fimage K true X) = true)
    (bs : List (Nat × List Bool)) (hne : bs ≠ []) (hbs : ∀ b, b ∈ bs → R ≤ b.1 ∧ b.2.length ≤ N+1) :
    Excluded (bs.flatMap fun b => padded b.1 b.2) := by
  refine excluded_of_gaps (fun r _ P hP per gaps => not_gaps_of r g ?_ hP per gaps) hR bs hne hbs
  intro z E l E' hc b b' s s' t h1 h2 h0
  have hs := mem b s
  have hs' := mem b' s'
  have hl := b.short
  have hne : t ≠ E := fun h => by subst h; rw [b.start] at h0; cases h0
  have := forced_sound (z := z) (t := E+1) (t' := E+P+1) (m := E'-(E+1)) hK ok (hs.step b.start) (hs'.step b'.start) (fun s => by
    have := hc (s+1)
    rwa [show E+P+1+s = E+P+(s+1) by omega, show E+1+s = E+(s+1) by omega]) (fun s p q => b.after _ (by omega) (by omega))
    (t-(E+1)) (by omega) (by rwa [show E+1+(t-(E+1)) = t by omega])
  rwa [show E+P+1+(t-(E+1)) = t+P by omega, show E+1+(t-(E+1)) = t by omega] at this

/-- The same from `a` black ticks before every block. -/
theorem excluded_of_forced {N R a K f : Nat} {S : (Int → Bool) → Nat → Prop} (g : Reached (N+1) R S) (le : ∀ {z E}, S z E → Held z a E) (ha : a ≤ R)
    (hR : 0 < R) (hK : 0 < K) (ok : forced K f N (fimage K true (entering K R a 0)) = true)
    (bs : List (Nat × List Bool)) (hne : bs ≠ []) (hbs : ∀ b, b ∈ bs → R ≤ b.1 ∧ b.2.length ≤ N+1) :
    Excluded (bs.flatMap fun b => padded b.1 b.2) :=
  excluded_of_strips g (fun b s => entering_mem b ha (le s) hK (Nat.zero_le _)) hR hK ok bs hne hbs

theorem black8 : Black 8 36 27 := by
  have h11 : Black 8 36 11 := black_start (B := 25) (clears_short (fun l hl => .inl (start8_ok l hl)) (by decide)) (by decide)
  have h18 : Black 8 36 18 := black_step (B := 18) h11 (by decide) (by decide) (p := fun l => step8_11.getD l (0, 0)) fun l hl =>
    if h : l = 6 then .inr fun hE hw hb row => not_black_six hE hw hb (h ▸ row) else .inl (step8_11_ok l hl h)
  have h22 : Black 8 36 22 := black_step (B := 14) h18 (by decide) (by decide) fun l hl => .inl (step8_18_ok l hl)
  exact black_step (B := 9) h22 (by decide) (by decide) fun l hl => .inl (step8_22_ok l hl)

theorem black10 : Black 10 48 30 := by
  have h14 : Black 10 48 14 := black_start (B := 34) (clears_short (fun l hl => .inl (start10_ok l hl)) (by decide)) (by decide)
  have h19 : Black 10 48 19 := black_step (B := 29) h14 (by decide) (by decide) fun l hl => .inl (step10_14_ok l hl)
  have h23 : Black 10 48 23 := black_step (B := 25) h19 (by decide) (by decide) fun l hl => .inl (step10_19_ok l hl)
  have h26 : Black 10 48 26 := black_step (B := 22) h23 (by decide) (by decide) fun l hl => .inl (step10_23_ok l hl)
  exact black_step (B := 18) h26 (by decide) (by decide) fun l hl => .inl (step10_26_ok l hl)

/-- Twelve cells: the neighbor is black for `15`, `39` and then `43 = 7 · 6 + 1` ticks. -/
theorem black12 : Black 12 75 43 := by
  have h15 : Black 12 75 15 := black_start (B := 60) (clears_short start12_ok (by decide)) (by decide)
  have h39 : Black 12 75 39 := black_step (B := 36) h15 (by decide) (by decide) fun l hl => .inl (step12_15_ok l hl)
  exact black_step (B := 32) h39 (by decide) (by decide) fun l hl => .inl (step12_39_ok l hl)

/-! ### Sets of strips that no block leaves -/

theorem pulses_mem {K : Nat} : ∀ {n t U : Nat} (s : Nat), InS z K t U → s < n → side z (t+s) 0 = true → InS z K (t+s+1) (pulses K n U)
  | n+1, t, U, 0, h, _, hb => or_left (h.step hb)
  | n+1, t, U, s+1, h, hs, hb => by
    have next : InS z K (t+1) (fimage K false U ||| fimage K true U) := by
      cases c : side z t 0
      · exact or_left (h.step c)
      · exact or_right (h.step c)
    have := pulses_mem (n := n) s next (by omega) (by rwa [show t+1+s = t+(s+1) by omega])
    rw [show t+1+s+1 = t+(s+1)+1 by omega] at this
    exact or_right this

theorem after_mem {K n R E l E' S : Nat} (b : Block (side z · 0) (n+1) R E l E') (h : InS z K E S) : InS z K (E+l+1) (after K n S) := by
  have hl := b.short
  have h1 := h.step b.start
  cases l with
  | zero => exact or_left h1
  | succ l =>
    have := pulses_mem (n := n) l h1 (by omega) (by rw [show E+1+l = E+(l+1) by omega]; exact b.last)
    rw [show E+1+l+1 = E+(l+1)+1 by omega] at this
    exact or_right this

/-- A set that is kept by white ticks. -/
theorem stay_mem {K t T : Nat} (ok : fimage K false T ||| T = T) (h : InS z K t T) :
    ∀ n, (∀ i, i < n → side z (t+i) 0 = false) → InS z K (t+n) T
  | 0, _ => h
  | n+1, hw => by rw [← ok]; exact or_left ((stay_mem ok h n fun i hi => hw i (by omega)).step (hw n (by omega)))

theorem fills_mem {K n R E l E' S T : Nat} (ok : fills K n R S T = true) (b : Block (side z · 0) (n+1) R E l E') (h : InS z K E S) :
    InS z K E' T := by
  have hlong := b.long
  rw [fills, Bool.and_eq_true] at ok
  have h1 : InS z K (E+l+1+R) T := by
    rw [← Nat.eq_of_beq_eq_true ok.1]
    exact or_left (roll_mem (after_mem b h) R fun i hi => b.after _ (by omega) (by omega))
  have := stay_mem (Nat.eq_of_beq_eq_true ok.2) h1 (E'-(E+l+1+R)) fun i hi => b.after _ (by omega) (by omega)
  rwa [show E+l+1+R+(E'-(E+l+1+R)) = E' by omega] at this

/-- After every block the strip is in `T`. -/
abbrev Strips (K n R T : Nat) : Prop := Reached (n+1) R (InS · K · T)

theorem strips_start {K n R T : Nat} (ok : fills K n R (Rule30StripCertificates.fullSet K) T = true) : Strips K n R T :=
  .base fun b => fills_mem ok b (all_mem K _)

theorem strips_step {K n R S T : Nat} (g : Strips K n R S) (ok : fills K n R S T = true) (sub : T ||| S = S) : Strips K n R T :=
  .step g (fun h => by rw [← sub]; exact or_left h) fun b h => fills_mem ok b h

theorem settled2 : Strips 8 1 10 strips2 :=
  have ⟨h1, h2, s2⟩ := strips2_ok
  strips_step (strips_start h1) h2 s2

theorem settled4 : Strips 14 3 18 strips4 :=
  have ⟨h1, h2, h3, h4, s2, s3, s4⟩ := strips4_ok
  strips_step (strips_step (strips_step (strips_start h1) h2 s2) h3 s3) h4 s4

/-- The neighbor was black for `20` ticks, and the strip is one of `settled6`. -/
theorem black6 : Reached 6 26 fun z E => (Held z 13 E ∧ InS z 18 E settled6) ∧ Held z 20 E := by
  have g1 : Black 6 26 1 := black_start (B := 25) (clears_short (fun l hl => .inl (start6_ok l hl)) (by decide)) (by decide)
  have g10 : Black 6 26 10 := black_step (B := 16) g1 (by decide) (by decide) fun l hl => .inl (step6_1_ok l hl)
  have g : Black 6 26 13 := black_step (B := 13) g10 (by decide) (by decide) fun l hl => .inl (step6_10_ok l hl)
  have fill : ∀ {z : Int → Bool} {E l E'}, Block (side z · 0) 6 26 E l E' → Held z 13 E → InS z 18 E' settled6 := fun {z E l E'} b w => by
    have hlong := b.long
    have h1 : InS z 18 (E+l+1) (after6 _) := after_mem b (entering_mem b (by decide) w (by decide) (Nat.zero_le _))
    rw [first6_eq] at h1
    have h2 := roll_mem h1 26 fun i hi => b.after _ (by omega) (by omega)
    rw [rest6_eq] at h2
    have h3 : InS z 18 (E+l+1+26) settled6 := by rw [← settled6_reached]; exact or_left h2
    have := stay_mem settled6_white h3 (E'-(E+l+1+26)) fun i hi => b.after _ (by omega) (by omega)
    rwa [show E+l+1+26+(E'-(E+l+1+26)) = E' by omega] at this
  refine .step (S := fun z E => Held z 13 E ∧ InS z 18 E settled6) (.step g And.left fun b w => ⟨g.keep b w, fill b w⟩) And.left
    fun {z E l E'} b w => ⟨⟨g.keep b w.1, fill b w.1⟩, ?_⟩
  have hlong := b.long
  exact b.held (i := 6) (by decide) (black0_sound (by decide) settled6_black
    (roll_mem (after_mem b w.2) 6 fun i hi => b.after _ (by omega) (by omega)))

end

/-! ### The bounds -/

/-- White runs of this length are enough for endings of at most `N` cells. -/
def white (N : Nat) : Nat :=
  if N ≤ 2 then 10 else if N ≤ 4 then 18 else if N ≤ 6 then 26 else if N ≤ 8 then 36 else if N ≤ 10 then 48 else if N ≤ 12 then 75 else gap N

/-- **Linear white padding with freely mixed endings.** Every nonempty list of blocks `0^r u` is excluded if every `u` has at most `N` cells and
every `r` is at least `white N`, for all `N ≤ 300`. The endings `u` and the white runs may all be different. For the list `[(r, u)]` this is the
single word `0^r u`. -/
theorem excluded_blocks_white {N : Nat} (h0 : 0 < N) (hN : N ≤ 300) (bs : List (Nat × List Bool)) (hne : bs ≠ [])
    (hbs : ∀ b, b ∈ bs → white N ≤ b.1 ∧ b.2.length ≤ N) : Excluded (bs.flatMap fun b => padded b.1 b.2) := by
  have to {M R : Nat} (hM : N ≤ M) (hR : white N = R) : ∀ b, b ∈ bs → R ≤ b.1 ∧ b.2.length ≤ M := fun b hb =>
    ⟨hR ▸ (hbs b hb).1, Nat.le_trans (hbs b hb).2 hM⟩
  by_cases h2 : N ≤ 2
  · exact excluded_of_strips settled2 (fun _ h => h) (by decide) (by decide) finish2 bs hne (to h2 (by simp [white, h2]))
  by_cases h4 : N ≤ 4
  · exact excluded_of_strips settled4 (fun _ h => h) (by decide) (by decide) finish4 bs hne (to h4 (by simp [white, h2, h4]))
  by_cases h6 : N ≤ 6
  · exact excluded_of_forced black6 And.right (by decide) (by decide) (by decide) finish6 bs hne (to h6 (by simp [white, h2, h4, h6]))
  by_cases h8 : N ≤ 8
  · exact excluded_of_forced black8 id (by decide) (by decide) (by decide) finish8 bs hne (to h8 (by simp [white, h2, h4, h6, h8]))
  by_cases h10 : N ≤ 10
  · exact excluded_of_forced black10 id (by decide) (by decide) (by decide) finish10 bs hne (to h10 (by simp [white, h2, h4, h6, h8, h10]))
  by_cases h12 : N ≤ 12
  · exact excluded_of_black (n := 6) (by omega) (by decide) black12 bs hne (to h12 (by simp [white, h2, h4, h6, h8, h10, h12]))
  refine excluded_of_clears (R := gap N) h0 (by decide) (fun k _ hk => clears_near rows_valid (Nat.le_trans hk hN) (Nat.le_refl _)) (fun m hm => ?_) ?_ ?_ bs hne
    (to (Nat.le_refl _) (by simp [white, h2, h4, h6, h8, h10, h12]))
  · by_cases h48 : N ≤ 48
    · exact (by decide +kernel : ∀ N, N < 49 → 12 < N → ∀ m, m < 24 → 2*m < N →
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
    · exact (by decide +kernel : ∀ N, N < 25 → 12 < N → 9*((N+1)/2)+2 ≤ gap N) N (by omega) (by omega)
    · rw [gap, width_large (by omega)]; omega
  · rw [gap]; omega

/-- In short: `17 N / 2 + 38`, and also `21 N / 2`. -/
theorem white_le {N : Nat} (h : 0 < N) : white N ≤ 17*N/2+38 ∧ white N ≤ 21*N/2 := by
  by_cases h1 : N ≤ 24
  · exact (by decide +kernel : ∀ N, N < 25 → 0 < N → white N ≤ 17*N/2+38 ∧ white N ≤ 21*N/2) N (by omega) h
  · rw [white, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), gap, width_large (by omega)]
    omega

/-- **A linear bound**: white runs of `17 N / 2 + 38` ticks are enough for endings of at most `N ≤ 300` cells. -/
theorem excluded_blocks {N : Nat} (h0 : 0 < N) (hN : N ≤ 300) (bs : List (Nat × List Bool)) (hne : bs ≠ [])
    (hbs : ∀ b, b ∈ bs → 17*N/2+38 ≤ b.1 ∧ b.2.length ≤ N) : Excluded (bs.flatMap fun b => padded b.1 b.2) :=
  excluded_blocks_white h0 hN bs hne fun b hb => ⟨Nat.le_trans (white_le h0).1 (hbs b hb).1, (hbs b hb).2⟩

end Ruliology.CellularAutomata.Rule30MixedWhitePadding
