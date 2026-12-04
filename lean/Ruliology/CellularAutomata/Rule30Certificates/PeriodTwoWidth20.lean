module

public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check0
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check1
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check2
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check3
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check4
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check5
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check6
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check7
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check8
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check9
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check10
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check11
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check12
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check13
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check14
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check15
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check16
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check17
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check18
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check19
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check20
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check21
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check22
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check23
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check24
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check25
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check26
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check27
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check28
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check29
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check30
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Check31

/-!
# Rule 30: width-20 eastern alternating strip condensation & GE6Exact certificate

At width `J = 20` (`1,048,576` odd-time strip states on columns `1..20` under the exact odd-to-odd
double step `oddDstepW 20`, with at most three distinct successors per state), `1,036,424` states
(`98.84%`) are transient (condensation rank at most `125`) and `12,152` states (`1.16%`) lie in
six nontrivial strongly connected components: three periodic SCCs (pure gap `2` of size `88`,
pure gap `4` of size `9`, and pure gap `5` of size `12`) and three aperiodic SCCs (`5,221`,
`3,716`, and `3,106` states) whose kick traces all satisfy the minimized 59-history `GE6Exact`
gap automaton (forbidding 7 pairs, 4 triples, 4 quadruples, 7 quintuples, and 25 sextuples).
-/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem allBelow20_at {f : Nat → Bool} {n i : Nat}
    (ok : allBelow20 f n = true) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨last, rest⟩ := Bool.and_eq_true_iff.mp ok
    by_cases eq : i = n
    · exact eq ▸ last
    · exact ih rest (by omega)

private theorem orPre20_testBit : ∀ (xs : List (Nat × Nat)) (Lw q : Nat),
    (orPre20 xs Lw).testBit q = true → ∃ p ∈ xs, Lw.testBit p.1 = true ∧ p.2.testBit q = true
  | [], _, _, h => by simp [orPre20] at h
  | (bit, msk) :: rest, Lw, q, h => by
    simp only [orPre20, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · cases hb : Lw.testBit bit
      · rw [hb] at h1; simp at h1
      · simp only [hb, ↓reduceIte] at h1
        exact ⟨(bit, msk), by simp, hb, h1⟩
    · obtain ⟨p, hp, hbw, hmq⟩ := orPre20_testBit rest Lw q h2
      exact ⟨p, by simp [hp], hbw, hmq⟩

private theorem mask1False20_ok :
    allBelow20 (fun q => !valid1False20.testBit q || (delta6 1 q false == some (1 + q))) 300 = true := by
  decide +kernel

private theorem mask2False20_ok :
    allBelow20 (fun q => !valid2False20.testBit q || (delta6 2 q false == some (1 + q))) 300 = true := by
  decide +kernel

private theorem mask2True20_ok :
    allBelow20 (fun q => !valid2True20.testBit q || (delta6 2 q true == some 5)) 300 = true := by
  decide +kernel

private theorem mask3False20_ok :
    allBelow20 (fun q => !valid3False20.testBit q || (delta6 3 q false == some (1 + q))) 300 = true := by
  decide +kernel

private theorem mask3True20_ok :
    allBelow20 (fun q => !valid3True20.testBit q || (delta6 3 q true == some 5)) 300 = true := by
  decide +kernel

private theorem mask4False20_ok :
    allBelow20 (fun q => !valid4False20.testBit q || (delta6 4 q false == some (1 + q))) 300 = true := by
  decide +kernel

private theorem mask4True20_ok :
    allBelow20 (fun q => !valid4True20.testBit q || (delta6 4 q true == some 5)) 300 = true := by
  decide +kernel

private theorem preMasks20_ok :
    allBelow20 (fun q => preMasks20.all (fun p => !p.2.testBit q || (delta6 1 q true == some p.1))) 300 = true := by
  decide +kernel

theorem levelOK20_spec {m : Nat} (hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) {k : Bool} {Lu Lw : Nat}
    (h : levelOK20 m k Lu Lw = true) {q : Nat} (hq : q < 300) (hb : Lu.testBit q = true) :
    ∃ q', delta6 m q k = some q' ∧ Lw.testBit q' = true := by
  have heq : Lu &&& allowedSrcMask20 m k Lw = Lu := beq_iff_eq.mp h
  have ha : (allowedSrcMask20 m k Lw).testBit q = true := by
    have hc := congrArg (fun x => x.testBit q) heq
    rw [Nat.testBit_and, hb, Bool.true_and] at hc
    exact hc
  rcases hm with rfl | rfl | rfl | rfl
  · cases k
    · unfold allowedSrcMask20 at ha
      simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Nat.testBit_and,
        Nat.testBit_shiftRight, Bool.and_eq_true] at ha
      have hd := allBelow20_at mask1False20_ok hq
      rw [ha.2, Bool.not_true, Bool.false_or, beq_iff_eq] at hd
      exact ⟨1 + q, hd, ha.1⟩
    · unfold allowedSrcMask20 at ha
      simp only [beq_self_eq_true, ↓reduceIte] at ha
      obtain ⟨p, hp, hbw, hmq⟩ := orPre20_testBit preMasks20 Lw q ha
      have hd := allBelow20_at preMasks20_ok hq
      have hp' := List.all_eq_true.mp hd p hp
      rw [hmq, Bool.not_true, Bool.false_or, beq_iff_eq] at hp'
      exact ⟨p.1, hp', hbw⟩
  · cases k
    · unfold allowedSrcMask20 at ha
      simp only [show (2 == 1) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at ha
      have hd := allBelow20_at mask2False20_ok hq
      rw [ha.2, Bool.not_true, Bool.false_or, beq_iff_eq] at hd
      exact ⟨1 + q, hd, ha.1⟩
    · unfold allowedSrcMask20 at ha
      simp only [show (2 == 1) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at ha
      cases hb5 : Lw.testBit 5
      · rw [hb5] at ha; simp at ha
      · simp only [hb5, ↓reduceIte] at ha
        have hd := allBelow20_at mask2True20_ok hq
        rw [ha, Bool.not_true, Bool.false_or, beq_iff_eq] at hd
        exact ⟨5, hd, hb5⟩
  · cases k
    · unfold allowedSrcMask20 at ha
      simp only [show (3 == 1) = false from rfl, show (3 == 2) = false from rfl, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at ha
      have hd := allBelow20_at mask3False20_ok hq
      rw [ha.2, Bool.not_true, Bool.false_or, beq_iff_eq] at hd
      exact ⟨1 + q, hd, ha.1⟩
    · unfold allowedSrcMask20 at ha
      simp only [show (3 == 1) = false from rfl, show (3 == 2) = false from rfl, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte] at ha
      cases hb5 : Lw.testBit 5
      · rw [hb5] at ha; simp at ha
      · simp only [hb5, ↓reduceIte] at ha
        have hd := allBelow20_at mask3True20_ok hq
        rw [ha, Bool.not_true, Bool.false_or, beq_iff_eq] at hd
        exact ⟨5, hd, hb5⟩
  · cases k
    · unfold allowedSrcMask20 at ha
      simp only [show (4 == 1) = false from rfl, show (4 == 2) = false from rfl,
        show (4 == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at ha
      have hd := allBelow20_at mask4False20_ok hq
      rw [ha.2, Bool.not_true, Bool.false_or, beq_iff_eq] at hd
      exact ⟨1 + q, hd, ha.1⟩
    · unfold allowedSrcMask20 at ha
      simp only [show (4 == 1) = false from rfl, show (4 == 2) = false from rfl,
        show (4 == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte] at ha
      cases hb5 : Lw.testBit 5
      · rw [hb5] at ha; simp at ha
      · simp only [hb5, ↓reduceIte] at ha
        have hd := allBelow20_at mask4True20_ok hq
        rw [ha, Bool.not_true, Bool.false_or, beq_iff_eq] at hd
        exact ⟨5, hd, hb5⟩

private theorem labMask_bit0_raw :
    allBelow20 (fun i => (getLabMask20 i).testBit 0) 182 = true := by
  decide +kernel

theorem labMask_bit0_ok {i : Nat} (hi : i < 182) : (getLabMask20 i).testBit 0 = true :=
  allBelow20_at (f := fun i => (getLabMask20 i).testBit 0) labMask_bit0_raw hi

private def okPairCheck20 (k : Bool) (iu : Nat) : Bool :=
  allBelow20 (fun iw =>
    !okPair20 k iu iw ||
      (Nat.ble (iw + 1) 182 &&
       Nat.beq (modeOfId20 iw) (modeOfId20 iu) &&
       levelOK20 (modeOfId20 iu) k (getLabMask20 iu) (getLabMask20 iw))) 256

private theorem okPairFalse20_raw : allBelow20 (okPairCheck20 false) 182 = true := by decide +kernel
private theorem okPairTrue20_raw  : allBelow20 (okPairCheck20 true)  182 = true := by decide +kernel

theorem okPair_spec {k : Bool} {iu iw : Nat} (hiu : iu < 182) (hiw : iw < 256)
    (hok : okPair20 k iu iw = true) :
    iw < 182 ∧ modeOfId20 iw = modeOfId20 iu ∧
      levelOK20 (modeOfId20 iu) k (getLabMask20 iu) (getLabMask20 iw) = true := by
  have hrow : okPairCheck20 k iu = true := by
    cases k
    · exact allBelow20_at okPairFalse20_raw hiu
    · exact allBelow20_at okPairTrue20_raw hiu
  have hcell := allBelow20_at hrow hiw
  rw [hok, Bool.not_true, Bool.false_or] at hcell
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hcell
  exact ⟨by omega, hcell.1.2, hcell.2⟩

theorem prefixBlockOK20_of_lt {p : Nat} (hp : p < 262144) : prefixBlockOK20 p = true := by
  if h16 : p < 131072 then
    if h8 : p < 65536 then
      if h4 : p < 32768 then
        if h2 : p < 16384 then
          if h1 : p < 8192 then exact shard20_0 (by omega) h1
          else exact shard20_1 (by omega) h2
        else
          if h3 : p < 24576 then exact shard20_2 (by omega) h3
          else exact shard20_3 (by omega) h4
      else
        if h6 : p < 49152 then
          if h5 : p < 40960 then exact shard20_4 (by omega) h5
          else exact shard20_5 (by omega) h6
        else
          if h7 : p < 57344 then exact shard20_6 (by omega) h7
          else exact shard20_7 (by omega) h8
    else
      if h12 : p < 98304 then
        if h10 : p < 81920 then
          if h9 : p < 73728 then exact shard20_8 (by omega) h9
          else exact shard20_9 (by omega) h10
        else
          if h11 : p < 90112 then exact shard20_10 (by omega) h11
          else exact shard20_11 (by omega) h12
      else
        if h14 : p < 114688 then
          if h13 : p < 106496 then exact shard20_12 (by omega) h13
          else exact shard20_13 (by omega) h14
        else
          if h15 : p < 122880 then exact shard20_14 (by omega) h15
          else exact shard20_15 (by omega) h16
  else
    if h24 : p < 196608 then
      if h20 : p < 163840 then
        if h18 : p < 147456 then
          if h17 : p < 139264 then exact shard20_16 (by omega) h17
          else exact shard20_17 (by omega) h18
        else
          if h19 : p < 155648 then exact shard20_18 (by omega) h19
          else exact shard20_19 (by omega) h20
      else
        if h22 : p < 180224 then
          if h21 : p < 172032 then exact shard20_20 (by omega) h21
          else exact shard20_21 (by omega) h22
        else
          if h23 : p < 188416 then exact shard20_22 (by omega) h23
          else exact shard20_23 (by omega) h24
    else
      if h28 : p < 229376 then
        if h26 : p < 212992 then
          if h25 : p < 204800 then exact shard20_24 (by omega) h25
          else exact shard20_25 (by omega) h26
        else
          if h27 : p < 221184 then exact shard20_26 (by omega) h27
          else exact shard20_27 (by omega) h28
      else
        if h30 : p < 245760 then
          if h29 : p < 237568 then exact shard20_28 (by omega) h29
          else exact shard20_29 (by omega) h30
        else
          if h31 : p < 253952 then exact shard20_30 (by omega) h31
          else exact shard20_31 (by omega) hp

private theorem land_pow2_sub1 (a k : Nat) : Nat.land a (2 ^ k - 1) = a % 2 ^ k := by
  change a &&& (2 ^ k - 1) = a % 2 ^ k
  exact Nat.and_two_pow_sub_one_eq_mod a k

private theorem getRBlock20_lt (p : Nat) : getRBlock20 p < 2 ^ 32 := by
  unfold getRBlock20
  rw [show (0xffffffff : Nat) = 2 ^ 32 - 1 from rfl, land_pow2_sub1]
  exact Nat.mod_lt _ (by decide)

private theorem bsearch48_lt : ∀ fuel tbl key lo hi, bsearch48 fuel tbl key lo hi < 2 ^ 32
  | 0, tbl, key, lo, _ => by
    unfold bsearch48
    dsimp only
    split
    · rw [Nat.shiftRight_eq_div_pow, show (0xffffffffffff : Nat) = 2 ^ 48 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]
      have hm : (tbl >>> (48 * lo)) % 2 ^ 48 < 2 ^ 48 := Nat.mod_lt _ (by decide)
      exact Nat.div_lt_of_lt_mul (by omega)
    · decide
  | fuel + 1, tbl, key, lo, hi => by
    unfold bsearch48
    split
    · dsimp only
      split
      · rw [Nat.shiftRight_eq_div_pow, show (0xffffffffffff : Nat) = 2 ^ 48 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod]
        have hm : (tbl >>> (48 * lo)) % 2 ^ 48 < 2 ^ 48 := Nat.mod_lt _ (by decide)
        exact Nat.div_lt_of_lt_mul (by omega)
      · decide
    · dsimp only
      split
      · rw [Nat.shiftRight_eq_div_pow, show (0xffffffffffff : Nat) = 2 ^ 48 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod]
        have hm : (tbl >>> (48 * ((lo + hi) >>> 1))) % 2 ^ 48 < 2 ^ 48 := Nat.mod_lt _ (by decide)
        exact Nat.div_lt_of_lt_mul (by omega)
      · split
        · exact bsearch48_lt fuel tbl key _ hi
        · exact bsearch48_lt fuel tbl key lo _

private theorem getLBlock20_lt (p : Nat) : getLBlock20 p < 2 ^ 32 := by
  unfold getLBlock20
  dsimp only
  split
  · decide
  · exact bsearch48_lt _ _ _ _ _

private theorem shr24_eq_land255 {x : Nat} (hx : x < 2 ^ 32) :
    Nat.shiftRight x 24 = Nat.land (Nat.shiftRight x 24) 255 := by
  rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, land_pow2_sub1]
  change x >>> 24 = (x >>> 24) % 2 ^ 8
  rw [Nat.shiftRight_eq_div_pow]
  have hd : x / 2 ^ 24 < 2 ^ 8 := Nat.div_lt_of_lt_mul (by omega)
  exact (Nat.mod_eq_of_lt hd).symm

private theorem land_01010101_ne_zero {blk t : Nat} (ht : t < 4)
    (hodd : Nat.land (Nat.land (Nat.shiftRight blk (8 * t)) 255) 1 ≠ 0) :
    Nat.land blk 0x01010101 ≠ 0 := by
  intro hz
  have hbit0 : (Nat.land (Nat.land (Nat.shiftRight blk (8 * t)) 255) 1).testBit 0 = true := by
    rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, land_pow2_sub1] at hodd ⊢
    have hlt : (Nat.land (Nat.shiftRight blk (8 * t)) 255) % 2 < 2 := Nat.mod_lt _ (by decide)
    have h1 : (Nat.land (Nat.shiftRight blk (8 * t)) 255) % 2 = 1 := by omega
    rw [h1]; decide
  change (((blk >>> (8 * t)) &&& 255) &&& 1).testBit 0 = true at hbit0
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight] at hbit0
  simp only [Nat.add_zero, show (255 : Nat).testBit 0 = true from rfl,
    show (1 : Nat).testBit 0 = true from rfl, Bool.and_true] at hbit0
  have hmask : (0x01010101 : Nat).testBit (8 * t) = true := by
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl <;> decide
  have hland := congrArg (fun x => x.testBit (8 * t)) hz
  change (blk &&& 0x01010101).testBit (8 * t) = (0 : Nat).testBit (8 * t) at hland
  rw [Nat.testBit_and, hbit0, hmask] at hland
  simp at hland

private theorem lane_byte_eq {blk t : Nat} (hblk : blk < 2 ^ 32) (ht : t < 4) :
    (if t = 0 then Nat.land blk 255
     else if t = 1 then Nat.land (Nat.shiftRight blk 8) 255
     else if t = 2 then Nat.land (Nat.shiftRight blk 16) 255
     else Nat.shiftRight blk 24) = Nat.land (Nat.shiftRight blk (t <<< 3)) 255 := by
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl
  · simp [Nat.shiftRight_zero]
  · rfl
  · rfl
  · simp only [show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
      show (3 : Nat) ≠ 2 by decide, ↓reduceIte, show (3 <<< 3 : Nat) = 24 from rfl]
    exact shr24_eq_land255 hblk

/-- Exact transition relation checked by the width-20 condensation certificate. -/
def stepRel20 (u v : Nat) : Prop :=
  let ev0 := Nat.land (Nat.xor (Nat.shiftLeft u 1) (Nat.lor u (Nat.shiftRight u 1))) 0x7ffff
  let v_lo := Nat.land (Nat.xor (Nat.shiftLeft ev0 1 + 1) (Nat.lor ev0 (Nat.shiftRight ev0 1))) 0x3ffff
  let idx := Nat.shiftLeft (u >>> 18) 2 + Nat.land (Nat.shiftRight ev0 17) 3
  let m := Nat.land (Nat.shiftRight top4Lut20 (Nat.shiftLeft idx 2)) 15
  v < 1048576 ∧ v &&& 0x3ffff = v_lo ∧ m.testBit (v >>> 18) = true

/-- Condensation rank of width-20 state `u` (strictly decreasing across SCCs, constant within each
nontrivial SCC). -/
def rk20 (u : Nat) : Nat := getR20 u / 2

/-- Whether width-20 state `u` belongs to one of the six nontrivial SCCs. -/
def isRec20 (u : Nat) : Bool := getR20 u % 2 == 1

/-- Automaton mode of width-20 state `u`: `1` (`GE6Exact`), `2` (pure gap 2), `3` (pure gap 4),
or `4` (pure gap 5). -/
def md20 (u : Nat) : Nat := modeOfByte20 (getR20 u)

theorem md20_cases (u : Nat) : md20 u = 1 ∨ md20 u = 2 ∨ md20 u = 3 ∨ md20 u = 4 := by
  unfold md20 modeOfByte20
  split
  · exact Or.inr (Or.inl rfl)
  · split
    · exact Or.inr (Or.inr (Or.inl rfl))
    · split
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl rfl

private theorem testBit_m_ne_zero {m t : Nat} (_ht : t < 4) (hb : m.testBit t = true) :
    Nat.beq (Nat.land m (1 <<< t)) 0 = false := by
  cases h : Nat.beq (Nat.land m (1 <<< t)) 0 with
  | false => rfl
  | true =>
    have hz : Nat.land m (1 <<< t) = 0 := Nat.beq_eq.mp h
    have hbit := congrArg (fun x => x.testBit t) hz
    change (m &&& (1 <<< t)).testBit t = (0 : Nat).testBit t at hbit
    rw [Nat.testBit_and, hb, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at hbit
    simp at hbit

theorem all_nodes_ok20 {u v : Nat} (hu : u < 1048576) (hstep : stepRel20 u v) :
    (isRec20 u = true → (lab20 u).testBit 0 = true) ∧
    rk20 v ≤ rk20 u ∧
    (rk20 v = rk20 u →
      isRec20 u = true ∧ isRec20 v = true ∧ md20 v = md20 u ∧
      levelOK20 (md20 u) (kick20 v) (lab20 u) (lab20 v) = true) := by
  have hp_eq : u &&& 0x3ffff = u % 262144 := by
    rw [show (0x3ffff : Nat) = 2 ^ 18 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have ht_eq : u >>> 18 = u / 262144 := Nat.shiftRight_eq_div_pow u 18
  have hp_lt : u &&& 0x3ffff < 262144 := by rw [hp_eq]; exact Nat.mod_lt _ (by decide)
  have ht_lt : u >>> 18 < 4 := by rw [ht_eq]; omega
  have hpb := prefixBlockOK20_of_lt hp_lt
  unfold prefixBlockOK20 prefixBlockOK20' at hpb
  dsimp only at hpb
  simp only [Bool.and_eq_true] at hpb
  let p := u &&& 0x3ffff
  let hi := u >>> 18
  let blk_u := getRBlock20 p
  let lblk_u := if Nat.beq (Nat.land blk_u 0x01010101) 0 then 0 else getLBlock20 p
  have hdu_eq : getR20 u = Nat.land (Nat.shiftRight blk_u (hi <<< 3)) 255 := rfl
  have hiu_eq : labId20 u = Nat.land (Nat.shiftRight (getLBlock20 p) (hi <<< 3)) 255 := rfl
  have hblk_u_lt : blk_u < 2 ^ 32 := getRBlock20_lt p
  have hlblk_u_lt : lblk_u < 2 ^ 32 := by
    dsimp only [lblk_u]; split
    · decide
    · exact getLBlock20_lt p
  have hlane : laneOK20 u hi (getR20 u) (Nat.land (Nat.shiftRight lblk_u (hi <<< 3)) 255) = true := by
    have hhi_cases : hi = 0 ∨ hi = 1 ∨ hi = 2 ∨ hi = 3 := by omega
    rcases hhi_cases with hhi | hhi | hhi | hhi
    · have hu0 : p = u := by dsimp [p]; rw [hp_eq]; omega
      have h1 : Nat.land blk_u 255 = getR20 u := by
        rw [hdu_eq, hhi, show (0 <<< 3 : Nat) = 0 from rfl]; rfl
      have h2 : Nat.land lblk_u 255 = Nat.land (Nat.shiftRight lblk_u (hi <<< 3)) 255 := by
        rw [hhi, show (0 <<< 3 : Nat) = 0 from rfl]; rfl
      have hc : laneOK20 p 0 (Nat.land blk_u 255) (Nat.land lblk_u 255) = true := hpb.1.1.1
      rw [hu0, h1, h2] at hc
      rw [hhi] at hc ⊢; exact hc
    · have hu1 : p + 262144 = u := by dsimp [p]; rw [hp_eq]; omega
      have h1 : Nat.land (Nat.shiftRight blk_u 8) 255 = getR20 u := by
        rw [hdu_eq, hhi]; rfl
      have h2 : Nat.land (Nat.shiftRight lblk_u 8) 255 = Nat.land (Nat.shiftRight lblk_u (hi <<< 3)) 255 := by
        rw [hhi]; rfl
      have hc : laneOK20 (p + 262144) 1 (Nat.land (Nat.shiftRight blk_u 8) 255)
          (Nat.land (Nat.shiftRight lblk_u 8) 255) = true := hpb.1.1.2
      rw [hu1, h1, h2] at hc
      rw [hhi] at hc ⊢; exact hc
    · have hu2 : p + 524288 = u := by dsimp [p]; rw [hp_eq]; omega
      have h1 : Nat.land (Nat.shiftRight blk_u 16) 255 = getR20 u := by
        rw [hdu_eq, hhi]; rfl
      have h2 : Nat.land (Nat.shiftRight lblk_u 16) 255 = Nat.land (Nat.shiftRight lblk_u (hi <<< 3)) 255 := by
        rw [hhi]; rfl
      have hc : laneOK20 (p + 524288) 2 (Nat.land (Nat.shiftRight blk_u 16) 255)
          (Nat.land (Nat.shiftRight lblk_u 16) 255) = true := hpb.1.2
      rw [hu2, h1, h2] at hc
      rw [hhi] at hc ⊢; exact hc
    · have hu3 : p + 786432 = u := by dsimp [p]; rw [hp_eq]; omega
      have h1 : Nat.shiftRight blk_u 24 = getR20 u := by
        rw [hdu_eq, hhi, show (3 <<< 3 : Nat) = 24 from rfl]; exact shr24_eq_land255 hblk_u_lt
      have h2 : Nat.shiftRight lblk_u 24 = Nat.land (Nat.shiftRight lblk_u (hi <<< 3)) 255 := by
        rw [hhi, show (3 <<< 3 : Nat) = 24 from rfl]; exact shr24_eq_land255 hlblk_u_lt
      have hc : laneOK20 (p + 786432) 3 (Nat.shiftRight blk_u 24) (Nat.shiftRight lblk_u 24) = true := hpb.2
      rw [hu3, h1, h2] at hc
      rw [hhi] at hc ⊢; exact hc
  -- Unpack stepRel20
  obtain ⟨hv_lt, hv_lo_eq, hm_bit⟩ := hstep
  let ev0 := Nat.land (Nat.xor (Nat.shiftLeft u 1) (Nat.lor u (Nat.shiftRight u 1))) 0x7ffff
  let v_lo := Nat.land (Nat.xor (Nat.shiftLeft ev0 1 + 1) (Nat.lor ev0 (Nat.shiftRight ev0 1))) 0x3ffff
  let idx := Nat.shiftLeft hi 2 + Nat.land (Nat.shiftRight ev0 17) 3
  let m := Nat.land (Nat.shiftRight top4Lut20 (Nat.shiftLeft idx 2)) 15
  let blk_w := getRBlock20 v_lo
  have hblk_w_lt : blk_w < 2 ^ 32 := getRBlock20_lt v_lo
  have htv_lt : v >>> 18 < 4 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have hdw_eq : getR20 v = Nat.land (Nat.shiftRight blk_w ((v >>> 18) <<< 3)) 255 := by
    unfold getR20; rw [hv_lo_eq]; rfl
  have hdu_mod2 : Nat.land (getR20 u) 1 = getR20 u % 2 := by
    rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, land_pow2_sub1]
  unfold laneOK20 at hlane
  dsimp only at hlane
  by_cases hodd : getR20 u % 2 = 0
  · -- Transient state!
    have hbeq0 : Nat.beq (Nat.land (getR20 u) 1) 0 = true := by rw [hdu_mod2, hodd]; rfl
    rw [hbeq0] at hlane
    simp only [↓reduceIte] at hlane
    change laneTransOK20 (getR20 u) m blk_w = true at hlane
    unfold laneTransOK20 at hlane
    simp only [Bool.and_eq_true] at hlane
    have hlt_du : getR20 v < getR20 u := by
      have hmt := testBit_m_ne_zero htv_lt hm_bit
      have htv_c : v >>> 18 = 0 ∨ v >>> 18 = 1 ∨ v >>> 18 = 2 ∨ v >>> 18 = 3 := by omega
      rcases htv_c with ht | ht | ht | ht
      · have h0 := hlane.1.1.1
        rw [ht] at hmt; simp only [show (1 <<< 0 : Nat) = 1 from rfl] at hmt
        rw [hmt, Bool.false_or, Nat.ble_eq] at h0
        rw [hdw_eq, ht, show (0 <<< 3 : Nat) = 0 from rfl]; change Nat.land blk_w 255 < getR20 u; omega
      · have h1 := hlane.1.1.2
        rw [ht] at hmt; simp only [show (1 <<< 1 : Nat) = 2 from rfl] at hmt
        rw [hmt, Bool.false_or, Nat.ble_eq] at h1
        rw [hdw_eq, ht, show (1 <<< 3 : Nat) = 8 from rfl]; omega
      · have h2 := hlane.1.2
        rw [ht] at hmt; simp only [show (1 <<< 2 : Nat) = 4 from rfl] at hmt
        rw [hmt, Bool.false_or, Nat.ble_eq] at h2
        rw [hdw_eq, ht, show (2 <<< 3 : Nat) = 16 from rfl]; omega
      · have h3 := hlane.2
        rw [ht] at hmt; simp only [show (1 <<< 3 : Nat) = 8 from rfl] at hmt
        rw [hmt, Bool.false_or, Nat.ble_eq] at h3
        rw [hdw_eq, ht, show (3 <<< 3 : Nat) = 24 from rfl, ← shr24_eq_land255 hblk_w_lt]; omega
    have hrk_lt : rk20 v < rk20 u := by unfold rk20; omega
    refine ⟨fun hrec => by unfold isRec20 at hrec; rw [hodd] at hrec; simp at hrec,
            by omega, fun heq => by omega⟩
  · -- Recurrent state!
    have hdu1 : getR20 u % 2 = 1 := by omega
    have hbeq0 : Nat.beq (Nat.land (getR20 u) 1) 0 = false := by rw [hdu_mod2, hdu1]; rfl
    rw [hbeq0] at hlane
    simp only [Bool.false_eq_true, ↓reduceIte] at hlane
    have hlblk_u_eq : lblk_u = getLBlock20 p := by
      dsimp only [lblk_u]
      have hne : Nat.land blk_u 0x01010101 ≠ 0 := by
        apply land_01010101_ne_zero ht_lt
        rw [show 8 * hi = hi <<< 3 by rw [Nat.shiftLeft_eq]; omega, ← hdu_eq, hdu_mod2, hdu1]
        decide
      have hb : Nat.beq (Nat.land blk_u 0x01010101) 0 = false := by
        cases h : Nat.beq (Nat.land blk_u 0x01010101) 0
        · rfl
        · exact False.elim (hne (Nat.beq_eq.mp h))
      rw [hb]; rfl
    have hiu_arg : Nat.land (Nat.shiftRight lblk_u (hi <<< 3)) 255 = labId20 u := by
      rw [hlblk_u_eq, hiu_eq]
    rw [hiu_arg] at hlane
    change laneRecOK20 (getR20 u) (labId20 u) v_lo m blk_w = true at hlane
    unfold laneRecOK20 at hlane
    dsimp only at hlane
    simp only [Bool.and_eq_true] at hlane
    have hiu_lt : labId20 u < 182 := by
      have h := Nat.ble_eq.mp hlane.1.1; omega
    have hmode_eq : modeOfId20 (labId20 u) = modeOfByte20 (getR20 u) :=
      Nat.beq_eq.mp hlane.1.2
    have he0 := hlane.2.1.1.1
    have he1 := hlane.2.1.1.2
    have he2 := hlane.2.1.2
    have he3 := hlane.2.2
    let lblk_w := if Nat.beq (Nat.land blk_w 0x01010101) 0 then 0 else getLBlock20 v_lo
    let ktbl := if Nat.beq (Nat.land v_lo 1) 1 then okPairTrue20 else okPairFalse20
    have hlblk_w_lt : lblk_w < 2 ^ 32 := by
      dsimp only [lblk_w]; split
      · decide
      · exact getLBlock20_lt v_lo
    have hedge : recEdgeOK20 (getR20 u) (labId20 u) ktbl (getR20 v)
        (Nat.land (Nat.shiftRight lblk_w ((v >>> 18) <<< 3)) 255) = true := by
      have hmt := testBit_m_ne_zero htv_lt hm_bit
      have htv_c : v >>> 18 = 0 ∨ v >>> 18 = 1 ∨ v >>> 18 = 2 ∨ v >>> 18 = 3 := by omega
      rcases htv_c with ht | ht | ht | ht
      · rw [ht] at hmt; simp only [show (1 <<< 0 : Nat) = 1 from rfl] at hmt
        rw [hmt, Bool.false_or] at he0
        rw [hdw_eq, ht, show (0 <<< 3 : Nat) = 0 from rfl]; exact he0
      · rw [ht] at hmt; simp only [show (1 <<< 1 : Nat) = 2 from rfl] at hmt
        rw [hmt, Bool.false_or] at he1
        rw [hdw_eq, ht, show (1 <<< 3 : Nat) = 8 from rfl]; exact he1
      · rw [ht] at hmt; simp only [show (1 <<< 2 : Nat) = 4 from rfl] at hmt
        rw [hmt, Bool.false_or] at he2
        rw [hdw_eq, ht, show (2 <<< 3 : Nat) = 16 from rfl]; exact he2
      · rw [ht] at hmt; simp only [show (1 <<< 3 : Nat) = 8 from rfl] at hmt
        rw [hmt, Bool.false_or] at he3
        rw [hdw_eq, ht, show (3 <<< 3 : Nat) = 24 from rfl,
            ← shr24_eq_land255 hblk_w_lt, ← shr24_eq_land255 hlblk_w_lt]
        exact he3
    unfold recEdgeOK20 at hedge
    simp only [Bool.or_eq_true, Nat.ble_eq, Bool.and_eq_true, Nat.beq_eq] at hedge
    refine ⟨fun _ => labMask_bit0_ok hiu_lt, ?_, ?_⟩
    · rcases hedge with hdrop | ⟨heq_du, _⟩
      · unfold rk20; omega
      · unfold rk20; rw [heq_du]; exact Nat.le_refl _
    · intro hrk_eq
      rcases hedge with hdrop | ⟨heq_du, hpair⟩
      · exfalso; unfold rk20 at hrk_eq; omega
      · have hrec_u : isRec20 u = true := by unfold isRec20; rw [hdu1]; rfl
        have hrec_v : isRec20 v = true := by unfold isRec20; rw [heq_du, hdu1]; rfl
        have hmd_eq : md20 v = md20 u := by unfold md20; rw [heq_du]
        have hlblk_w_eq : lblk_w = getLBlock20 v_lo := by
          dsimp only [lblk_w]
          have hne : Nat.land blk_w 0x01010101 ≠ 0 := by
            apply land_01010101_ne_zero htv_lt
            rw [show 8 * (v >>> 18) = (v >>> 18) <<< 3 by rw [Nat.shiftLeft_eq]; omega,
                ← hdw_eq, heq_du, hdu_mod2, hdu1]
            decide
          have hb : Nat.beq (Nat.land blk_w 0x01010101) 0 = false := by
            cases h : Nat.beq (Nat.land blk_w 0x01010101) 0
            · rfl
            · exact False.elim (hne (Nat.beq_eq.mp h))
          rw [hb]; rfl
        have hiw_eq : Nat.land (Nat.shiftRight lblk_w ((v >>> 18) <<< 3)) 255 = labId20 v := by
          rw [hlblk_w_eq]; unfold labId20; rw [hv_lo_eq]; rfl
        rw [hiw_eq] at hpair
        have hiw_lt256 : labId20 v < 256 := by
          unfold labId20
          rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
          exact Nat.mod_lt _ (by decide)
        have hkick_eq : Nat.beq (Nat.land v_lo 1) 1 = kick20 v := by
          unfold kick20
          rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, land_pow2_sub1]
          have hv_and : v &&& 0x3ffff = v % 262144 := by
            rw [show (0x3ffff : Nat) = 2 ^ 18 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
          have hv_mod : v_lo % 2 = v % 2 := by
            have he : v_lo = v % 262144 := hv_lo_eq.symm.trans hv_and
            rw [he]; omega
          rw [hv_mod]
          rcases Nat.mod_two_eq_zero_or_one v with h | h <;> rw [h] <;> rfl
        have hok : okPair20 (kick20 v) (labId20 u) (labId20 v) = true := by
          unfold okPair20
          dsimp only [ktbl] at hpair
          rw [hkick_eq] at hpair
          exact hpair
        have hspec := okPair_spec hiu_lt hiw_lt256 hok
        refine ⟨hrec_u, hrec_v, hmd_eq, ?_⟩
        unfold lab20 md20
        rw [← hmode_eq]
        exact hspec.2.2

/-- Run the width-20 gap automaton in mode `m` on kick stream `k` from state `q` for `n` steps. -/
def run6 (m : Nat) (k : Nat → Bool) (q : Nat) : Nat → Option Nat
  | 0 => some q
  | n + 1 => (run6 m k q n).bind (fun q' => delta6 m q' (k n))

theorem run6_succ (m : Nat) (k : Nat → Bool) (q n : Nat) :
    run6 m k q (n + 1) = (run6 m k q n).bind (fun q' => delta6 m q' (k n)) := rfl

theorem run6_congr (m : Nat) (k1 k2 : Nat → Bool) (q n : Nat)
    (h : ∀ i, i < n → k1 i = k2 i) :
    run6 m k1 q n = run6 m k2 q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run6_succ, run6_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem delta6_lt_300 {m q q' : Nat} {k : Bool} (h : delta6 m q k = some q') : q' < 300 := by
  unfold delta6 at h
  split at h
  · split at h
    · split at h
      · simp at h; omega
      · split at h <;> simp at h; omega
    · split at h
      · dsimp only at h
        split at h
        · split at h
          · cases hnh : nextHist6Fast ((q - 5) / 5) ((q - 5) % 5 + 1) with
            | none => rw [hnh] at h; simp at h
            | some h' =>
              rw [hnh] at h; simp only [Option.some.injEq] at h; subst h
              unfold nextHist6Fast at hnh
              split at hnh
              · dsimp only at hnh; split at hnh
                · simp only [Option.some.injEq] at hnh; omega
                · simp at hnh
              · simp at hnh
          · simp at h
        · split at h
          · simp only [Option.some.injEq] at h; omega
          · simp at h
      · simp at h
  · have hp : (if m == 2 then 2 else if m == 3 then 4 else 5) ≤ 5 := by
      by_cases h2 : (m == 2) = true
      · simp [h2]
      · by_cases h3 : (m == 3) = true <;> simp [h2, h3]
    generalize (if m == 2 then 2 else if m == 3 then 4 else 5) = p at h hp
    cases k <;> dsimp only at h
    · by_cases hq5 : q < 5
      · simp only [hq5, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hq4 : q < 4
        · simp only [hq4, ↓reduceIte, Option.some.injEq] at h; omega
        · simp only [hq4, ↓reduceIte] at h; cases h
      · simp only [hq5, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hqp : q < 5 + p
        · simp only [hqp, ↓reduceIte] at h
          by_cases hqp1 : q < 5 + p - 1
          · simp only [hqp1, ↓reduceIte, Option.some.injEq] at h; omega
          · simp only [hqp1, ↓reduceIte] at h; cases h
        · simp only [hqp, ↓reduceIte] at h; cases h
    · by_cases hq5 : q < 5
      · simp only [hq5, ↓reduceIte, Option.some.injEq] at h; omega
      · simp only [hq5, ↓reduceIte] at h
        by_cases hqp : q < 5 + p
        · simp only [hqp, ↓reduceIte] at h
          by_cases hqe : (q == 5 + p - 1) = true
          · simp only [hqe, ↓reduceIte, Option.some.injEq] at h; omega
          · simp only [hqe] at h; cases h
        · simp only [hqp, ↓reduceIte] at h; cases h

private theorem exists_min_nat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ k, k < n → ¬ P k := by
  obtain ⟨N, hN⟩ := h
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases hlt : ∃ k, k < N ∧ P k
    · obtain ⟨k, hk, hPk⟩ := hlt
      exact ih k hk hPk
    · exact ⟨N, hN, fun k hk hPk => hlt ⟨k, hk, hPk⟩⟩

/-- Every infinite width-20 trajectory is absorbed into one of the four modes (`1` = `GE6Exact`,
`2` = pure gap 2, `3` = pure gap 4, `4` = pure gap 5). -/
theorem path_run20 (π : Nat → Nat) (hlt : ∀ k, π k < 1048576)
    (hstep : ∀ k, stepRel20 (π k) (π (k + 1))) :
    ∃ k_start m, (m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) ∧
      ∀ j, (run6 m (fun i => kick20 (π (k_start + i + 1))) 0 j).isSome = true := by
  obtain ⟨rmin, ⟨k_start, hrk_start⟩, hmin⟩ :=
    exists_min_nat (fun r => ∃ k, rk20 (π k) = r) ⟨rk20 (π 0), 0, rfl⟩
  have hconst_rk : ∀ j, rk20 (π (k_start + j)) = rmin := by
    intro j
    induction j with
    | zero => simpa using hrk_start
    | succ j ih =>
      have hok := all_nodes_ok20 (hlt (k_start + j)) (hstep (k_start + j))
      have hle : rk20 (π (k_start + j + 1)) ≤ rmin := by
        rw [← ih]; exact hok.2.1
      have hge : ¬ rk20 (π (k_start + j + 1)) < rmin :=
        fun hlt' => hmin _ hlt' ⟨k_start + j + 1, rfl⟩
      rw [show k_start + (j + 1) = k_start + j + 1 by omega]
      omega
  let m := md20 (π k_start)
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := md20_cases (π k_start)
  have hconst_md : ∀ j, md20 (π (k_start + j)) = m := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have hok := all_nodes_ok20 (hlt (k_start + j)) (hstep (k_start + j))
      have heq : rk20 (π (k_start + j + 1)) = rk20 (π (k_start + j)) := by
        rw [show k_start + j + 1 = k_start + (j + 1) by omega, hconst_rk (j + 1), hconst_rk j]
      have hsame := hok.2.2 heq
      rw [show k_start + (j + 1) = k_start + j + 1 by omega, hsame.2.2.1, ih]
  have hbit0 : (lab20 (π k_start)).testBit 0 = true := by
    have hok := all_nodes_ok20 (hlt k_start) (hstep k_start)
    have heq : rk20 (π (k_start + 1)) = rk20 (π k_start) := by
      have h0 := hconst_rk 0
      have h1 := hconst_rk 1
      simp only [Nat.add_zero] at h0
      rw [h1, h0]
    exact hok.1 (hok.2.2 heq).1
  have hrun : ∀ j, ∃ q, q < 300 ∧
      run6 m (fun i => kick20 (π (k_start + i + 1))) 0 j = some q ∧
      (lab20 (π (k_start + j))).testBit q = true := by
    intro j
    induction j with
    | zero => exact ⟨0, by decide, rfl, by simpa using hbit0⟩
    | succ j ih =>
      obtain ⟨q, hq300, hrun_j, hlab_j⟩ := ih
      have hok := all_nodes_ok20 (hlt (k_start + j)) (hstep (k_start + j))
      have heq : rk20 (π (k_start + j + 1)) = rk20 (π (k_start + j)) := by
        rw [show k_start + j + 1 = k_start + (j + 1) by omega, hconst_rk (j + 1), hconst_rk j]
      have hlev := (hok.2.2 heq).2.2.2
      rw [hconst_md j] at hlev
      obtain ⟨q', hdelta, hlab'⟩ := levelOK20_spec hm_cases hlev hq300 hlab_j
      refine ⟨q', delta6_lt_300 hdelta, ?_, by simpa [Nat.add_assoc] using hlab'⟩
      rw [run6_succ, hrun_j, Option.bind_some]
      exact hdelta
  refine ⟨k_start, m, hm_cases, fun j => ?_⟩
  obtain ⟨q, _, hq, _⟩ := hrun j
  rw [hq]; rfl

theorem choose_states300 {m : Nat} {k : Nat → Bool}
    (h : ∀ j, (run6 m k 0 j).isSome = true) :
    ∃ qs : Nat → Nat, qs 0 = 0 ∧ ∀ j, run6 m k 0 j = some (qs j) ∧ qs j < 300 := by
  have hq : ∀ j, ∃ q, run6 m k 0 j = some q ∧ q < 300 := by
    intro j
    cases j with
    | zero => exact ⟨0, rfl, by decide⟩
    | succ j =>
      have hs := h (j + 1)
      cases hr : run6 m k 0 (j + 1) with
      | none => rw [hr] at hs; simp at hs
      | some q =>
        have hr' := hr
        rw [run6_succ] at hr'
        cases hrj : run6 m k 0 j with
        | none => rw [hrj] at hr'; simp at hr'
        | some q0 =>
          rw [hrj, Option.bind_some] at hr'
          exact ⟨q, rfl, delta6_lt_300 hr'⟩
  let qs : Nat → Nat := fun j => Classical.choose (hq j)
  refine ⟨qs, ?_, fun j => Classical.choose_spec (hq j)⟩
  have h0 : run6 m k 0 0 = some (qs 0) := (Classical.choose_spec (hq 0)).1
  simp only [run6, Option.some.injEq] at h0
  exact h0.symm

private theorem delta6_per_eq {m p q : Nat} {k : Bool}
    (hm1 : (m == 1) = false) (hmp : (if m == 2 then 2 else if m == 3 then 4 else 5) = p) :
    delta6 m q k =
      if q < 5 then
        if k then some 5 else if q < 4 then some (q + 1) else none
      else if q < 5 + p then
        if k then if q == 5 + p - 1 then some 5 else none
        else if q < 5 + p - 1 then some (q + 1) else none
      else none := by
  unfold delta6
  simp only [hm1, Bool.false_eq_true, ↓reduceIte, hmp]

/-- Unified periodic-mode lemma: modes `2`, `3`, and `4` force `k` to be eventually periodic of
period `2`, `4`, or `5` respectively. -/
theorem periodic_of_mode20 {m : Nat} (hm : m = 2 ∨ m = 3 ∨ m = 4) (k : Nat → Bool)
    (h : ∀ j, (run6 m k 0 j).isSome = true) :
    let p := if m == 2 then 2 else if m == 3 then 4 else 5
    0 < p ∧ ∃ j0, ∀ j, j0 ≤ j → k (j + p) = k j := by
  let p := if m == 2 then 2 else if m == 3 then 4 else 5
  have hp2 : 2 ≤ p := by rcases hm with rfl | rfl | rfl <;> decide
  have hm1 : (m == 1) = false := by rcases hm with rfl | rfl | rfl <;> rfl
  have hmp : (if m == 2 then 2 else if m == 3 then 4 else 5) = p := rfl
  obtain ⟨qs, hq0, hqs⟩ := choose_states300 h
  have hstep : ∀ j, delta6 m (qs j) (k j) = some (qs (j + 1)) := by
    intro j
    have h1 := (hqs (j + 1)).1
    rw [run6_succ, (hqs j).1, Option.bind_some] at h1
    exact h1
  have hex5 : ∃ j1, qs j1 = 5 := by
    refine Classical.byContradiction fun hno => ?_
    have hne5 : ∀ j, qs j ≠ 5 := fun j hj => hno ⟨j, hj⟩
    have hlt5 : ∀ j, j ≤ 4 → qs j = j := by
      intro j
      induction j with
      | zero => intro _; exact hq0
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hs := hstep j
        rw [hprev, delta6_per_eq hm1 hmp] at hs
        simp only [show j < 5 by omega, ↓reduceIte] at hs
        cases hk : k j
        · rw [hk] at hs
          simp only [Bool.false_eq_true, ↓reduceIte, show j < 4 by omega, Option.some.injEq] at hs
          exact hs.symm
        · rw [hk] at hs
          simp only [↓reduceIte, Option.some.injEq] at hs
          exact False.elim (hne5 (j + 1) hs.symm)
    have h4 := hlt5 4 (by omega)
    have hs4 := hstep 4
    rw [h4, delta6_per_eq hm1 hmp] at hs4
    simp only [show (4 : Nat) < 5 by decide, ↓reduceIte] at hs4
    cases hk4 : k 4
    · rw [hk4] at hs4; simp at hs4
    · rw [hk4] at hs4
      simp only [↓reduceIte, Option.some.injEq] at hs4
      exact hne5 5 hs4.symm
  obtain ⟨j1, hj1⟩ := hex5
  have hcycle : ∀ i, qs (j1 + i) = 5 + i % p ∧ k (j1 + i) = decide (i % p = p - 1) := by
    intro i
    induction i with
    | zero =>
      have h0 : qs (j1 + 0) = 5 + 0 % p := by simp [hj1]
      refine ⟨h0, ?_⟩
      have hs := hstep j1
      rw [hj1, delta6_per_eq hm1 hmp] at hs
      simp only [show ¬ (5 < 5) by decide, show 5 < 5 + p by omega, ↓reduceIte] at hs
      cases hk : k j1
      · simp only [Nat.zero_mod]
        exact (decide_eq_false (by omega)).symm
      · rw [hk] at hs
        have hne : (5 == 5 + p - 1) = false := beq_false_of_ne (by omega)
        simp only [↓reduceIte, hne, Bool.false_eq_true] at hs
        cases hs
    | succ i ih =>
      obtain ⟨hqi, hki⟩ := ih
      have hs := hstep (j1 + i)
      rw [hqi, hki, delta6_per_eq hm1 hmp] at hs
      have hmod_lt : i % p < p := Nat.mod_lt i (by omega)
      simp only [show ¬ (5 + i % p < 5) by omega, show 5 + i % p < 5 + p by omega, ↓reduceIte] at hs
      have hnext : qs (j1 + (i + 1)) = 5 + (i + 1) % p := by
        rw [show j1 + (i + 1) = j1 + i + 1 by omega]
        by_cases hlast : i % p = p - 1
        · have heq_b : (5 + (p - 1) == 5 + p - 1) = true := beq_iff_eq.mpr (by omega)
          rw [hlast] at hs
          simp only [decide_true, ↓reduceIte, heq_b, Option.some.injEq] at hs
          have hwrap : (i + 1) % p = 0 := by
            have hd := Nat.div_add_mod i p
            have hmul : p * (i / p + 1) = p * (i / p) + p := by rw [Nat.mul_add, Nat.mul_one]
            have h1 : i + 1 = p * (i / p + 1) := by omega
            rw [h1, Nat.mul_mod_right]
          rw [hwrap, Nat.add_zero]; exact hs.symm
        · have hlt_last : 5 + i % p < 5 + p - 1 := by omega
          simp only [hlast, decide_false, Bool.false_eq_true, ↓reduceIte, hlt_last, Option.some.injEq] at hs
          have hinc : (i + 1) % p = i % p + 1 := by
            have := Nat.div_add_mod i p
            have h1 : i + 1 = p * (i / p) + (i % p + 1) := by omega
            rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rw [hinc, ← hs]; omega
      refine ⟨hnext, ?_⟩
      have hs2 := hstep (j1 + (i + 1))
      rw [hnext, delta6_per_eq hm1 hmp] at hs2
      have hmod2_lt : (i + 1) % p < p := Nat.mod_lt (i + 1) (by omega)
      simp only [show ¬ (5 + (i + 1) % p < 5) by omega,
        show 5 + (i + 1) % p < 5 + p by omega, ↓reduceIte] at hs2
      cases hk2 : k (j1 + (i + 1))
      · rw [hk2] at hs2
        simp only [Bool.false_eq_true, ↓reduceIte] at hs2
        by_cases hlt_p : 5 + (i + 1) % p < 5 + p - 1
        · exact (decide_eq_false (by omega)).symm
        · simp only [hlt_p, ↓reduceIte] at hs2; cases hs2
      · rw [hk2] at hs2
        simp only [↓reduceIte] at hs2
        by_cases heq_p : (5 + (i + 1) % p == 5 + p - 1) = true
        · rw [beq_iff_eq] at heq_p
          exact (decide_eq_true (by omega)).symm
        · simp only [heq_p] at hs2; cases hs2
  refine ⟨by omega, j1, fun j hj => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = j1 + i := ⟨j - j1, by omega⟩
  have c1 := (hcycle i).2
  have c2 := (hcycle (i + p)).2
  rw [show j1 + (i + p) = j1 + i + p by omega] at c2
  rw [c2, c1, Nat.add_mod_right]

/-! ## Simulation relation for `delta6 1` (`simRel6`, `kick_result6`, `sim6_step`) -/

def simRel6 (p q : Nat) : Bool :=
  decide (5 ≤ p) && decide (p < 300) && decide (5 ≤ q) && decide (q < 300) &&
  ((p - 5) % 5 == (q - 5) % 5) &&
  hSub6 ((p - 5) / 5) ((q - 5) / 5)

private def kickRes6Check (q : Nat) : Bool :=
  match delta6 1 q true with
  | none => true
  | some q' => simRel6 5 q'

private theorem kickRes6_raw : allBelow20 kickRes6Check 300 = true := by decide +kernel

theorem kick_result6 {q q' : Nat} (hq : q < 300) (h : delta6 1 q true = some q') :
    simRel6 5 q' = true := by
  have hc := allBelow20_at kickRes6_raw hq
  unfold kickRes6Check at hc
  rw [h] at hc
  exact hc

private def histSim6Entry (h1 h2 g : Nat) : Bool :=
  !hSub6 h1 h2 ||
  match nextHist6Fast h2 g with
  | none => true
  | some h2' =>
    match nextHist6Fast h1 g with
    | none => false
    | some h1' => decide (h1' < 59) && decide (h2' < 59) && hSub6 h1' h2'

private def histSim6Row (h1 : Nat) : Bool :=
  allBelow20 (fun h2 =>
    histSim6Entry h1 h2 2 && histSim6Entry h1 h2 3 &&
    histSim6Entry h1 h2 4 && histSim6Entry h1 h2 5) 59

private theorem histSim6_raw : allBelow20 histSim6Row 59 = true := by decide +kernel

theorem sim6_step {p q q' : Nat} (hp : p < 300) (hq : q < 300) (hs : simRel6 p q = true)
    (k : Bool) (hd : delta6 1 q k = some q') :
    ∃ p', p' < 300 ∧ delta6 1 p k = some p' ∧ simRel6 p' q' = true := by
  unfold simRel6 at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
  obtain ⟨⟨⟨⟨⟨hp5, _⟩, hq5⟩, _⟩, hmod⟩, hsub⟩ := hs
  have hp_not5 : ¬ (p < 5) := by omega
  have hq_not5 : ¬ (q < 5) := by omega
  cases k
  · unfold delta6 at hd
    simp only [beq_self_eq_true, ↓reduceIte, hq_not5, hq, Bool.false_eq_true] at hd
    split at hd
    · rename_i hs_lt
      simp only [Option.some.injEq] at hd
      subst hd
      have hps_lt : (p - 5) % 5 < 4 := by omega
      refine ⟨p + 1, by omega, ?_, ?_⟩
      · unfold delta6
        simp only [beq_self_eq_true, ↓reduceIte, hp_not5, hp, Bool.false_eq_true, hps_lt]
      · unfold simRel6
        have hp_div : (p + 1 - 5) / 5 = (p - 5) / 5 := by omega
        have hq_div : (q + 1 - 5) / 5 = (q - 5) / 5 := by omega
        have hpq_mod : (p + 1 - 5) % 5 = (q + 1 - 5) % 5 := by omega
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        refine ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, hpq_mod⟩, ?_⟩
        rw [hp_div, hq_div]
        exact hsub
    · simp at hd
  · unfold delta6 at hd
    simp only [beq_self_eq_true, ↓reduceIte, hq_not5, hq] at hd
    split at hd
    · rename_i hs1
      cases hnh2 : nextHist6Fast ((q - 5) / 5) ((q - 5) % 5 + 1) with
      | none => rw [hnh2] at hd; simp at hd
      | some h2' =>
        rw [hnh2] at hd
        simp only [Option.some.injEq] at hd
        subst hd
        have hr := allBelow20_at histSim6_raw (show (p - 5) / 5 < 59 by omega)
        have hc := allBelow20_at hr (show (q - 5) / 5 < 59 by omega)
        simp only [Bool.and_eq_true] at hc
        have hg : (q - 5) % 5 + 1 = 2 ∨ (q - 5) % 5 + 1 = 3 ∨
            (q - 5) % 5 + 1 = 4 ∨ (q - 5) % 5 + 1 = 5 := by omega
        have hentry : histSim6Entry ((p - 5) / 5) ((q - 5) / 5) ((q - 5) % 5 + 1) = true := by
          rcases hg with h | h | h | h <;> rw [h]
          · exact hc.1.1.1
          · exact hc.1.1.2
          · exact hc.1.2
          · exact hc.2
        unfold histSim6Entry at hentry
        rw [hsub, hnh2] at hentry
        simp only [Bool.not_true, Bool.false_or] at hentry
        cases hnh1 : nextHist6Fast ((p - 5) / 5) ((q - 5) % 5 + 1) with
        | none => rw [hnh1] at hentry; exact Bool.noConfusion hentry
        | some h1' =>
          rw [hnh1] at hentry
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hentry
          obtain ⟨⟨hh1', hh2'⟩, hsub'⟩ := hentry
          refine ⟨5 + 5 * h1', by omega, ?_, ?_⟩
          · unfold delta6
            simp only [beq_self_eq_true, ↓reduceIte, hp_not5, hp, hmod, hs1, hnh1]
          · unfold simRel6
            have hdiv1 : (5 + 5 * h1' - 5) / 5 = h1' := by omega
            have hdiv2 : (5 + 5 * h2' - 5) / 5 = h2' := by omega
            have hmod12 : (5 + 5 * h1' - 5) % 5 = (5 + 5 * h2' - 5) % 5 := by omega
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
            refine ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, hmod12⟩, ?_⟩
            rw [hdiv1, hdiv2]
            exact hsub'
    · simp at hd

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
