module
public import Ruliology.CellularAutomata.Rule30VacuumGapAncestry
public meta import Lean.Elab.Term

/-!
# The ancestors of a wide black interval repeat every 192 cells

Which rows can come before a wide black interval? If a row is black on [l, r] after h ticks, with
1 ≤ h ≤ 1,015,809, then it repeats every 192 cells on [l−h, r−12h−1343220] (`black_slab_period`). In
particular every row that becomes all black after h ticks has period 192 (`black_ancestor_period`).
Through `Rule30VacuumGapAncestry.white_run_of_slab_period` this limits white runs. In any column of any
configuration with a leftmost black cell, a white run of length L read from age a at distance m from the
left edge satisfies 5L + 4H ≤ 5m + 400 for every H from 96 to 1,015,809 with 15H + 1343223 ≤ m and
2H + 1 ≤ a (`white_every_column`). At the centre of the single seed, L + 812,568 ≤ a from
a = 16,580,358 on (`white_seed_far`).

Up to a shift, the ancestors of the all-black row at these depths are at most 39 rows. They are packed
into one integer, a ring of 192 cells each, and stepped forward from the greatest depth. An isolated
black cell in the image fixes the predecessor two cells to its west and beyond (`west_of_marker`). So
each ring carries a token that jumps, tick by tick, to the next isolated black cell, and the distance it
travels bounds the cells lost in the east (`jump_sound`). It is about 12 per tick, where charging a full
period would cost 384. Where a ring has no isolated black cell left, a longer block 0 1^(3k+1) 0 still
leaves one predecessor, or a second predecessor is exhibited, and there are never more than two
(`slow_sound`). Four stretches of 4,096 ticks are checked side by side.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30BlackAncestorCensus
set_option autoImplicit false

open Rule30Realization (evol)
open Rule30Jen (rule)
open Rule30TraceEdge (HasLeftEdge)
open Rule30InverseSpatialPeriod (Period two_predecessors WhiteCofinal frequent_of_period translated
  white_determines_left)
open Rule30VacuumGapAncestry (Uniform PeriodOn white_run_of_slab_period)

/-! ## Synchronising blocks -/

/-- A white cell, then 3k+1 black cells to its west, then a white cell. -/
private def Block (y : Int → Bool) (j : Int) (k : Nat) : Prop :=
  y j = false ∧ (∀ n : Nat, 1 ≤ n → n ≤ 3*k+1 → y (j-(n:Int)) = true) ∧ y (j-((3*k+2:Nat):Int)) = false

private theorem leftward (x : Int → Bool) (j : Int) : x (j-1) = xor (evol x 1 j) (x j || x (j+1)) :=
  Rule30Realization.rule_left _ _ _

/-- A block in the image makes the predecessor black just west of it. -/
private theorem block_pins {x : Int → Bool} {j : Int} {k : Nat} (block : Block (evol x 1) j k) :
    x (j-((3*k+2:Nat):Int)-1) = true := by
  obtain ⟨w,b,w'⟩ := block
  have pair : ∀ i, i ≤ k → xor (x (j-((3*i:Nat):Int)-1)) (x (j-((3*i:Nat):Int)-2)) = true := by
    intro i
    induction i with
    | zero =>
      intro _
      have e0 := leftward x j
      have e1 := leftward x (j-1)
      rw [w] at e0
      rw [show evol x 1 (j-1)=true from b 1 (by omega) (by omega),show j-1-1=j-2 by omega,
        show j-1+1=j by omega] at e1
      simp only [Nat.mul_zero,Int.natCast_zero,Int.sub_zero]
      rw [e1,e0]
      cases x j <;> cases x (j+1) <;> rfl
    | succ i ih =>
      intro hi
      have p := ih (by omega)
      generalize hc : j-((3*i:Nat):Int)=c at p
      have e2 := leftward x (c-2)
      have e3 := leftward x (c-3)
      have e4 := leftward x (c-4)
      have b2 := b (3*i+2) (by omega) (by omega)
      have b3 := b (3*i+3) (by omega) (by omega)
      have b4 := b (3*i+4) (by omega) (by omega)
      rw [show j-((3*i+2:Nat):Int)=c-2 by omega] at b2
      rw [show j-((3*i+3:Nat):Int)=c-3 by omega] at b3
      rw [show j-((3*i+4:Nat):Int)=c-4 by omega] at b4
      rw [b2,show c-2-1=c-3 by omega,show c-2+1=c-1 by omega] at e2
      rw [b3,show c-3-1=c-4 by omega,show c-3+1=c-2 by omega] at e3
      rw [b4,show c-4-1=c-5 by omega,show c-4+1=c-3 by omega] at e4
      rw [show j-((3*(i+1):Nat):Int)-1=c-4 by omega,show j-((3*(i+1):Nat):Int)-2=c-5 by omega,e4,e3,e2]
      revert p
      cases x (c-1) <;> cases x (c-2) <;> decide
  have p := pair k (Nat.le_refl k)
  have e := leftward x (j-((3*k+2:Nat):Int))
  rw [w',show j-((3*k+2:Nat):Int)=j-((3*k:Nat):Int)-2 by omega,
    show j-((3*k:Nat):Int)-2+1=j-((3*k:Nat):Int)-1 by omega] at e
  rw [show j-((3*k+2:Nat):Int)-1=j-((3*k:Nat):Int)-2-1 by omega,e]
  revert p
  cases x (j-((3*k:Nat):Int)-1) <;> cases x (j-((3*k:Nat):Int)-2) <;> decide

/-- A periodic image that contains a block has one predecessor. -/
private theorem unique_of_block {x z : Int → Bool} (same : evol x 1 = evol z 1) {p : Nat} (pos : 0 < p)
    (per : Period (evol x 1) p) {j : Int} {k : Nat} (block : Block (evol x 1) j k) : x = z := by
  funext i
  obtain ⟨n,hn⟩ : ∃ n : Nat, i-j+((3*k+3:Nat):Int) ≤ n := ⟨(i-j+((3*k+3:Nat):Int)).toNat,by omega⟩
  have wide : (n:Int) ≤ (n:Int)*(p:Int) := by
    have := Nat.mul_le_mul_left n pos
    rw [←Int.natCast_mul]
    omega
  have move (q : Int) : evol x 1 (q+(n:Int)*(p:Int))=evol x 1 q :=
    Rule30PeriodicPreimageDepth.shift_int per n q
  have far : Block (evol x 1) (j+(n:Int)*(p:Int)) k := by
    refine ⟨(move j).trans block.1,fun r h1 h2 => ?_,?_⟩
    · rw [show j+(n:Int)*(p:Int)-(r:Int)=j-(r:Int)+(n:Int)*(p:Int) by omega,move]
      exact block.2.1 r h1 h2
    · rw [show j+(n:Int)*(p:Int)-((3*k+2:Nat):Int)=j-((3*k+2:Nat):Int)+(n:Int)*(p:Int) by omega,move]
      exact block.2.2
  have far' := far
  rw [same] at far'
  exact white_determines_left same far.2.2 ((block_pins far).trans (block_pins far').symm) i (by omega)

/-! ## Packed rows -/

/-- Lane i of a packed integer. -/
private def field (W i : Nat) : Nat := (W >>> (212*i)) % 2^212

private theorem field_bit (W i : Nat) {b : Nat} (hb : b < 212) :
    (field W i).testBit b = W.testBit (212*i+b) := by
  unfold field
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp [hb]

private theorem field_top (W i : Nat) {b : Nat} (hb : 212 ≤ b) : (field W i).testBit b = false := by
  unfold field
  rw [Nat.testBit_mod_two_pow]
  simp [show ¬b < 212 by omega]

private theorem field_lt (W i : Nat) : field W i < 2^212 := Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem field_eq {W i v : Nat} (hv : v < 2^212)
    (h : ∀ b, b < 212 → W.testBit (212*i+b) = v.testBit b) : field W i = v := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 212
  · rw [field_bit W i hb,h b hb]
  · rw [field_top W i (by omega),Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv
      (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem field_land (A B i : Nat) : field (Nat.land A B) i = field A i &&& field B i := by
  apply field_eq (Nat.lt_of_le_of_lt Nat.and_le_left (field_lt A i))
  intro b hb
  rw [Nat.testBit_and,field_bit A i hb,field_bit B i hb]
  exact Nat.testBit_and ..

private theorem field_lor (A B i : Nat) : field (Nat.lor A B) i = field A i ||| field B i := by
  apply field_eq (Nat.or_lt_two_pow (field_lt A i) (field_lt B i))
  intro b hb
  rw [Nat.testBit_or,field_bit A i hb,field_bit B i hb]
  exact Nat.testBit_or ..

private theorem field_xor (A B i : Nat) : field (Nat.xor A B) i = field A i ^^^ field B i := by
  apply field_eq (Nat.xor_lt_two_pow (field_lt A i) (field_lt B i))
  intro b hb
  rw [Nat.testBit_xor,field_bit A i hb,field_bit B i hb]
  exact Nat.testBit_xor ..

private theorem field_add {A B : Nat} (small : ∀ i, field A i+field B i < 2^212) (i : Nat) :
    field (Nat.add A B) i = field A i+field B i := by
  have split (W i : Nat) : W % 2^(212*(i+1)) = W % 2^(212*i)+2^(212*i)*field W i := by
    unfold field
    rw [Nat.shiftRight_eq_div_pow,Nat.mul_succ,Nat.pow_add,Nat.mod_mul]
  have low : ∀ i, A % 2^(212*i)+B % 2^(212*i) < 2^(212*i) := by
    intro i
    induction i with
    | zero => rw [Nat.mul_zero,Nat.pow_zero,Nat.mod_one,Nat.mod_one]; decide
    | succ i ih =>
      rw [split,split,Nat.mul_succ,Nat.pow_add]
      have h := Nat.mul_le_mul_left (2^(212*i)) (Nat.succ_le_of_lt (small i))
      rw [Nat.mul_succ,Nat.mul_add] at h
      omega
  have h := low i
  have d : (A+B)/2^(212*i)=A/2^(212*i)+B/2^(212*i) := by
    have pos := Nat.two_pow_pos (212*i)
    have a := Nat.div_add_mod A (2^(212*i))
    have b := Nat.div_add_mod B (2^(212*i))
    apply Nat.div_eq_of_lt_le
    · rw [Nat.add_mul,Nat.mul_comm (A/_),Nat.mul_comm (B/_)]; omega
    · rw [Nat.succ_mul,Nat.add_mul,Nat.mul_comm (A/_),Nat.mul_comm (B/_)]; omega
  have s := small i
  unfold field at s ⊢
  change ((A+B)>>>(212*i)) % 2^212 = _
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow] at *
  rw [d,Nat.add_mod,Nat.mod_eq_of_lt s]

/-- The same lane 156 times. -/
private def rep (v : Nat) : Nat := Nat.rec 0 (fun _ r => Nat.add (Nat.mul r (Nat.pow 2 212)) v) 156

private theorem field_rep {v : Nat} (hv : v < 2^212) (i : Nat) :
    field (rep v) i = if i < 156 then v else 0 := by
  have h : ∀ n i, field (Nat.rec 0 (fun _ r => Nat.add (Nat.mul r (Nat.pow 2 212)) v) n) i =
      if i < n then v else 0 := by
    intro n
    induction n with
    | zero =>
      intro i
      change field 0 i = _
      unfold field
      rw [Nat.zero_shiftRight,Nat.zero_mod,ite_eq_right (Nat.not_lt_zero i)]
    | succ n ih =>
      intro i
      generalize e : (Nat.rec 0 (fun _ r => Nat.add (Nat.mul r (Nat.pow 2 212)) v) n : Nat) = r at ih
      change field (Nat.add (Nat.mul (Nat.rec 0 (fun _ r => Nat.add (Nat.mul r (Nat.pow 2 212)) v) n)
        (Nat.pow 2 212)) v) i = _
      rw [e]
      change field (r*2^212+v) i = _
      cases i with
      | zero =>
        unfold field
        rw [Nat.mul_zero,Nat.shiftRight_zero,Nat.add_comm,Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hv,ite_eq_left (Nat.succ_pos n)]
      | succ i =>
        have down : (r*2^212+v)>>>212=r := by
          rw [Nat.shiftRight_eq_div_pow,Nat.add_comm,Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
            Nat.div_eq_of_lt hv,Nat.zero_add]
        have := ih i
        unfold field at this ⊢
        rw [show 212*(i+1)=212+212*i by omega,Nat.shiftRight_add,down,this]
        simp only [Nat.add_lt_add_iff_right]
  exact h 156 i

private def LOW : Nat := rep 1
private def FULL : Nat := rep (Nat.sub (Nat.pow 2 192) 1)
private def HIGH : Nat := rep (Nat.sub (Nat.pow 2 192) 2)
private def GUARD : Nat := rep (Nat.pow 2 192)
private def MARK : Nat := rep (Nat.sub (Nat.pow 2 189) 2)

private theorem patterns : ((List.range 212).all fun b =>
    ((2^192-2).testBit b == decide (1 ≤ b ∧ b < 192)) && ((1).testBit b == decide (b=0)) &&
    ((2^192-1).testBit b == decide (b < 192)) && ((2^192).testBit b == decide (b=192)) &&
    ((2^189-2).testBit b == decide (1 ≤ b ∧ b < 189))) = true := by decide +kernel

private theorem masks (i : Nat) {b : Nat} (hb : b < 212) :
    HIGH.testBit (212*i+b) = decide (i < 156 ∧ 1 ≤ b ∧ b < 192) ∧
    LOW.testBit (212*i+b) = decide (i < 156 ∧ b=0) ∧
    FULL.testBit (212*i+b) = decide (i < 156 ∧ b < 192) ∧
    GUARD.testBit (212*i+b) = decide (i < 156 ∧ b=192) ∧
    MARK.testBit (212*i+b) = decide (i < 156 ∧ 1 ≤ b ∧ b < 189) := by
  have h := List.all_eq_true.mp patterns b (List.mem_range.mpr hb)
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
  have go {v : Nat} (hv : v < 2^212) :
      (rep v).testBit (212*i+b) = (decide (i < 156) && v.testBit b) := by
    rw [←field_bit _ _ hb,field_rep hv]
    by_cases h : i < 156
    · simp [h]
    · simp [h]
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (go (by decide)).trans (by change (_ && (2^192-2).testBit b)=_; rw [h1]; simp)
  · exact (go (by decide)).trans (by rw [h2]; simp)
  · exact (go (by decide)).trans (by change (_ && (2^192-1).testBit b)=_; rw [h3]; simp)
  · exact (go (by decide)).trans (by change (_ && (2^192).testBit b)=_; rw [h4]; simp)
  · exact (go (by decide)).trans (by change (_ && (2^189-2).testBit b)=_; rw [h5]; simp)

/-- Every ring turned one cell east. -/
private def rl (W : Nat) : Nat :=
  Nat.lor (Nat.land (Nat.shiftLeft W 1) HIGH) (Nat.land (Nat.shiftRight W 191) LOW)
/-- Every ring turned one cell west. -/
private def rr (W : Nat) : Nat :=
  Nat.lor (Nat.shiftRight (Nat.land W HIGH) 1) (Nat.shiftLeft (Nat.land W LOW) 191)
/-- One tick of rule 30 on every ring. -/
private def next (W : Nat) : Nat := Nat.xor (rl W) (Nat.lor W (rr W))

/-- Row i of a packed integer, on the whole line. -/
private def cell (W i : Nat) (j : Int) : Bool := W.testBit (212*i+(j%192).toNat)

private theorem rl_bit (W : Nat) {i b : Nat} (hi : i < 156) (hb : b < 192) :
    (rl W).testBit (212*i+b) = W.testBit (212*i+(if b=0 then 191 else b-1)) := by
  change ((W <<< 1 &&& HIGH) ||| (W >>> 191 &&& LOW)).testBit _ = _
  obtain ⟨h1,h2,_⟩ := masks i (show b < 212 by omega)
  rw [Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,h1,h2,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  by_cases h : b=0
  · subst h
    simp [hi,Nat.add_comm]
  · rw [ite_eq_right h,show 212*i+b-1=212*i+(b-1) by omega]
    simp [h,hi,hb,show 1 ≤ b by omega,show 1 ≤ 212*i+b by omega]

private theorem rr_bit (W : Nat) {i b : Nat} (hi : i < 156) (hb : b < 192) :
    (rr W).testBit (212*i+b) = W.testBit (212*i+(if b=191 then 0 else b+1)) := by
  change ((W &&& HIGH) >>> 1 ||| (W &&& LOW) <<< 191).testBit _ = _
  obtain ⟨h1,_⟩ := masks i (show b+1 < 212 by omega)
  rw [Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,Nat.testBit_and,Nat.testBit_and,
    show 1+(212*i+b)=212*i+(b+1) by omega,h1]
  by_cases h : b=191
  · subst h
    obtain ⟨_,l,_⟩ := masks i (show 0 < 212 by omega)
    rw [show 212*i+191-191=212*i+0 by omega,l]
    simp [hi]
  · have l : (decide (212*i+b ≥ 191) &&
        (W.testBit (212*i+b-191) && LOW.testBit (212*i+b-191)))=false := by
      by_cases big : 191 ≤ 212*i+b
      · obtain ⟨_,l,_⟩ := masks (i-1) (b:=b+21) (by omega)
        rw [show 212*i+b-191=212*(i-1)+(b+21) by omega,l]
        simp
      · simp [big]
    rw [l,ite_eq_right h]
    simp [hi,show b+1 < 192 by omega]

private theorem place (j : Int) : ∃ b : Nat, b < 192 ∧ (j%192).toNat=b ∧ (b:Int)=j%192 :=
  ⟨(j%192).toNat,by omega,rfl,by omega⟩

private theorem rl_cell (W : Nat) {i : Nat} (hi : i < 156) (j : Int) :
    cell (rl W) i j = cell W i (j-1) := by
  obtain ⟨b,hb,e,e'⟩ := place j
  unfold cell
  rw [e,rl_bit W hi hb]
  by_cases h : b=0
  · rw [ite_eq_left h,show ((j-1)%192).toNat=191 by omega]
  · rw [ite_eq_right h,show ((j-1)%192).toNat=b-1 by omega]

private theorem rr_cell (W : Nat) {i : Nat} (hi : i < 156) (j : Int) :
    cell (rr W) i j = cell W i (j+1) := by
  obtain ⟨b,hb,e,e'⟩ := place j
  unfold cell
  rw [e,rr_bit W hi hb]
  by_cases h : b=191
  · rw [ite_eq_left h,show ((j+1)%192).toNat=0 by omega]
  · rw [ite_eq_right h,show ((j+1)%192).toNat=b+1 by omega]

private theorem cell_xor (A B i : Nat) (j : Int) :
    cell (Nat.xor A B) i j=xor (cell A i j) (cell B i j) :=
  Nat.testBit_xor ..
private theorem cell_or (A B i : Nat) (j : Int) : cell (Nat.lor A B) i j=(cell A i j || cell B i j) :=
  Nat.testBit_or ..
private theorem cell_and (A B i : Nat) (j : Int) : cell (Nat.land A B) i j=(cell A i j && cell B i j) :=
  Nat.testBit_and ..

private theorem next_cell (W : Nat) {i : Nat} (hi : i < 156) : cell (next W) i = evol (cell W i) 1 := by
  funext j
  unfold next
  rw [cell_xor,cell_or,rl_cell W hi,rr_cell W hi]
  change _ = rule _ _ _
  unfold rule
  rfl

private theorem cell_period (W i : Nat) : Period (cell W i) 192 := by
  intro j
  unfold cell
  rw [show ((j+(192:Nat))%192).toNat=(j%192).toNat by omega]

/-- The rings alone, without the word above them. -/
private theorem trim_cell (W : Nat) {i : Nat} (hi : i < 156) : cell (Nat.land W FULL) i = cell W i := by
  funext j
  obtain ⟨b,hb,e,_⟩ := place j
  rw [cell_and]
  unfold cell
  rw [e,(masks i (show b < 212 by omega)).2.2.1]
  simp [hi,hb]

/-- Every ring of m has a cell set. -/
private def full (m : Nat) : Bool := Nat.beq (Nat.land (Nat.add (Nat.land m FULL) FULL) GUARD) GUARD

private theorem field_full (i : Nat) : field FULL i = if i < 156 then 2^192-1 else 0 :=
  field_rep (by decide) i
private theorem field_guard (i : Nat) : field GUARD i = if i < 156 then 2^192 else 0 :=
  field_rep (by decide) i

private theorem trim (t : Nat) : t &&& (2^192-1) = t % 2^192 := Nat.and_two_pow_sub_one_eq_mod t 192

private theorem full_sound {m : Nat} (h : full m = true) {i : Nat} (hi : i < 156) :
    field m i % 2^192 ≠ 0 := by
  intro zero
  have e : field (Nat.land (Nat.add (Nat.land m FULL) FULL) GUARD) i=field GUARD i :=
    congrArg (fun W => field W i) (Nat.eq_of_beq_eq_true h)
  have low (i : Nat) : field (Nat.land m FULL) i ≤ 2^192-1 := by
    rw [field_land,field_full]
    exact Nat.le_trans Nat.and_le_right (by split <;> omega)
  rw [field_land,field_add (fun i => by
    have := low i
    rw [field_full]
    split <;> omega),field_land,field_full,field_guard,ite_eq_left hi,ite_eq_left hi,trim,zero] at e
  exact absurd e (by decide)

private theorem some_bit {v n : Nat} (h : v % 2^n ≠ 0) : ∃ b, b < n ∧ v.testBit b = true := by
  obtain ⟨b,hb⟩ := Nat.exists_testBit_of_ne_zero h
  rw [Nat.testBit_mod_two_pow] at hb
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hb
  exact ⟨b,hb⟩

/-! ## The search for predecessors -/

/-- Cells of X that are black with both neighbours white. -/
private def lone (X : Nat) : Nat := Nat.xor X (Nat.land X (Nat.lor (rl X) (rr X)))

private theorem drop_and (a b : Bool) : xor a (a && b)=(a && !b) := by cases a <;> cases b <;> rfl

private theorem lone_sound {X i : Nat} (hi : i < 156) {j : Int} (h : cell (lone X) i j=true) :
    Block (cell X i) (j+1) 0 := by
  unfold lone at h
  rw [cell_xor,cell_and,drop_and,cell_or,rl_cell X hi,rr_cell X hi] at h
  simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff] at h
  refine ⟨h.2.2,fun n h1 h2 => ?_,?_⟩
  · rw [show j+1-(n:Int)=j by omega]
    exact h.1
  · rw [show j+1-((3*0+2:Nat):Int)=j-1 by omega]
    exact h.2.1

/-- Black cells with exactly n black cells to their west before a white one. -/
private def runs (X n : Nat) : Nat :=
  Nat.rec (Nat.xor X (Nat.land X (rl X))) (fun _ Z => Nat.land X (rl Z)) n

private theorem runs_sound {X i : Nat} (hi : i < 156) : ∀ (n : Nat) (j : Int),
    cell (runs X n) i j=true →
    (∀ t : Nat, t ≤ n → cell X i (j-(t:Int))=true) ∧ cell X i (j-((n+1:Nat):Int))=false := by
  intro n
  induction n with
  | zero =>
    intro j h
    change cell (Nat.xor X (Nat.land X (rl X))) i j=true at h
    rw [cell_xor,cell_and,drop_and,rl_cell X hi] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    refine ⟨fun t ht => ?_,h.2⟩
    rw [show j-(t:Int)=j by omega]
    exact h.1
  | succ n ih =>
    intro j h
    change cell (Nat.land X (rl (runs X n))) i j=true at h
    rw [cell_and,rl_cell _ hi,Bool.and_eq_true] at h
    obtain ⟨a,b⟩ := ih _ h.2
    refine ⟨fun t ht => ?_,?_⟩
    · cases t with
      | zero => simpa using h.1
      | succ t =>
        rw [show j-((t+1:Nat):Int)=j-1-(t:Int) by omega]
        exact a t (by omega)
    · rw [show j-((n+1+1:Nat):Int)=j-1-((n+1:Nat):Int) by omega]
      exact b

/-- East ends of the black runs of length 1, 4, …, 3k+1. -/
private def ends (X k : Nat) : Nat :=
  Nat.rec (lone X) (fun k A => Nat.lor A
    (Nat.xor (runs X (3*(k+1))) (Nat.land (runs X (3*(k+1))) (rr X)))) k

private theorem ends_sound {X i : Nat} (hi : i < 156) : ∀ (k : Nat) (j : Int),
    cell (ends X k) i j=true →
    ∃ n, Block (cell X i) (j+1) n := by
  intro k
  induction k with
  | zero => exact fun j h => ⟨0,lone_sound hi h⟩
  | succ k ih =>
    intro j h
    change cell (Nat.lor (ends X k)
      (Nat.xor (runs X (3*(k+1))) (Nat.land (runs X (3*(k+1))) (rr X)))) i j=true at h
    rw [cell_or,Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih j h
    · rw [cell_xor,cell_and,drop_and,rr_cell X hi] at h
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
      obtain ⟨a,b⟩ := runs_sound hi _ j h.1
      refine ⟨k+1,h.2,fun n h1 h2 => ?_,?_⟩
      · rw [show j+1-(n:Int)=j-((n-1:Nat):Int) by omega]
        exact a _ (by omega)
      · rw [show j+1-((3*(k+1)+2:Nat):Int)=j-((3*(k+1)+1:Nat):Int) by omega]
        exact b

/-- Every ring turned p cells east. -/
private def turn (W p : Nat) : Nat := Nat.rec W (fun _ Z => rl Z) p

private theorem turn_cell (W : Nat) {i : Nat} (hi : i < 156) (p : Nat) :
    ∀ j : Int, cell (turn W p) i j=cell W i (j-(p:Int)) := by
  induction p with
  | zero =>
    intro j
    change cell W i j=_
    rw [Int.natCast_zero,Int.sub_zero]
  | succ p ih =>
    intro j
    change cell (rl (turn W p)) i j=_
    rw [rl_cell _ hi,ih,show j-1-(p:Int)=j-((p+1:Nat):Int) by omega]

/-- Ring i as one integer. -/
private def lane (W i : Nat) : Nat := Nat.mod (Nat.shiftRight W (Nat.mul 212 i)) (Nat.pow 2 192)

private theorem lane_bit (W i : Nat) {b : Nat} (hb : b < 192) :
    (lane W i).testBit b=W.testBit (212*i+b) := by
  change ((W >>> (212*i)) % 2^192).testBit b=_
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp [hb]

private theorem lane_top (W i : Nat) {b : Nat} (hb : ¬b < 192) : (lane W i).testBit b=false := by
  change ((W >>> (212*i)) % 2^192).testBit b=false
  rw [Nat.testBit_mod_two_pow]
  simp [hb]

private theorem lane_same {A B i j : Nat} (h : lane A i=lane B j) : cell A i=cell B j := by
  funext q
  obtain ⟨b,hb,e,_⟩ := place q
  unfold cell
  rw [e,←lane_bit A i hb,←lane_bit B j hb,h]

private theorem lane_differ {A B i j : Nat} (h : cell A i=cell B j) : lane A i=lane B j := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 192
  · rw [lane_bit A i hb,lane_bit B j hb]
    have := congrFun h (b:Int)
    unfold cell at this
    rwa [show ((b:Int)%192).toNat=b by omega] at this
  · rw [lane_top A i hb,lane_top B j hb]

private theorem cell_of_bit {W i b : Nat} (hb : b < 192) : cell W i (b:Int)=W.testBit (212*i+b) := by
  unfold cell
  rw [show ((b:Int)%192).toNat=b by omega]

private theorem lane_some {W i : Nat} (h : Nat.beq (lane W i) 0=false) :
    ∃ q, cell W i q=true := by
  apply Classical.byContradiction
  intro no
  have : lane W i=0 := by
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.zero_testBit]
    by_cases hb : b < 192
    · rw [lane_bit W i hb,←cell_of_bit hb]
      cases t : cell W i (b:Int)
      · rfl
      · exact absurd ⟨_,t⟩ no
    · exact lane_top W i hb
  rw [this] at h
  exact absurd h (by decide)

private theorem white_ring {W i : Nat} (h : Nat.beq (lane W i) (Nat.sub (Nat.pow 2 192) 1)=false) :
    ∃ q, cell W i q=false := by
  apply Classical.byContradiction
  intro no
  have : lane W i=2^192-1 := by
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hb : b < 192
    · rw [lane_bit W i hb]
      cases c : W.testBit (212*i+b)
      · refine absurd ⟨(b:Int),?_⟩ no
        unfold cell
        rwa [show ((b:Int)%192).toNat=b by omega]
      · simp [hb]
    · rw [lane_top W i hb]
      simp [hb]
  rw [this] at h
  exact absurd h (by decide +kernel)

/-- Ring i of X holds a white cell and has a second predecessor: ring j of Y turned p cells. -/
private def pair (Y X i j p : Nat) : Bool :=
  Nat.beq (lane (turn X p) j) (lane X i) &&
    (!(Nat.beq (lane (turn Y p) j) (lane Y i)) && !(Nat.beq (lane X i) (Nat.sub (Nat.pow 2 192) 1)))

/-- All predecessors of ring i of X are known: its own ring of Y, or two rings of the same block
of 39. -/
private def known (Y X i : Nat) : Bool :=
  !(Nat.beq (lane (ends X 11) i) 0) ||
    (List.range 39).any (fun j => pair Y X i (Nat.add (Nat.mul 39 (Nat.div i 39)) j) 0) ||
    [3,6,12,24,48,96].any (fun p => pair Y X i i p)

private def slow (Y X : Nat) : Bool := full (ends X 11) || (List.range 156).all (known Y X)

/-- The row x is a ring of Y in the same block of 39 as ring i, moved along the line. -/
private def Behind (Y i : Nat) (x : Int → Bool) : Prop :=
  ∃ j, j < 156 ∧ j/39=i/39 ∧ ∃ s : Int, ∀ q, x q = cell Y j (q+s)

/-- Each ring of X holds a white cell, and all its predecessors are rings of Y. -/
private def Covered (Y X : Nat) : Prop := ∀ i, i < 156 → (∃ q, cell X i q = false) ∧
  ∀ x : Int → Bool, evol x 1 = cell X i → Behind Y i x

private theorem known_of_block {Y X i : Nat} (hi : i < 156) (hX : cell X i=evol (cell Y i) 1) {j : Int}
    {k : Nat} (b : Block (cell X i) j k) : (∃ q, cell X i q = false) ∧
    ∀ x : Int → Bool, evol x 1 = cell X i → Behind Y i x := by
  refine ⟨⟨_,b.1⟩,fun x hx => ?_⟩
  have := unique_of_block (hx.trans hX) (p:=192) (by decide) (by rw [hx]; exact cell_period _ _)
    (by rw [hx]; exact b)
  exact ⟨i,hi,rfl,0,fun q => by rw [this,Int.add_zero]⟩

private theorem known_of_pair {Y X i j p : Nat} (hi : i < 156) (hj : j < 156) (same : j/39=i/39)
    (hX : cell X i=evol (cell Y i) 1) (hX' : cell X j=evol (cell Y j) 1) (h : pair Y X i j p=true) :
    (∃ q, cell X i q = false) ∧ ∀ x : Int → Bool, evol x 1 = cell X i → Behind Y i x := by
  unfold pair at h
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
  have e := lane_same (Nat.eq_of_beq_eq_true h.1)
  have ne : cell (turn Y p) j ≠ cell Y i := fun c => by
    have := lane_differ c
    rw [this,Nat.beq_refl] at h
    exact absurd h.2.1 (by decide)
  have white := white_ring h.2.2
  refine ⟨white,fun x hx => ?_⟩
  have ih : evol (cell Y i) 1=evol x 1 := (hx.trans hX).symm
  have ij : evol (cell Y i) 1=evol (cell (turn Y p) j) 1 := by
    rw [←hX,←e]
    funext q
    rw [turn_cell _ hj,hX',show cell (turn Y p) j=fun q => cell Y j (q+(-(p:Int))) from
      funext fun q => by rw [turn_cell _ hj,Int.sub_eq_add_neg],translated,Int.sub_eq_add_neg]
  have cof : WhiteCofinal (evol (cell Y i) 1) := by
    obtain ⟨q,hq⟩ := white
    rw [hX] at hq
    exact frequent_of_period (p:=192) (by decide) (by rw [←hX]; exact cell_period _ _) hq
  rcases two_predecessors cof ih ij with a | a | a
  · exact ⟨i,hi,rfl,0,fun q => by rw [←a,Int.add_zero]⟩
  · exact absurd a.symm ne
  · exact ⟨j,hj,same,-(p:Int),fun q => by rw [a,turn_cell _ hj,Int.sub_eq_add_neg]⟩

private theorem slow_sound {Y X : Nat} (hX : ∀ i, i < 156 → cell X i=evol (cell Y i) 1)
    (h : slow Y X=true) :
    Covered Y X := by
  intro i hi
  unfold slow at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨b,hb,bit⟩ := some_bit (full_sound h hi)
    rw [field_bit _ _ (by omega)] at bit
    obtain ⟨n,block⟩ := ends_sound hi 11 _ ((cell_of_bit hb).trans bit)
    exact known_of_block hi (hX i hi) block
  have k := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  unfold known at k
  rw [Bool.or_eq_true,Bool.or_eq_true] at k
  rcases k with (k | k) | k
  · rw [Bool.not_eq_true'] at k
    obtain ⟨q,hq⟩ := lane_some k
    obtain ⟨n,block⟩ := ends_sound hi 11 q hq
    exact known_of_block hi (hX i hi) block
  · obtain ⟨j,hj,t⟩ := List.any_eq_true.mp k
    have hj := List.mem_range.mp hj
    have lt : 39*(i/39)+j < 156 := by omega
    exact known_of_pair hi lt (by omega) (hX i hi) (hX _ lt) t
  · obtain ⟨p,_,t⟩ := List.any_eq_true.mp k
    exact known_of_pair hi hi rfl (hX i hi) (hX i hi) t

/-! ## Tokens

A token marks where an interval of agreement ends in the east, modulo 192. One tick moves it to the next
isolated black cell, and the laps are counted above bit 192 of its lane. -/

private theorem and_two_pow (r k : Nat) : r &&& 2^k = (r.testBit k).toNat*2^k := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_and,Nat.testBit_two_pow]
  by_cases h : k=b
  · subst h
    cases c : r.testBit k <;> simp [Nat.testBit_two_pow_self]
  · cases c : r.testBit k <;> simp [h]

/-- One token word on one lane. The markers m lie in bits 1 to 188 and the tokens g below bit 189.
Every new token is a marker at least three cells east of an old token, once a carry out of bit 191
is counted as 192 cells. -/
private theorem lane_jump {m g : Nat} (hm : ∀ b, m.testBit b = true → 1 ≤ b ∧ b < 189)
    (hg : g < 2^189) :
    let n := (2^192-1) ^^^ m
    let w := (n+g*8) &&& 2^192
    (w = 0 ∨ w = 2^192) ∧ ((n+g*8) ||| (n+w>>>192)) &&& m < 2^189 ∧
    ∀ q, (((n+g*8) ||| (n+w>>>192)) &&& m).testBit q = true → m.testBit q = true ∧
      ∃ p, p < 189 ∧ g.testBit p = true ∧ p+3 ≤ q+192*(w/2^192) := by
  intro n w
  have wEq : w = ((n+g*8).testBit 192).toNat*2^192 := and_two_pow (n+g*8) 192
  have small : m < 2^189 := by
    apply Nat.lt_pow_two_of_testBit
    intro b hb
    cases c : m.testBit b
    · rfl
    · have := hm b c; omega
  have nlt : n < 2^192 := Nat.xor_lt_two_pow (by decide) (Nat.lt_trans small (by decide))
  refine ⟨?_,Nat.lt_of_le_of_lt Nat.and_le_right small,fun q hq => ?_⟩
  · rw [wEq]
    cases (n+g*8).testBit 192 <;> simp
  rw [Nat.testBit_and,Bool.and_eq_true] at hq
  obtain ⟨hq,mark⟩ := hq
  refine ⟨mark,?_⟩
  obtain ⟨q1,q2⟩ := hm q mark
  cases c : (n+g*8).testBit 192
  · rw [c] at wEq
    have w0 : w=0 := by rw [wEq]; decide
    have nq : n.testBit q=false := by
      change ((2^192-1) ^^^ m).testBit q=false
      rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,mark]
      simp [show q < 192 by omega]
    rw [w0,Nat.zero_shiftRight,Nat.add_zero,Nat.testBit_or,nq,Bool.or_false] at hq
    apply Classical.byContradiction
    intro no
    have clear : g*8 % 2^(q+1)=0 := by
      apply Nat.eq_of_testBit_eq
      intro b
      rw [Nat.testBit_mod_two_pow,Nat.zero_testBit,show g*8=g<<<3 from (Nat.shiftLeft_eq g 3).symm,
        Nat.testBit_shiftLeft]
      by_cases h1 : b < q+1
      · by_cases h2 : 3 ≤ b
        · cases d : g.testBit (b-3)
          · simp
          · exact absurd ⟨b-3,by omega,d,by omega⟩ no
        · simp [h2]
      · simp [h1]
    have same : (n+g*8) % 2^(q+1)=n % 2^(q+1) := by
      rw [Nat.add_mod,clear,Nat.add_zero,Nat.mod_mod]
    have := congrArg (fun v => v.testBit q) same
    simp only [Nat.testBit_mod_two_pow,hq,nq,Nat.lt_succ_self,decide_true,Bool.and_true,
      Bool.and_false] at this
    exact absurd this (by decide)
  · rw [c] at wEq
    have w1 : w/2^192=1 := by rw [wEq]; decide
    have ne : g % 2^189 ≠ 0 := by
      intro z
      rw [Nat.mod_eq_of_lt hg] at z
      rw [z,Nat.zero_mul,Nat.add_zero,Nat.testBit_lt_two_pow nlt] at c
      exact Bool.false_ne_true c
    obtain ⟨p,hp,bit⟩ := some_bit ne
    exact ⟨p,hp,bit,by rw [w1]; omega⟩

/-- Clearing the tokens leaves the count of laps. -/
private theorem drop_tokens (t : Nat) : t ^^^ (t &&& (2^192-1)) = 2^192*(t/2^192) := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.mul_comm,
    Nat.testBit_mul_two_pow,Nat.testBit_div_two_pow]
  by_cases h : b < 192
  · simp [h,show ¬192 ≤ b by omega]
  · simp [h,show 192 ≤ b by omega,show b-192+192=b by omega]

private theorem field_mul8 {A : Nat} (small : ∀ i, field A i < 2^189) (i : Nat) :
    field (Nat.mul A 8) i = field A i*8 := by
  have h2 (i : Nat) : field (Nat.add A A) i=field A i+field A i :=
    field_add (fun i => by have := small i; omega) i
  have h4 (i : Nat) : field (Nat.add (Nat.add A A) (Nat.add A A)) i=field A i*4 := by
    rw [field_add (fun i => by have := small i; rw [h2]; omega) i,h2]; omega
  have h8 := field_add (A:=Nat.add (Nat.add A A) (Nat.add A A)) (B:=Nat.add (Nat.add A A) (Nat.add A A))
    (fun i => by have := small i; rw [h4]; omega) i
  rw [h4,show Nat.add (Nat.add (Nat.add A A) (Nat.add A A)) (Nat.add (Nat.add A A) (Nat.add A A))=
    Nat.mul A 8 by simp only [Nat.add_eq,Nat.mul_eq]; omega] at h8
  rw [h8]; omega

/-- The carries of all lanes, moved down to bit 0. -/
private theorem field_carry (R i : Nat) :
    field (Nat.shiftRight (Nat.land R GUARD) 192) i = (field (Nat.land R GUARD) i)>>>192 := by
  have small : (field (Nat.land R GUARD) i)>>>192 < 2^212 :=
    Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (field_lt _ _)
  apply field_eq small
  intro b hb
  change ((R &&& GUARD)>>>192).testBit _=_
  rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  by_cases h : b < 20
  · rw [field_bit _ _ (show 192+b < 212 by omega),show 192+(212*i+b)=212*i+(192+b) by omega]
    rfl
  · rw [field_top _ _ (show 212 ≤ 192+b by omega),show 192+(212*i+b)=212*(i+1)+(b-20) by omega,
      Nat.testBit_and,(masks (i+1) (show b-20 < 212 by omega)).2.2.2.1]
    simp [show ¬b-20=192 by omega]

/-- Apply g after computing x; zero means failure. -/
private def force (x : Nat) (g : Nat → Nat) : Nat := Nat.rec 0 (fun n _ => g (Nat.succ n)) x

/-- The laps counted on lane i of a token word. -/
private def laps (T i : Nat) : Nat :=
  Nat.mod (Nat.shiftRight T (Nat.add (Nat.mul 212 i) 192)) (Nat.pow 2 20)
/-- The laps counted on all lanes together, at restarts. -/
private def base (T : Nat) : Nat := Nat.shiftRight T 33264
/-- The largest number of laps on one lane. -/
private def top (T : Nat) : Nat := Nat.rec 0 (fun i m => cond (Nat.ble m (laps T i)) (laps T i) m) 156

/-- Isolated black cells away from the ends of each ring. -/
private def marks (X : Nat) : Nat :=
  Nat.land (Nat.xor X (Nat.land X (Nat.lor (Nat.shiftLeft X 1) (Nat.shiftRight X 1)))) MARK

/-- Move every token to the first marker at least three cells east. -/
private def jump (T G M N R : Nat) : Nat :=
  Nat.add (Nat.add (Nat.xor T G) (Nat.land R GUARD))
    (Nat.land (Nat.lor R (Nat.add N (Nat.shiftRight (Nat.land R GUARD) 192))) M)

/-- One token at the start of every ring, with the laps so far and four more. -/
private def reset (T : Nat) : Nat :=
  Nat.add LOW (Nat.shiftLeft (Nat.add (Nat.add (base T) (top T)) 4) 33264)

/-- A place in the ring held by a token on lane i. -/
private def Tok (T i p : Nat) : Prop := p < 189 ∧ (field T i).testBit p = true
/-- The cells travelled by that token. -/
private def pot (T i p : Nat) : Nat := p+192*(field T i/2^192+base T)
/-- The tokens sit below bit 189, and at most d laps are counted. -/
private def Fine (T d : Nat) : Prop :=
  ∀ i, i < 156 → field T i % 2^192 < 2^189 ∧ field T i/2^192+base T ≤ d

private theorem marks_bit (X : Nat) {i b : Nat} (hb : b < 212) : (marks X).testBit (212*i+b)=true →
    i < 156 ∧ 1 ≤ b ∧ b < 189 ∧ X.testBit (212*i+b)=true ∧ X.testBit (212*i+(b-1))=false ∧
    X.testBit (212*i+(b+1))=false := by
  intro h
  change ((X ^^^ (X &&& (X<<<1 ||| X>>>1))) &&& MARK).testBit _=true at h
  rw [Nat.testBit_and,(masks i hb).2.2.2.2,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨h,hi,b1,b2⟩ := h
  rw [show 1+(212*i+b)=212*i+(b+1) by omega,show 212*i+b-1=212*i+(b-1) by omega,
    decide_eq_true (show 212*i+b ≥ 1 by omega),Bool.true_and] at h
  refine ⟨hi,b1,b2,?_⟩
  revert h
  cases X.testBit (212*i+b) <;> cases X.testBit (212*i+(b-1)) <;> cases X.testBit (212*i+(b+1)) <;> simp

private theorem zero_above {A B : Nat} (h : ∀ i, 156 ≤ i → field A i=field B i) :
    A>>>33072=B>>>33072 := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  obtain ⟨i,b,hb,e⟩ : ∃ i b, b < 212 ∧ 33072+n=212*i+b :=
    ⟨(33072+n)/212,(33072+n)%212,by omega,by omega⟩
  rw [e,←field_bit _ _ hb,←field_bit _ _ hb,h i (by omega)]

/-- The tokens after one tick are markers, each at least three cells beyond an old token. -/
private theorem jump_sound {T d X : Nat} (fine : Fine T d) (hd : d < 2^19) :
    let G := Nat.land T FULL
    let M := marks X
    let N := Nat.xor FULL M
    let T' := jump T G M N (Nat.add N (Nat.mul G 8))
    Fine T' (d+1) ∧ ∀ i, i < 156 → ∀ q, Tok T' i q → M.testBit (212*i+q)=true ∧
      ∃ p, Tok T i p ∧ pot T i p+3 ≤ pot T' i q := by
  intro G M N T'
  let R := Nat.add N (Nat.mul G 8)
  let W := Nat.land R GUARD
  let Z := Nat.add N (Nat.shiftRight W 192)
  have hG (i : Nat) : field G i=if i < 156 then field T i % 2^192 else 0 := by
    change field (Nat.land T FULL) i=_
    rw [field_land,field_full]
    by_cases h : i < 156
    · rw [ite_eq_left h,ite_eq_left h,trim]
    · rw [ite_eq_right h,ite_eq_right h,Nat.and_zero]
  have gs (i : Nat) : field G i < 2^189 := by
    rw [hG]
    split
    · exact (fine i ‹_›).1
    · decide
  have hm (i b : Nat) (h : (field M i).testBit b=true) : 1 ≤ b ∧ b < 189 := by
    by_cases hb : b < 212
    · rw [field_bit _ _ hb] at h
      have := marks_bit X hb h
      omega
    · rw [field_top _ _ (by omega)] at h
      exact absurd h (by decide)
  have mout (i : Nat) (hi : 156 ≤ i) : field M i=0 := by
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.zero_testBit]
    cases c : (field M i).testBit b
    · rfl
    · have b9 := (hm i b c).2
      rw [field_bit _ _ (by omega)] at c
      have := (marks_bit X (by omega) c).1
      omega
  have hN (i : Nat) : field N i=if i < 156 then (2^192-1) ^^^ field M i else 0 := by
    change field (Nat.xor FULL M) i=_
    rw [field_xor,field_full]
    by_cases h : i < 156
    · rw [ite_eq_left h,ite_eq_left h]
    · rw [ite_eq_right h,ite_eq_right h,mout i (by omega)]; decide
  have msmall (i : Nat) : field M i < 2^189 := by
    apply Nat.lt_pow_two_of_testBit
    intro b hb
    cases c : (field M i).testBit b
    · rfl
    · have := hm i b c; omega
  have ns (i : Nat) : field N i < 2^192 := by
    rw [hN]
    split
    · exact Nat.xor_lt_two_pow (by decide) (Nat.lt_trans (msmall i) (by decide))
    · decide
  have hR (i : Nat) : field R i=field N i+field G i*8 := by
    have h8 := field_mul8 gs
    change field (Nat.add N (Nat.mul G 8)) i=_
    rw [field_add (fun i => by have := ns i; have := gs i; rw [h8]; omega),h8]
  have hW (i : Nat) : field W i=field R i &&& (if i < 156 then 2^192 else 0) := by
    change field (Nat.land R GUARD) i=_
    rw [field_land,field_guard]
  have W01 (i : Nat) : field W i ≤ 2^192 := by
    rw [hW]
    exact Nat.le_trans Nat.and_le_right (by split <;> decide)
  have hC (i : Nat) : field (Nat.shiftRight W 192) i=field W i>>>192 := field_carry R i
  have c1 (i : Nat) : field W i>>>192 ≤ 1 := by
    rw [Nat.shiftRight_eq_div_pow]
    have := W01 i
    omega
  have hZ (i : Nat) : field Z i=field N i+field W i>>>192 := by
    change field (Nat.add N (Nat.shiftRight W 192)) i=_
    rw [field_add (fun i => by have := ns i; have := c1 i; rw [hC]; omega),hC]
  have hA (i : Nat) : field (Nat.xor T G) i=if i < 156 then 2^192*(field T i/2^192) else field T i := by
    rw [field_xor,hG]
    by_cases h : i < 156
    · rw [ite_eq_left h,ite_eq_left h,←trim,drop_tokens]
    · rw [ite_eq_right h,ite_eq_right h,Nat.xor_zero]
  have hJ (i : Nat) : field (Nat.land (Nat.lor R Z) M) i=(field R i ||| field Z i) &&& field M i := by
    rw [field_land,field_lor]
  have js (i : Nat) : field (Nat.land (Nat.lor R Z) M) i < 2^189 := by
    rw [hJ]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (msmall i)
  have out0 (i : Nat) (h : ¬i < 156) : field W i=0 ∧ field (Nat.land (Nat.lor R Z) M) i=0 := by
    refine ⟨by rw [hW,ite_eq_right h,Nat.and_zero],?_⟩
    rw [hJ,mout i (by omega),Nat.and_zero]
  have room (i : Nat) (h : i < 156) : field T i/2^192 < 2^19 := by
    have := (fine i h).2
    omega
  have sum1 (i : Nat) : field (Nat.xor T G) i+field W i < 2^212 := by
    by_cases h : i < 156
    · have := room i h
      have := W01 i
      rw [hA,ite_eq_left h]
      omega
    · rw [hA,ite_eq_right h,(out0 i h).1]
      exact field_lt _ _
  have hT (i : Nat) : field T' i=
      field (Nat.xor T G) i+field W i+field (Nat.land (Nat.lor R Z) M) i := by
    change field (Nat.add (Nat.add (Nat.xor T G) W) (Nat.land (Nat.lor R Z) M)) i=_
    rw [field_add (fun i => ?_),field_add sum1]
    rw [field_add sum1]
    by_cases h : i < 156
    · have := room i h
      have := W01 i
      have := js i
      rw [hA,ite_eq_left h]
      omega
    · rw [(out0 i h).2]
      exact sum1 i
  have hB : base T'=base T := by
    have := zero_above (A:=T') (B:=T) (fun i hi => by
      have o := out0 i (by omega)
      rw [hT,hA,ite_eq_right (show ¬i < 156 by omega),o.1,o.2]; rfl)
    change T'>>>(33072+192)=T>>>(33072+192)
    rw [Nat.shiftRight_add,Nat.shiftRight_add,this]
  have core (i : Nat) (h : i < 156) : ∃ w, w ≤ 1 ∧ field T' i/2^192=field T i/2^192+w ∧
      field T' i%2^192 < 2^189 ∧ ∀ q, q < 189 → (field T' i).testBit q=true →
      (field M i).testBit q=true ∧ ∃ p, p < 189 ∧ (field T i).testBit p=true ∧ p+3 ≤ q+192*w := by
    have key := lane_jump (hm i) (gs i)
    have nI : field N i=(2^192-1) ^^^ field M i := by rw [hN,ite_eq_left h]
    have wI : field W i=(((2^192-1) ^^^ field M i)+field G i*8) &&& 2^192 := by
      rw [hW,ite_eq_left h,hR,nI]
    have jI : field (Nat.land (Nat.lor R Z) M) i=((((2^192-1) ^^^ field M i)+field G i*8) |||
        (((2^192-1) ^^^ field M i)+(field W i)>>>192)) &&& field M i := by
      rw [hJ,hR,hZ,nI]
    simp only at key
    rw [←wI,←jI] at key
    obtain ⟨w01,_,sound⟩ := key
    have small := js i
    have e := hT i
    rw [hA,ite_eq_left h] at e
    generalize field (Nat.land (Nat.lor R Z) M) i=g' at sound small e
    have low : field T' i%2^192=g' := by rcases w01 with w | w <;> rw [e,w] <;> omega
    refine ⟨field W i/2^192,by have := W01 i; omega,?_,by rw [low]; exact small,fun q hq bit => ?_⟩
    · rcases w01 with w | w <;> rw [e,w] <;> omega
    have bit : g'.testBit q=true := by
      rw [←low,Nat.testBit_mod_two_pow,bit]
      simp [show q < 192 by omega]
    obtain ⟨mk,p,hp,pb,le⟩ := sound q bit
    refine ⟨mk,p,hp,?_,le⟩
    rw [hG,ite_eq_left h,Nat.testBit_mod_two_pow,Bool.and_eq_true] at pb
    exact pb.2
  refine ⟨fun i hi => ?_,fun i hi q tok => ?_⟩
  · obtain ⟨w,hw,e,low,_⟩ := core i hi
    have := (fine i hi).2
    exact ⟨low,by rw [e,hB]; omega⟩
  · obtain ⟨w,hw,e,_,sound⟩ := core i hi
    obtain ⟨mk,p,hp,pb,le⟩ := sound q tok.1 tok.2
    refine ⟨by rwa [field_bit _ _ (by have := tok.1; omega)] at mk,p,⟨hp,pb⟩,?_⟩
    unfold pot
    rw [e,hB]
    omega

/-! ## Packed ticks and Rule 30 -/

/-- An isolated black cell at c in the image fixes the predecessor up to c−2. -/
private theorem west_of_marker {x z : Int → Bool} {a e c : Int}
    (same : ∀ j, a ≤ j → j ≤ e → evol x 1 j = evol z 1 j) (lo : a ≤ c-1) (hi : c+1 ≤ e)
    (black : evol x 1 c = true) (west : evol x 1 (c-1) = false) (east : evol x 1 (c+1) = false) :
    ∀ j, a-1 ≤ j → j ≤ c-2 → x j = z j := by
  have pin (y : Int → Bool) (h1 : evol y 1 c = true) (h2 : evol y 1 (c-1) = false)
      (h3 : evol y 1 (c+1) = false) : y (c-2) = true := by
    have b : Block (evol y 1) (c+1) 0 := ⟨h3,fun n n1 n2 => by
      rw [show c+1-(n:Int)=c by omega]; exact h1,by
      rw [show c+1-((3*0+2:Nat):Int)=c-1 by omega]; exact h2⟩
    have := block_pins b
    rwa [show c+1-((3*0+2:Nat):Int)-1=c-2 by omega] at this
  have px := pin x black west east
  have pz := pin z ((same _ (by omega) (by omega)).symm.trans black)
    ((same _ (by omega) (by omega)).symm.trans west) ((same _ (by omega) (by omega)).symm.trans east)
  have down : ∀ n : Nat, a-1 ≤ c-2-n → x (c-2-n)=z (c-2-n) ∧
      (x (c-2-n) || x (c-2-n+1))=(z (c-2-n) || z (c-2-n+1)) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [show c-2-((0:Nat):Int)=c-2 by omega,px,pz]
      exact ⟨rfl,rfl⟩
    | succ n ih =>
      intro h
      obtain ⟨h1,h2⟩ := ih (by omega)
      have hx := leftward x (c-2-n)
      have hz := leftward z (c-2-n)
      rw [h2,same _ (by omega) (by omega),←hz] at hx
      rw [show c-2-((n+1:Nat):Int)=c-2-n-1 by omega,show c-2-(n:Int)-1+1=c-2-n by omega,hx,h1]
      exact ⟨rfl,rfl⟩
  intro j h1 h2
  have := (down (c-2-j).toNat (by omega)).1
  rwa [show c-2-((c-2-j).toNat:Int)=j by omega] at this

/-- The word of tokens above the rings. -/
private def word (S : Nat) : Nat := Nat.shiftRight S 33072
/-- Rings below, tokens above. -/
private def join (X T : Nat) : Nat := Nat.lor (Nat.land X FULL) (Nat.shiftLeft T 33072)

private theorem cell_join (X T : Nat) {i : Nat} (hi : i < 156) : cell (join X T) i=cell X i := by
  rw [←trim_cell X hi]
  funext j
  obtain ⟨b,hb,e,_⟩ := place j
  unfold join
  rw [cell_or]
  have : cell (Nat.shiftLeft T 33072) i j=false := by
    unfold cell
    rw [e]
    change (T<<<33072).testBit _=false
    rw [Nat.testBit_shiftLeft]
    simp [show ¬212*i+b ≥ 33072 by omega]
  rw [this,Bool.or_false]

private theorem word_join (X T : Nat) : word (join X T)=T := by
  apply Nat.eq_of_testBit_eq
  intro n
  change (((X &&& FULL) ||| T<<<33072)>>>33072).testBit n=_
  obtain ⟨i,b,hb,e⟩ : ∃ i b, b < 212 ∧ 33072+n=212*i+b :=
    ⟨(33072+n)/212,(33072+n)%212,by omega,by omega⟩
  rw [Nat.testBit_shiftRight,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft]
  have : FULL.testBit (33072+n)=false := by
    rw [e,(masks i hb).2.2.1]
    simp [show ¬i < 156 by omega]
  rw [this]
  simp

/-- After n ticks the rows of S' came from the rows of S. If x becomes, on [a, e], a row of S' that
ends just east of a token, then x was a row of S, in the same block of 39, on an interval reaching
n cells further west and ending just east of a token of S. The cells lost in the east are at most
the difference of the two potentials. -/
private def Link (S S' n : Nat) : Prop := ∀ (x : Int → Bool) (i q : Nat) (s a e u : Int), i < 156 →
  Tok (word S') i q → e+s-1=q+192*u → a+(pot (word S') i q:Nat)+768 ≤ e →
  (∀ j, a ≤ j → j ≤ e → evol x n j=cell S' i (j+s)) →
  ∃ (i' q' : Nat) (s' e' u' : Int), i' < 156 ∧ i'/39=i/39 ∧ Tok (word S) i' q' ∧ e'+s'-1=q'+192*u' ∧
    e' ≤ e ∧ e+(pot (word S) i' q':Nat) ≤ e'+(pot (word S') i q:Nat) ∧
    ∀ j, a-n ≤ j → j ≤ e' → x j=cell S i' (j+s')

private theorem Link.trans {A B C m n : Nat} (h : Link A B m) (g : Link B C n) : Link A C (n+m) := by
  intro x i q s a e u hi tok at_ wide agree
  obtain ⟨i1,q1,s1,e1,u1,hi1,b1,t1,at1,le1,pot1,agree1⟩ := g (evol x m) i q s a e u hi tok at_ wide
    (fun j h1 h2 => by
      rw [Rule30ZeroBoundaryBarriers.evol_restart x m n j,Nat.add_comm]; exact agree j h1 h2)
  obtain ⟨i2,q2,s2,e2,u2,hi2,b2,t2,at2,le2,pot2,agree2⟩ := h x i1 q1 s1 (a-n) e1 u1 hi1 t1 at1
    (by omega) agree1
  exact ⟨i2,q2,s2,e2,u2,hi2,b2.trans b1,t2,at2,by omega,by omega,fun j h1 h2 => agree2 j (by omega) h2⟩

private theorem Link.refl (S : Nat) : Link S S 0 := fun _ i q s _ e u hi tok at_ _ agree =>
  ⟨i,q,s,e,u,hi,rfl,tok,at_,Int.le_refl _,Int.le_refl _,fun j h1 h2 => agree j (by omega) h2⟩

/-- A tick in which every lane still has a marker beyond its token. -/
private theorem quick_link {S d : Nat} (fine : Fine (word S) d) (hd : d < 2^19) :
    let X := Nat.land (next S) FULL
    let G := Nat.land (word S) FULL
    let N := Nat.xor FULL (marks X)
    let S' := join (next S) (jump (word S) G (marks X) N (Nat.add N (Nat.mul G 8)))
    Fine (word S') (d+1) ∧ Link S S' 1 := by
  intro X G N S'
  obtain ⟨fine',sound⟩ := jump_sound (X:=X) fine hd
  refine ⟨by rw [word_join]; exact fine',?_⟩
  intro x i q s a e u hi tok at_ wide agree
  rw [word_join] at tok wide
  obtain ⟨mk,p,tp,le⟩ := sound i hi q tok
  obtain ⟨_,q1,q2,b0,bw,be⟩ := marks_bit X (by have := tok.1; omega) mk
  have read (c : Int) (r : Nat) (hr : r < 192) (h : c+s=r+192*u) :
      cell S' i (c+s)=X.testBit (212*i+r) := by
    rw [cell_join _ _ hi,←trim_cell _ hi]
    unfold cell
    rw [show ((c+s)%192).toNat=r by omega]
  have image (j : Int) : cell S' i (j+s)=evol (fun k => cell S i (k+s)) 1 j := by
    rw [translated,cell_join _ _ hi,next_cell _ hi]
  have west := west_of_marker (x:=x) (z:=fun k => cell S i (k+s)) (a:=a) (e:=e) (c:=e-1)
    (fun j h1 h2 => (agree j h1 h2).trans (image j)) (by omega) (by omega)
    ((agree _ (by omega) (by omega)).trans ((read _ q (by omega) (by omega)).trans b0))
    ((agree _ (by omega) (by omega)).trans ((read _ (q-1) (by omega) (by omega)).trans bw))
    ((agree _ (by omega) (by omega)).trans ((read _ (q+1) (by omega) (by omega)).trans be))
  have potp : pot (word S) i p=p+192*(field (word S) i/2^192+base (word S)) := rfl
  have potq : pot (word S') i q=q+192*(field (word S') i/2^192+base (word S')) := rfl
  have w' : word S'=jump (word S) G (marks X) N (Nat.add N (Nat.mul G 8)) := word_join _ _
  rw [←w'] at le wide
  refine ⟨i,p,s,e-((pot (word S') i q:Nat):Int)+(pot (word S) i p:Nat),
    u-((field (word S') i/2^192+base (word S'):Nat):Int)+(field (word S) i/2^192+base (word S):Nat),
    hi,rfl,tp,?_,by omega,by omega,fun j h1 h2 => west j (by omega) (by omega)⟩
  rw [potp,potq]
  omega

private theorem laps_eq (T i : Nat) : laps T i=field T i/2^192 := by
  change T>>>(212*i+192) % 2^20=(T>>>(212*i)) % 2^212/2^192
  rw [Nat.shiftRight_add,Nat.shiftRight_eq_div_pow _ 192,show 2^212=2^192*2^20 by decide,
    Nat.mod_mul_right_div_self]

private theorem top_spec (T : Nat) : (∀ i, i < 156 → laps T i ≤ top T) ∧
    ∀ b, (∀ i, i < 156 → laps T i ≤ b) → top T ≤ b := by
  have h : ∀ n, (∀ i, i < n → laps T i ≤
      (Nat.rec 0 (fun i m => cond (Nat.ble m (laps T i)) (laps T i) m) n : Nat)) ∧
      ∀ b, (∀ i, i < n → laps T i ≤ b) →
        (Nat.rec 0 (fun i m => cond (Nat.ble m (laps T i)) (laps T i) m) n : Nat) ≤ b := by
    intro n
    induction n with
    | zero => exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _),fun b _ => Nat.zero_le _⟩
    | succ n ih =>
      generalize e : (Nat.rec 0 (fun i m => cond (Nat.ble m (laps T i)) (laps T i) m) n : Nat)=t at ih
      change (∀ i, i < n+1 → laps T i ≤ cond (Nat.ble _ (laps T n)) (laps T n) _) ∧
        ∀ b, _ → cond (Nat.ble _ (laps T n)) (laps T n) _ ≤ b
      rw [e]
      obtain ⟨h1,h2⟩ := ih
      cases c : Nat.ble t (laps T n)
      · have : ¬t ≤ laps T n := fun le => by
          rw [Nat.ble_eq_true_of_le le] at c; exact absurd c (by decide)
        refine ⟨fun i hi => ?_,fun b hb => h2 b (fun i hi => hb i (by omega))⟩
        change laps T i ≤ t
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
        · exact h1 i lt
        · omega
      · have le := Nat.le_of_ble_eq_true c
        refine ⟨fun i hi => ?_,fun b hb => hb n (Nat.lt_succ_self n)⟩
        change laps T i ≤ laps T n
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
        · exact Nat.le_trans (h1 i lt) le
        · exact Nat.le_refl _
  exact h 156

private theorem shift_out (v : Nat) {n : Nat} (hn : 33072 ≤ n) : (LOW+v<<<n)>>>n=v := by
  have low : LOW < 2^n := by
    apply Nat.lt_pow_two_of_testBit
    intro k hk
    have e : k=212*(k/212)+k%212 := by omega
    rw [e,(masks (k/212) (by omega : k%212 < 212)).2.1]
    simp [show ¬k/212 < 156 by omega]
  rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt low,Nat.zero_add]

private theorem reset_fields (T : Nat) : base (reset T)=base T+top T+4 ∧
    ∀ i, i < 156 → field (reset T) i=1 := by
  refine ⟨?_,fun i hi => ?_⟩
  · exact shift_out _ (n:=33264) (by decide)
  · have f1 : field LOW i=1 := (field_rep (by decide) i).trans (ite_eq_left hi)
    have up (v k : Nat) (hk : k < 156) : field (Nat.shiftLeft v 33264) k=0 := by
      apply field_eq (by decide)
      intro b hb
      change (v<<<33264).testBit _=_
      rw [Nat.testBit_shiftLeft,Nat.zero_testBit]
      simp [show ¬212*k+b ≥ 33264 by omega]
    have e : reset T=Nat.add LOW (Nat.shiftLeft (Nat.add (Nat.add (base T) (top T)) 4) 33264) := rfl
    rw [e]
    rw [field_add (fun k => ?_),f1,up _ i hi]
    by_cases hk : k < 156
    · rw [up _ k hk]
      exact field_lt _ _
    · rw [show field LOW k=0 from (field_rep (by decide) k).trans (ite_eq_right hk),Nat.zero_add]
      exact field_lt _ _

/-- A tick in which some lane has no marker left. All predecessors are known, so any template
lifts at the cost of two periods, and the tokens restart. -/
private theorem slow_link {S d : Nat} (fine : Fine (word S) d)
    (alive : full (Nat.land (word S) FULL)=true)
    (cov : Covered S (Nat.land (next S) FULL)) :
    let S' := join (next S) (reset (word S))
    Fine (word S') (d+4) ∧ Link S S' 1 := by
  intro S'
  have w' : word S'=reset (word S) := word_join _ _
  obtain ⟨hb,hf⟩ := reset_fields (word S)
  obtain ⟨le,least⟩ := top_spec (word S)
  refine ⟨fun i hi => ?_,?_⟩
  · rw [w',hf i hi,hb]
    have t : top (word S) ≤ d-base (word S) := least _ (fun k hk => by
      have := (fine k hk).2
      rw [laps_eq]
      omega)
    have := (fine i hi).2
    exact ⟨by decide,by omega⟩
  intro x i q s a e u hi tok at_ wide agree
  have q0 : q=0 := by
    have := tok.2
    rw [w',hf i hi,show (1:Nat)=2^0 from rfl,Nat.testBit_two_pow] at this
    exact (of_decide_eq_true this).symm
  subst q0
  obtain ⟨⟨r,white⟩,behind⟩ := cov i hi
  have pot' : pot (word S') i 0=192*(base (word S)+top (word S)+4) := by
    unfold pot
    rw [w',hf i hi,hb]
    omega
  obtain ⟨z,_,zImage,same⟩ := Rule30VacuumGapAncestry.mixed_template_predecessor x
    (fun j => cell (Nat.land (next S) FULL) i (j+s)) (l:=a) (r:=e) (p:=192) (by decide) (by omega)
    (fun j => by
      change cell _ i (j+(192:Nat)+s)=_
      rw [show j+((192:Nat):Int)+s=j+s+(192:Nat) by omega]
      exact cell_period _ _ _) ⟨r-s,by
      change cell _ i (r-s+s)=false
      rw [Int.sub_add_cancel]; exact white⟩
    (fun j h1 h2 => by rw [agree j h1 h2,cell_join _ _ hi,←trim_cell _ hi])
  obtain ⟨k,hk,block,s1,ring⟩ := behind (fun q => z (q+(-s))) (by
    funext q
    rw [translated,zImage]
    change cell _ i (q+(-s)+s)=_
    rw [show q+(-s)+s=q by omega])
  obtain ⟨p,hp,bit⟩ := some_bit (full_sound alive hk)
  rw [field_land,field_full,ite_eq_left hk,trim,Nat.testBit_mod_two_pow,Bool.and_eq_true] at bit
  have p9 : p < 189 := by
    apply Classical.byContradiction
    intro big
    have small := (fine k hk).1
    have : (field (word S) k % 2^192).testBit p=true := by
      rw [Nat.testBit_mod_two_pow,bit.2]
      simp [hp]
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small
      (Nat.pow_le_pow_right (by decide) (by omega)))] at this
    exact Bool.false_ne_true this
  have lap := le k hk
  rw [laps_eq] at lap
  have potp : pot (word S) k p=p+192*(field (word S) k/2^192+base (word S)) := rfl
  refine ⟨k,p,s+s1,e-384-(e-384+(s+s1)-1-p)%192,(e-384+(s+s1)-1-p)/192,hk,block,⟨p9,bit.2⟩,
    by omega,by omega,by rw [pot',potp]; omega,fun j h1 h2 => ?_⟩
  rw [same j (by omega) (by omega)]
  have : z (j+s+(-s))=_ := ring (j+s)
  rw [show j+s+(-s)=j by omega] at this
  rw [this,Int.add_assoc]

/-! ## Many ticks -/

/-- One tick of rings and tokens. When a lane has no marker beyond its token, the slow test runs. -/
private def tokens (S X T G M N R : Nat) : Nat :=
  cond (Nat.beq (Nat.land (Nat.add N (Nat.shiftRight (Nat.land R GUARD) 192)) GUARD) 0)
    (Nat.lor X (Nat.shiftLeft (jump T G M N R) 33072))
    (cond (full G) (cond (slow S X) (Nat.lor X (Nat.shiftLeft (reset T) 33072)) 0) 0)
private def move (S X T G M N : Nat) : Nat := tokens S X T G M N (Nat.add N (Nat.mul G 8))
private def tick (S X T : Nat) : Nat := move S X T (Nat.land T FULL) (marks X) (Nat.xor FULL (marks X))
/-- One tick, or zero when a predecessor may be missing or a token is lost. -/
private def good (S : Nat) : Nat := force (Nat.land (next S) FULL) fun X => tick S X (word S)
/-- 2^k ticks. -/
private def run (k : Nat) : Nat → Nat := Nat.rec good (fun _ r S => force (r S) r) k

private theorem force_pos {x : Nat} {g : Nat → Nat} (h : force x g ≠ 0) : x ≠ 0 ∧ force x g=g x := by
  cases x with
  | zero => exact absurd rfl h
  | succ n => exact ⟨by omega,rfl⟩

private theorem Fine.mono {T d e : Nat} (h : Fine T d) (le : d ≤ e) : Fine T e := fun i hi =>
  ⟨(h i hi).1,Nat.le_trans (h i hi).2 le⟩

private theorem good_sound {S d : Nat} (fine : Fine (word S) d) (hd : d < 2^19) (h : good S ≠ 0) :
    Fine (word (good S)) (d+4) ∧ Link S (good S) 1 := by
  obtain ⟨_,e⟩ := force_pos h
  have e : good S=tick S (Nat.land (next S) FULL) (word S) := e
  rw [e] at h ⊢
  unfold tick move tokens at h ⊢
  cases c : Nat.beq (Nat.land (Nat.add (Nat.xor FULL (marks (Nat.land (next S) FULL)))
    (Nat.shiftRight (Nat.land (Nat.add (Nat.xor FULL (marks (Nat.land (next S) FULL)))
      (Nat.mul (Nat.land (word S) FULL) 8)) GUARD) 192)) GUARD) 0
  · rw [c] at h
    cases a : full (Nat.land (word S) FULL)
    · rw [a] at h; exact absurd rfl h
    cases b : slow S (Nat.land (next S) FULL)
    · rw [a,b] at h; exact absurd rfl h
    exact slow_link fine a (slow_sound (fun i hi => by rw [trim_cell _ hi,next_cell _ hi]) b)
  · have := quick_link fine hd
    exact ⟨this.1.mono (by omega),this.2⟩

private theorem run_sound : ∀ (k : Nat) {S d : Nat}, Fine (word S) d → d+4*2^k ≤ 2^19 → run k S ≠ 0 →
    Fine (word (run k S)) (d+4*2^k) ∧ Link S (run k S) (2^k) ∧
    ∀ n, n ≤ 2^k → ∃ U, Link U (run k S) n := by
  intro k
  induction k with
  | zero =>
    intro S d fine hd h
    obtain ⟨a,b⟩ := good_sound (S:=S) fine (by omega) h
    refine ⟨a,b,fun n hn => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · exact ⟨_,Link.refl _⟩
    · exact ⟨S,by rw [show n=1 by omega]; exact b⟩
  | succ k ih =>
    intro S d fine hd h
    obtain ⟨n1,e⟩ := force_pos (g:=run k) (x:=run k S) h
    have e : run (k+1) S=run k (run k S) := e
    rw [e] at h ⊢
    have p : 2^(k+1)=2^k+2^k := by rw [Nat.pow_succ]; omega
    rw [p] at hd ⊢
    obtain ⟨a,b,c⟩ := ih fine (by omega) n1
    obtain ⟨a',b',c'⟩ := ih a (by omega) h
    refine ⟨a'.mono (by omega),b.trans b',fun n hn => ?_⟩
    by_cases le : n ≤ 2^k
    · exact c' n le
    · obtain ⟨U,hU⟩ := c (n-2^k) (by omega)
      exact ⟨U,by have := hU.trans b'; rwa [show 2^k+(n-2^k)=n by omega] at this⟩

/-! ## The rows

The elaborator only supplies integers: the ancestors at depth 1,015,809, stepped forward in time and
recorded every 4,096 levels. The kernel checks all that the proof uses. -/

private meta def deepest : List Nat := [
    0x04e7d117a7ae3e69c0ca8ada04e7d117a7ae3e69c0ca8ada,
    0xf1115b6434ebd96181ff9c03f1115b6434ebd96181ff9c03,
    0xfd70fc5cd0751b170f7c8f6bfd70fc5cd0751b170f7c8f6b,
    0xfc0764bc7602504fbb12d197fc0764bc7602504fbb12d197,
    0x663ecd892f359ffcc6a58759378fa82cdf0ba5b48cad446e,
    0x2bcd8b6f2776d832384afe212bcd8b6f2776d832384afe21,
    0x2a7e746f417fdbd928b197652a7e746f417fdbd928b19765,
    0x9565aff84ca116ff6e12482d9565aff84ca116ff6e12482d,
    0x4ecd983ec106ff9630712afd4ecd983ec106ff9630712afd,
    0xa20cf6ba1eee122a19f5edbaa20cf6ba1eee122a19f5edba,
    0x1c8db93e84df4c1cbba786231c8db93e84df4c1cbba78623,
    0xee9b0e1bf74b8269ef92adcdee9b0e1bf74b8269ef92adcd,
    0xe4e960692d821d432ebbde9ce4e960692d821d432ebbde9c,
    0xec8f03fdcbf5948fb965fd4fec8f03fdcbf5948fb965fd4f,
    0x56e6abfb52e0ed1d592d04e456e6abfb52e0ed1d592d04e4,
    0xcea4480c21d7248cd4cd79eccea4480c21d7248cd4cd79ec,
    0x8b4c92db4ebb3269229f67828b4c92db4ebb3269229f6782,
    0xe564b110e720eefefc83f2b6e564b110e720eefefc83f2b6,
    0xa6aacbd7c0fb17941a0de917a6aacbd7c0fb17941a0de917,
    0x94b78af4bb282639928b845294b78af4bb282639928b8452,
    0xd052c6c3a2bff6dc592db19191ec42efba10843ea8870e1b,
    0x20851d9d1ef8ddf164b57f7e20851d9d1ef8ddf164b57f7e,
    0x608708a91842ecab17963fa9608708a91842ecab17963fa9,
    0x0c410fbdad25e2056f525b4c0c410fbdad25e2056f525b4c,
    0x376c85033f2fec2af1eb2e1e376c85033f2fec2af1eb2e1e,
    0x5f885f036fa3ebe4840116ba5f885f036fa3ebe4840116ba,
    0x37d2f77b8d89a396849265ed37d2f77b8d89a396849265ed,
    0x3efc5ff71aed77ac65da3bd33efc5ff71aed77ac65da3bd3,
    0xb7fd0481feacb11621ef6777b7fd0481feacb11621ef6777,
    0xe651ff1607b58409a907f529e651ff1607b58409a907f529,
    0x25f81c90c496b0a05a48ac5625f81c90c496b0a05a48ac56,
    0x7410088364ef434596522fb77410088364ef434596522fb7,
    0x084ee844fac8e5a9606c9154084ee844fac8e5a9606c9154,
    0x38998a7b330073db3326fc0038998a7b330073db3326fc00,
    0xd5d6642ec2539970d31a6655d5d6642ec2539970d31a6655,
    0x381163f96a450583d115769e381163f96a450583d115769e,
    0x8c2129f0184378af33391a108c2129f0184378af33391a10,
    0xeed52038e6fdf8981ece9de1eed52038e6fdf8981ece9de1,
    0x59a6d054bcb9189b39fab71059a6d054bcb9189b39fab710]

private meta def recorded : List Nat := Id.run do
  let low := (List.range 39).foldl (fun s i => s ||| 1 <<< (212*i)) 0
  let high := low*(2^192-2)
  let mut y := (deepest.zipIdx.map fun (r,i) => r <<< (212*i)).foldl (· ||| ·) 0
  let mut out := [y]
  for _ in [:248] do
    for _ in [:4096] do
      let l := ((y <<< 1) &&& high) ||| ((y >>> 191) &&& low)
      let r := ((y &&& high) >>> 1) ||| ((y &&& low) <<< 191)
      y := l ^^^ (y ||| r)
    out := y :: out
  return out

open Lean Elab Term in
/-- Entry t packs the ancestors at depth 1 + 4096t. -/
private noncomputable def rows : List Nat := by_elab
  return ← Meta.mkListLit (mkConst ``Nat) (recorded.map mkRawNatLit)

private noncomputable def row (t : Nat) : Nat := rows.getD t 0

/-- Four consecutive entries side by side. -/
private noncomputable def stack (t : Nat) : Nat :=
  Nat.lor (row t) (Nat.shiftLeft (Nat.lor (row (Nat.add t 1)) (Nat.shiftLeft
    (Nat.lor (row (Nat.add t 2)) (Nat.shiftLeft (row (Nat.add t 3)) 8268)) 8268)) 8268)

private def cut (n W b : Nat) : Nat := Nat.mod (Nat.shiftRight W (Nat.mul n b)) (Nat.pow 2 n)

/-- Entry b of a stack. -/
private def piece (W b : Nat) : Nat := cut 8268 W b

private theorem cut_bit (n W b : Nat) {r : Nat} (hr : r < n) :
    (cut n W b).testBit r=W.testBit (n*b+r) := by
  change (W>>>(n*b) % 2^n).testBit r=_
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp [hr]

private theorem pieces : ((List.range 246).all fun t => (List.range 4).all fun b =>
    Nat.beq (piece (stack t) b) (row (Nat.add t b))) = true := by decide +kernel

private theorem cell_stack {t b i : Nat} (ht : t < 246) (hb : b < 4) (hi : i < 39) :
    cell (stack t) (39*b+i)=cell (row (t+b)) i := by
  have e : piece (stack t) b=row (t+b) := Nat.eq_of_beq_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp pieces t (List.mem_range.mpr ht)) b
      (List.mem_range.mpr hb))
  funext j
  obtain ⟨r,hr,e',_⟩ := place j
  rw [←e]
  unfold cell
  rw [e',piece,cut_bit _ _ _ (show 212*i+r < 8268 by omega),
    show 8268*b+(212*i+r)=212*(39*b+i)+r by omega]

/-- Four stretches of 4,096 ticks at once, losing at most u laps of 192 cells each. -/
private noncomputable def check (g u : Nat) : Bool :=
  (fun S => Nat.beq (Nat.land S FULL) (stack (Nat.mul 4 g)) &&
    (full (word S) && Nat.ble (Nat.add (base (word S)) (top (word S))) u))
  (run 12 (join (stack (Nat.add (Nat.mul 4 g) 1)) LOW))

/-! ## The ancestors of a black slab -/

/-- A row that is black on [a, e] after h ticks is, on [a−h, e−C], a row of block b of W. -/
private def Carry (h W b C : Nat) : Prop := ∀ (x : Int → Bool) (a e : Int), a+C+768 ≤ e →
  Uniform (evol x h) a e true → ∃ i, i < 156 ∧ i/39=b ∧ ∃ s : Int, ∀ j, a-h ≤ j → j ≤ e-C →
    x j=cell W i (j+s)

private theorem Carry.link {S S' h n b C u : Nat} (L : Link S S' n)
    (alive : ∀ i, i < 156 → ∃ q, Tok (word S') i q ∧ pot (word S') i q ≤ 188+192*u)
    (H : Carry h S' b C) : Carry (h+n) S b (C+192*(u+2)) := by
  intro x a e wide black
  obtain ⟨i,hi,hb,s,agree⟩ := H (evol x n) a e (by omega) (fun j h1 h2 => by
    rw [Rule30ZeroBoundaryBarriers.evol_restart x n h j,Nat.add_comm]; exact black j h1 h2)
  obtain ⟨q,tok,le⟩ := alive i hi
  have q9 := tok.1
  obtain ⟨i',q',s',e',u',hi',hb',_,_,_,far,agree'⟩ := L x i q s (a-h) (e-C-(e-C+s-1-q)%192)
    ((e-C+s-1-q)/192) hi tok (by omega) (by omega) (fun j h1 h2 => agree j h1 (by omega))
  exact ⟨i',hi',hb'.trans hb,s',fun j h1 h2 => agree' j (by omega) (by omega)⟩

private theorem Carry.move {h W W' b b' C : Nat} (H : Carry h W b C)
    (same : ∀ i, i < 156 → i/39=b → ∃ i', i' < 156 ∧ i'/39=b' ∧ cell W i=cell W' i') :
    Carry h W' b' C := by
  intro x a e wide black
  obtain ⟨i,hi,hb,s,agree⟩ := H x a e wide black
  obtain ⟨i',hi',hb',e'⟩ := same i hi hb
  exact ⟨i',hi',hb',s,fun j h1 h2 => by rw [agree j h1 h2,e']⟩

/-- The ancestors are rows of entry t at depth 1 + 4096t, with loss C, and every depth above has a
loss that is linear in the depth. -/
private def Upto (t C : Nat) : Prop := Carry (1+4096*t) (row t) 0 C ∧
  ∀ h, 1 ≤ h → h ≤ 1+4096*t → ∃ W b c, Carry h W b c ∧ c ≤ 12*h+1342452

private theorem Upto.next {g u b C : Nat} (hg : g < 62) (hb : b < 4) (c : check g u=true)
    (fit : C+192*(u+2) ≤ 12*(1+4096*(4*g+b))+1342452) (H : Upto (4*g+b) C) :
    Upto (4*g+b+1) (C+192*(u+2)) := by
  unfold check at c
  generalize hS : join (stack (Nat.add (Nat.mul 4 g) 1)) LOW=S at c
  generalize hR : run 12 S=R at c
  simp only [Bool.and_eq_true] at c
  obtain ⟨c1,c2,c3⟩ := c
  have c1 := Nat.eq_of_beq_eq_true c1
  have c3 := Nat.le_of_ble_eq_true c3
  have wS : word S=LOW := by rw [←hS,word_join]
  have fine : Fine (word S) 0 := fun i hi => by
    rw [wS,show field LOW i=1 from (field_rep (by decide) i).trans (ite_eq_left hi)]
    exact ⟨by decide,by decide +kernel⟩
  have ne : run 12 S ≠ 0 := by
    rw [hR]
    intro z
    rw [z] at c2
    exact absurd c2 (by decide +kernel)
  obtain ⟨fine',link,mid⟩ := run_sound 12 fine (by decide) ne
  rw [hR] at fine' link mid
  have alive : ∀ i, i < 156 → ∃ q, Tok (word R) i q ∧ pot (word R) i q ≤ 188+192*u := by
    intro i hi
    have low := (fine' i hi).1
    obtain ⟨q,hq,bit⟩ := some_bit (n:=189) (v:=field (word R) i % 2^192) (by
      rw [Nat.mod_eq_of_lt low]; exact full_sound c2 hi)
    rw [Nat.testBit_mod_two_pow,Bool.and_eq_true] at bit
    refine ⟨q,⟨hq,bit.2⟩,?_⟩
    have := (top_spec (word R)).1 i hi
    rw [laps_eq] at this
    have c3 : base (word R)+top (word R) ≤ u := c3
    unfold pot
    omega
  have start : Carry (1+4096*(4*g+b)) R b C := H.1.move fun i _ hb0 => by
    refine ⟨39*b+i,by omega,by omega,?_⟩
    rw [←trim_cell R (by omega),c1]
    exact (cell_stack (t:=4*g) (by omega) hb (by omega)).symm
  have all (n : Nat) (hn : n ≤ 2^12) : ∃ U, Carry (1+4096*(4*g+b)+n) U b (C+192*(u+2)) := by
    obtain ⟨U,hU⟩ := mid n hn
    exact ⟨U,start.link hU alive⟩
  refine ⟨?_,fun h h1 h2 => ?_⟩
  · have := start.link link alive
    rw [show 1+4096*(4*g+b)+2^12=1+4096*(4*g+b+1) by omega] at this
    refine this.move fun i hi hbi => ⟨i-39*b,by omega,by omega,?_⟩
    rw [←hS,cell_join _ _ hi]
    have := cell_stack (t:=4*g+1) (b:=b) (i:=i-39*b) (by omega) hb (by omega)
    rw [show 39*b+(i-39*b)=i by omega,show 4*g+1+b=4*g+b+1 by omega] at this
    exact this
  · by_cases le : h ≤ 1+4096*(4*g+b)
    · exact H.2 h h1 le
    · obtain ⟨U,hU⟩ := all (h-(1+4096*(4*g+b))) (by omega)
      rw [show 1+4096*(4*g+b)+(h-(1+4096*(4*g+b)))=h by omega] at hU
      exact ⟨U,b,_,hU,by omega⟩

private theorem Upto.four {g u C C' : Nat} (H : Upto (4*g) C) (c : check g u=true)
    (fit : (Nat.blt g 62 && (Nat.beq C' (C+768*(u+2)) && (List.range 4).all fun b =>
      Nat.ble (C+192*(u+2)*(b+1)) (12*(1+4096*(4*g+b))+1342452)))=true) : Upto (4*(g+1)) C' := by
  simp only [Bool.and_eq_true] at fit
  obtain ⟨hg,e,fit⟩ := fit
  have hg : g < 62 := Nat.le_of_ble_eq_true hg
  have e := Nat.eq_of_beq_eq_true e
  have f (b : Nat) (hb : b < 4) : C+192*(u+2)*(b+1) ≤ 12*(1+4096*(4*g+b))+1342452 :=
    Nat.le_of_ble_eq_true (List.all_eq_true.mp fit b (List.mem_range.mpr hb))
  have one {b D : Nat} (hb : b < 4) (h : Upto (4*g+b) D)
      (le : D+192*(u+2) ≤ 12*(1+4096*(4*g+b))+1342452) := h.next hg hb c le
  clear fit c
  have f0 := f 0 (by decide)
  have f1 := f 1 (by decide)
  have f2 := f 2 (by decide)
  have f3 := f 3 (by decide)
  obtain ⟨v,hv⟩ : ∃ v, v=192*(u+2) := ⟨_,rfl⟩
  have hv' : 768*(u+2)=4*v := by omega
  rw [hv'] at e
  simp only [←hv] at f0 f1 f2 f3 one
  have sum : C'=C+v+v+v+v := by omega
  rw [sum,Nat.mul_succ]
  exact one (by decide) (one (by decide) (one (by decide) (one (b:=0) (by decide) H (by omega))
    (by omega)) (by omega)) (by omega)

private theorem first : Upto 0 0 := by
  have ring : ((List.range 192).all fun b => (row 0).testBit b == decide (b%3=2))=true := by
    decide +kernel
  have read (q : Int) : cell (row 0) 0 q=decide (q%3=2) := by
    have := List.all_eq_true.mp ring (q%192).toNat (List.mem_range.mpr (by omega))
    rw [beq_iff_eq] at this
    unfold cell
    rw [Nat.mul_zero,Nat.zero_add,this]
    exact decide_eq_decide.mpr (by omega)
  have H : Carry 1 (row 0) 0 0 := by
    intro x a e wide black
    have per := Rule30VacuumGapAncestry.black_predecessor_period_three x black
    have all : ∀ n : Nat, ∀ r : Int, 0 ≤ r → r < 3 → a-1+r+3*n ≤ e → x (a-1+r+3*n)=x (a-1+r) := by
      intro n
      induction n with
      | zero => intro r _ _ _; rw [show a-1+r+3*((0:Nat):Int)=a-1+r by omega]
      | succ n ih =>
        intro r r0 r3 le
        rw [←ih r r0 r3 (by omega)]
        have := per (a-1+r+3*n) (by omega) (by omega)
        rwa [show a-1+r+3*(n:Int)+((3:Nat):Int)=a-1+r+3*((n+1:Nat):Int) by omega] at this
    have go (s : Int) (h0 : x (a-1)=decide (s%3=2)) (h1 : x a=decide ((1+s)%3=2))
        (h2 : x (a+1)=decide ((2+s)%3=2)) : ∃ i, i < 156 ∧ i/39=0 ∧ ∃ s : Int, ∀ j, a-(1:Nat) ≤ j →
        j ≤ e-(0:Nat) → x j=cell (row 0) i (j+s) := by
      refine ⟨0,by decide,by decide,s-(a-1),fun j h1' h2' => ?_⟩
      have := all ((j-(a-1))/3).toNat ((j-(a-1))%3) (by omega) (by omega) (by omega)
      rw [show a-1+(j-(a-1))%3+3*(((j-(a-1))/3).toNat:Int)=j by omega] at this
      rw [this,read]
      rcases (by omega : (j-(a-1))%3=0 ∨ (j-(a-1))%3=1 ∨ (j-(a-1))%3=2) with c | c | c <;> rw [c]
      · rw [Int.add_zero,h0]; exact decide_eq_decide.mpr (by omega)
      · rw [show a-1+1=a by omega,h1]; exact decide_eq_decide.mpr (by omega)
      · rw [show a-1+2=a+1 by omega,h2]; exact decide_eq_decide.mpr (by omega)
    have e1 := leftward x a
    have e2 := leftward x (a+1)
    have p := per (a-1) (by omega) (by omega)
    rw [black a (by omega) (by omega)] at e1
    rw [black (a+1) (by omega) (by omega),show a+1-1=a by omega,
      show a+1+1=a-1+((3:Nat):Int) by omega,p] at e2
    cases b0 : x (a-1) <;> cases b1 : x a <;> cases b2 : x (a+1) <;> rw [b0,b1,b2] at e1 e2 <;>
      first
      | exact absurd e1 (by decide)
      | exact absurd e2 (by decide)
      | exact go 0 (by rw [b0]; decide) (by rw [b1]; decide) (by rw [b2]; decide)
      | exact go 1 (by rw [b0]; decide) (by rw [b1]; decide) (by rw [b2]; decide)
      | exact go 2 (by rw [b0]; decide) (by rw [b1]; decide) (by rw [b2]; decide)
  exact ⟨H,fun h h1 h2 => ⟨row 0,0,0,by rw [show h=1 by omega]; exact H,by omega⟩⟩

set_option Elab.async false

private theorem to1 : Upto 4 761088 := first.four (g:=0) (u:=989) (by decide +kernel) (by decide)
private theorem to2 : Upto 8 1515264 := to1.four (g:=1) (u:=980) (by decide +kernel) (by decide)
private theorem to3 : Upto 12 1790976 := to2.four (g:=2) (u:=357) (by decide +kernel) (by decide)
private theorem to4 : Upto 16 1986816 := to3.four (g:=3) (u:=253) (by decide +kernel) (by decide)
private theorem to5 : Upto 20 2187264 := to4.four (g:=4) (u:=259) (by decide +kernel) (by decide)
private theorem to6 : Upto 24 2382336 := to5.four (g:=5) (u:=252) (by decide +kernel) (by decide)
private theorem to7 : Upto 28 2595840 := to6.four (g:=6) (u:=276) (by decide +kernel) (by decide)
private theorem to8 : Upto 32 2794752 := to7.four (g:=7) (u:=257) (by decide +kernel) (by decide)
private theorem to9 : Upto 36 2990592 := to8.four (g:=8) (u:=253) (by decide +kernel) (by decide)
private theorem to10 : Upto 40 3192576 := to9.four (g:=9) (u:=261) (by decide +kernel) (by decide)
private theorem to11 : Upto 44 3396864 := to10.four (g:=10) (u:=264) (by decide +kernel) (by decide)
private theorem to12 : Upto 48 3602688 := to11.four (g:=11) (u:=266) (by decide +kernel) (by decide)
private theorem to13 : Upto 52 3813120 := to12.four (g:=12) (u:=272) (by decide +kernel) (by decide)
private theorem to14 : Upto 56 4004352 := to13.four (g:=13) (u:=247) (by decide +kernel) (by decide)
private theorem to15 : Upto 60 4204032 := to14.four (g:=14) (u:=258) (by decide +kernel) (by decide)
private theorem to16 : Upto 64 4396032 := to15.four (g:=15) (u:=248) (by decide +kernel) (by decide)
private theorem to17 : Upto 68 4593408 := to16.four (g:=16) (u:=255) (by decide +kernel) (by decide)
private theorem to18 : Upto 72 4795392 := to17.four (g:=17) (u:=261) (by decide +kernel) (by decide)
private theorem to19 : Upto 76 4986624 := to18.four (g:=18) (u:=247) (by decide +kernel) (by decide)
private theorem to20 : Upto 80 5180928 := to19.four (g:=19) (u:=251) (by decide +kernel) (by decide)
private theorem to21 : Upto 84 5380608 := to20.four (g:=20) (u:=258) (by decide +kernel) (by decide)
private theorem to22 : Upto 88 5584896 := to21.four (g:=21) (u:=264) (by decide +kernel) (by decide)
private theorem to23 : Upto 92 5776896 := to22.four (g:=22) (u:=248) (by decide +kernel) (by decide)
private theorem to24 : Upto 96 5984256 := to23.four (g:=23) (u:=268) (by decide +kernel) (by decide)
private theorem to25 : Upto 100 6180864 := to24.four (g:=24) (u:=254) (by decide +kernel) (by decide)
private theorem to26 : Upto 104 6375936 := to25.four (g:=25) (u:=252) (by decide +kernel) (by decide)
private theorem to27 : Upto 108 6576384 := to26.four (g:=26) (u:=259) (by decide +kernel) (by decide)
private theorem to28 : Upto 112 6769920 := to27.four (g:=27) (u:=250) (by decide +kernel) (by decide)
private theorem to29 : Upto 116 6960384 := to28.four (g:=28) (u:=246) (by decide +kernel) (by decide)
private theorem to30 : Upto 120 7161600 := to29.four (g:=29) (u:=260) (by decide +kernel) (by decide)
private theorem to31 : Upto 124 7359744 := to30.four (g:=30) (u:=256) (by decide +kernel) (by decide)
private theorem to32 : Upto 128 7559424 := to31.four (g:=31) (u:=258) (by decide +kernel) (by decide)
private theorem to33 : Upto 132 7753728 := to32.four (g:=32) (u:=251) (by decide +kernel) (by decide)
private theorem to34 : Upto 136 7952640 := to33.four (g:=33) (u:=257) (by decide +kernel) (by decide)
private theorem to35 : Upto 140 8145408 := to34.four (g:=34) (u:=249) (by decide +kernel) (by decide)
private theorem to36 : Upto 144 8342784 := to35.four (g:=35) (u:=255) (by decide +kernel) (by decide)
private theorem to37 : Upto 148 8543232 := to36.four (g:=36) (u:=259) (by decide +kernel) (by decide)
private theorem to38 : Upto 152 8738304 := to37.four (g:=37) (u:=252) (by decide +kernel) (by decide)
private theorem to39 : Upto 156 8935680 := to38.four (g:=38) (u:=255) (by decide +kernel) (by decide)
private theorem to40 : Upto 160 9133824 := to39.four (g:=39) (u:=256) (by decide +kernel) (by decide)
private theorem to41 : Upto 164 9333504 := to40.four (g:=40) (u:=258) (by decide +kernel) (by decide)
private theorem to42 : Upto 168 9535488 := to41.four (g:=41) (u:=261) (by decide +kernel) (by decide)
private theorem to43 : Upto 172 9726720 := to42.four (g:=42) (u:=247) (by decide +kernel) (by decide)
private theorem to44 : Upto 176 9919488 := to43.four (g:=43) (u:=249) (by decide +kernel) (by decide)
private theorem to45 : Upto 180 10109952 := to44.four (g:=44) (u:=246) (by decide +kernel) (by decide)
private theorem to46 : Upto 184 10310400 := to45.four (g:=45) (u:=259) (by decide +kernel) (by decide)
private theorem to47 : Upto 188 10510848 := to46.four (g:=46) (u:=259) (by decide +kernel) (by decide)
private theorem to48 : Upto 192 10702080 := to47.four (g:=47) (u:=247) (by decide +kernel) (by decide)
private theorem to49 : Upto 196 10905600 := to48.four (g:=48) (u:=263) (by decide +kernel) (by decide)
private theorem to50 : Upto 200 11111424 := to49.four (g:=49) (u:=266) (by decide +kernel) (by decide)
private theorem to51 : Upto 204 11316480 := to50.four (g:=50) (u:=265) (by decide +kernel) (by decide)
private theorem to52 : Upto 208 11512320 := to51.four (g:=51) (u:=253) (by decide +kernel) (by decide)
private theorem to53 : Upto 212 11712000 := to52.four (g:=52) (u:=258) (by decide +kernel) (by decide)
private theorem to54 : Upto 216 11910144 := to53.four (g:=53) (u:=256) (by decide +kernel) (by decide)
private theorem to55 : Upto 220 12099840 := to54.four (g:=54) (u:=245) (by decide +kernel) (by decide)
private theorem to56 : Upto 224 12297216 := to55.four (g:=55) (u:=255) (by decide +kernel) (by decide)
private theorem to57 : Upto 228 12492288 := to56.four (g:=56) (u:=252) (by decide +kernel) (by decide)
private theorem to58 : Upto 232 12683520 := to57.four (g:=57) (u:=247) (by decide +kernel) (by decide)
private theorem to59 : Upto 236 12878592 := to58.four (g:=58) (u:=252) (by decide +kernel) (by decide)
private theorem to60 : Upto 240 13073664 := to59.four (g:=59) (u:=252) (by decide +kernel) (by decide)
private theorem to61 : Upto 244 13264896 := to60.four (g:=60) (u:=247) (by decide +kernel) (by decide)
private theorem to62 : Upto 248 13473792 := to61.four (g:=61) (u:=270) (by decide +kernel) (by decide)

/-- Which rows can come before a wide black interval? If a row is black on [l, r] after h ticks,
1 ≤ h ≤ 1,015,809, then it repeats every 192 cells on [l−h, r−12h−1343220]. -/
theorem black_slab_period {x : Int → Bool} {h : Nat} {l r : Int} (h1 : 1 ≤ h) (h2 : h ≤ 1015809)
    (wide : l+(12*h+1343220:Nat) ≤ r) (black : Uniform (evol x h) l r true) :
    PeriodOn x (l-h) (r-(12*h+1343220:Nat)) 192 := by
  obtain ⟨W,b,c,carry,hc⟩ := to62.2 h h1 h2
  obtain ⟨i,_,_,s,agree⟩ := carry x l r (by omega) black
  intro j lo hi
  rw [agree _ (by omega) (by omega),agree _ (by omega) (by omega),
    show j+((192:Nat):Int)+s=j+s+(192:Nat) by omega]
  exact cell_period _ _ _

/-- Every row that is all black after h ticks, 1 ≤ h ≤ 1,015,809, repeats every 192 cells. -/
theorem black_ancestor_period {z : Int → Bool} {h : Nat} (h1 : 1 ≤ h) (h2 : h ≤ 1015809)
    (black : evol z h=(fun _ => true)) : Period z 192 := fun j =>
  black_slab_period (l:=j) (r:=j+(12*h+1343220:Nat)+192) h1 h2 (by omega)
    (fun q _ _ => congrFun black q) j (by omega) (by omega)

/-! ## White runs -/

/-- White runs in every column of every configuration with a leftmost black cell. The column is at
distance m from the left edge when the run starts, at age a. -/
theorem white_every_column {x : Int → Bool} {lo i : Int} (edge : HasLeftEdge x lo) {a m L H : Nat}
    (h1 : 96 ≤ H) (h2 : H ≤ 1015809) (whereAt : (m:Int)=a+i-lo) (age : 2*H+1 ≤ a)
    (wide : 15*H+1343223 ≤ m) (run : ∀ t, t < L → evol x (a+t) i=false) : 5*L+4*H ≤ 5*m+400 :=
  white_run_of_slab_period edge (p:=192) (C:=12*H+1343220) (by decide) (by omega)
    (fun _ _ _ wide black => black_slab_period (by omega) h2 wide black) whereAt age (by omega) run

/-- White runs at the centre of the single seed. -/
theorem white_seed {a L H : Nat} (h1 : 96 ≤ H) (h2 : H ≤ 1015809) (age : 15*H+1343223 ≤ a)
    (run : ∀ i, i < L → Rule30Prize.center (a+i)=false) : 5*L+4*H ≤ 5*a+400 :=
  white_every_column (x:=Rule30Realization.seed) (lo:=0) (i:=0) (a:=a) (m:=a)
    (Rule30TraceEdge.hasLeftEdge_evol_seed 0) h1 h2 (by omega) (by omega) age (fun t ht =>
      (Rule30Realization.evol_seed (a+t) 0).trans (run t ht))

/-- A white run that starts at age a ≥ 16,580,358 at the centre ends at least 812,568 ticks before
age 2a. -/
theorem white_seed_far {a L : Nat} (age : 16580358 ≤ a)
    (run : ∀ i, i < L → Rule30Prize.center (a+i)=false) : L+812568 ≤ a := by
  have := white_seed (H:=1015809) (by decide) (Nat.le_refl _) (by omega) run
  omega

end Ruliology.CellularAutomata.Rule30BlackAncestorCensus
