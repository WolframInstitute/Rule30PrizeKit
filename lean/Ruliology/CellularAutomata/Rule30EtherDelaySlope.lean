module

public import Ruliology.CellularAutomata.Rule30EtherWalkEquivalence
public import Ruliology.CellularAutomata.Rule30Certificates.EtherDelaySlope

/-!
# Brick-padded cone envelopes, cyclic `24`-step retained-wake invariant, and `24 * k + 35` gate delay

Introduces `k`-brick padded window envelopes `pad k (clock s) w` (`pad_step`, `verify_sound`) and
certifies a `6,532`-node packed `112`-bit cyclic `24`-step retained-wake cone invariant
(`Rule30Certificates.EtherDelaySlope`, `retained`) proving that every right half `R` matching
`20 + 7 * k` cells of `etherRow 3 0` at tick `1` satisfies `u R i = decide (i % 2 = 1)` for all
`i < 24 * k + 35` (`ether_delay_24`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EtherDelaySlope

open Rule30Ether Rule30EtherLockTower Rule30SidewaysLocks Rule30PureEtherEscape
open Rule30StripCertificates Rule30PeriodTwoSideways Rule30PeriodTwoCoupled
open Rule30EtherWalkEquivalence
open Rule30EtherDelaySlope.Data (blocks)

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

/-- A window width paired with a list of bit-packed row codes of that width. -/
abbrev Page := Nat × List Nat
/-- Decodes all packed row codes of a `Page` into Boolean lists of width `p.1`. -/
def rows (p : Page) := p.2.map (decodeW p.1)

/-- Prepends `k` seven-cell pure-ether bricks at phase `f` to a row window `w`. -/
def pad : Nat → Nat → List Bool → List Bool
  | 0, _, w => w
  | k+1, f, w => brick f ++ pad k f w

private theorem pad_more (k f : Nat) (w : List Bool) :
    pad k f (brick f ++ w) = pad (k+1) f w := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pad,ih]; rfl

private theorem pad_frame (k f : Nat) (w : List Bool) :
    pad k f (frame 0 f w) = frame k f w := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pad,ih]; rfl

theorem pad_step (k t : Nat) (w : List Bool) (x y : Bool)
    (ok : 0 < k → w = frame 0 (clock t) (w.drop 6)) :
    dstep (pad k (clock t) w) x y = pad k (clock (t+1)) (dstep w x y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := ok (by omega)
    have a (j : Nat) : pad j (clock t) w = frame j (clock t) (w.drop 6) :=
      (congrArg (pad j (clock t)) h).trans (pad_frame _ _ _)
    have hf : clock t=0 ∨ clock t=2 := by unfold clock; omega
    have time : clock (t+1)=(clock t+2)%4 := by unfold clock; omega
    rw [a,next_brick k _ hf,← a,ih (fun _ => h),pad,time]

private theorem pad_take (k f n : Nat) (w : List Bool) :
    (pad k f w).take (7*k+n) = pad k f (w.take n) := by
  induction k with
  | zero => simp [pad]
  | succ k ih =>
    rw [pad,pad,show 7*(k+1)+n=(brick f).length+(7*k+n) by
      have l : (brick f).length = 7 := length_seg _ _
      omega,List.take_append,List.take_of_length_le (by omega : (brick f).length ≤ (brick f).length+(7*k+n)),Nat.add_sub_cancel_left,ih]

/-- At white sample `s` (tick `2 * s + 1`), `R`'s window of width `7 * k + p.1` equals `k` ether bricks before some row of `p`. -/
def At (R : Nat → Bool) (s k : Nat) (p : Page) :=
  ∃ w ∈ rows p, winW (7*k+p.1) R (2*s+1) = pad k (clock s) w

private def col (b : Bool) (a j : Nat) :=
  if j=0 then b else a.testBit (j-1)

private theorem decode_tick (b : Bool) (a n : Nat) :
    lin3 (b :: decodeW (n+1) a) = decodeW n (Rule30DrivenPrefix.step b a) := by
  have e : b :: decodeW (n+1) a = seg (col b a) (n+2) := by
    rw [seg]
    simp [col,decodeW]
  rw [e,lin3_seg]
  apply Rule30Ether.seg_congr
  intro i _
  rw [Rule30DrivenPrefix.step_bit]
  simp [col]

/-- Appends Boolean `x` at bit position `w` above the low `w` bits of `a`. -/
def insertBit (a w : Nat) (x : Bool) := (a % 2^w) ||| (x.toNat <<< w)

private theorem append_bit (a w : Nat) (x : Bool) :
    decodeW (w+1) (insertBit a w x) = decodeW w a ++ [x] := by
  unfold decodeW
  rw [seg_succ]
  congr 1
  · apply Rule30Ether.seg_congr
    intro i hi
    simp [insertBit,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,hi,
      show ¬ w ≤ i by omega]
  · simp [insertBit,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow]
    cases x <;> decide

/-- Packed `n`-bit prefix after one double step from `decodeW w a` with eastern bits `x, y`. -/
def target (w n a : Nat) (x y : Bool) :=
  Rule30DrivenPrefix.double (insertBit (insertBit a w x) (w+1) y) % 2^n

private theorem packed_target (w n a : Nat) (x y : Bool) (le : n ≤ w) :
    (dstep (decodeW w a) x y).take n = decodeW n (target w n a x y) := by
  have e : decodeW w a ++ [x,y] = decodeW (w+2) (insertBit (insertBit a w x) (w+1) y) := by
    rw [append_bit,append_bit,List.append_assoc]; rfl
  rw [dstep,e,decode_tick,decode_tick]
  unfold decodeW
  rw [Rule30SidewaysLocks.seg_take _ _ _ le]
  apply Rule30Ether.seg_congr
  intro i hi
  simp [target,Rule30DrivenPrefix.double,Nat.testBit_mod_two_pow,hi]

/-- Checks that `p` has positive width, alternating gate head at step `t`, and six-cell ether prefix when `g = true`. -/
def stage (g : Bool) (t : Nat) (p : Page) :=
  decide (0 < p.1) && (rows p).all fun w =>
    (w.headD false == decide (t%2=1)) &&
      (!g || w == frame 0 (clock t) (w.drop 6))

/-- Checks that `q.1 ≤ p.1` and every packed row of `p` maps into `q` under all four eastern bit pairs. -/
def trans (p q : Page) :=
  decide (q.1 ≤ p.1) && p.2.all fun a =>
    [false,true].all fun x => [false,true].all fun y =>
      q.2.contains (target p.1 q.1 a x y)

/-- Checks that every row along a list of `Page` envelopes has the alternating gate bit, preserves the six-cell ether frame when `g = true`, and closes under all four eastern bit pairs. -/
def verify (g : Bool) (t : Nat) (p : Page) : List Page → Bool
  | [] => stage g t p
  | q::qs => stage g t p && trans p q && verify g (t+1) q qs

/-- Final `Page` reached at the end of a `Page` trace starting from `p`. -/
def last (p : Page) : List Page → Page
  | [] => p
  | q::qs => last q qs

private theorem verify_sound_nil {R s k g t p}
    (good : stage g t p = true) (start : At R s k p)
    (ph : s%2=t%2) : u R s = decide (s%2=1) := by
  obtain ⟨w,hw,e⟩ := start
  obtain ⟨len,tests⟩ := Bool.and_eq_true_iff.mp (show stage g t p = true from good)
  have head := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp tests w hw)).1
  have size := of_decide_eq_true len
  obtain ⟨n,hn⟩ : ∃ n, 7*k+p.1=n+1 := ⟨7*k+p.1-1,by omega⟩
  rw [show u R s = (winW (7*k+p.1) R (2*s+1)).headD false by
    rw [hn,winW_head]; rfl,e,ph]
  cases k with
  | zero => exact head
  | succ k =>
    by_cases h : s%2=1
    · rw [← ph,decide_eq_true h,pad,clock,h]; rfl
    · rw [← ph,decide_eq_false h,pad,clock,show s%2=0 by omega]; rfl

theorem verify_sound {R s k g t p} (qs : List Page)
    (good : verify g t p qs = true) (start : At R s k p)
    (ph : s%2=t%2) (guard : 0 < k → g=true) :
    (∀ i, i ≤ qs.length → u R (s+i) = decide ((s+i)%2=1)) ∧
      At R (s+qs.length) k (last p qs) := by
  induction qs generalizing s t p with
  | nil =>
    refine ⟨?_,start⟩
    intro i hi
    have : i=0 := by simpa using hi
    subst i
    exact verify_sound_nil good start ph
  | cons q qs ih =>
    rw [verify,Bool.and_eq_true_iff,Bool.and_eq_true_iff] at good
    obtain ⟨⟨a,b⟩,rest⟩ := good
    have initial := verify_sound_nil a start ph
    obtain ⟨w,hw,e⟩ := start
    have shape : 0 < k → w = frame 0 (clock s) (w.drop 6) := by
      intro hk
      have h := (Bool.and_eq_true_iff.mp
        (List.all_eq_true.mp (Bool.and_eq_true_iff.mp a).2 w hw)).2
      simpa [guard hk,clock,ph] using h
    obtain ⟨len,edges⟩ := Bool.and_eq_true_iff.mp b
    have le := of_decide_eq_true len
    have nxt : At R (s+1) k q := by
      let x := drv altCol R (2*s+1) (7*k+p.1+1)
      let y := drv altCol R (2*s+1) (7*k+p.1+2)
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hw
      have ex := List.all_eq_true.mp (List.all_eq_true.mp
        (List.all_eq_true.mp edges c hc) x (by cases x <;> simp)) y (by cases y <;> simp)
      refine ⟨_,List.mem_map.mpr ⟨_,List.contains_iff_mem.mp ex,rfl⟩,?_⟩
      rw [show 2*(s+1)+1=2*s+1+2 by omega,← take_window (7*k+p.1) _ _ _ (by omega),
        winW_dstep _ _ _ (by omega),e,pad_step k s _ _ _ shape,pad_take,packed_target _ _ _ _ _ le]
    obtain ⟨safe,fin⟩ := ih rest nxt (by omega)
    rw [List.length_cons,show s+(qs.length+1)=s+1+qs.length by omega]
    refine ⟨?_,fin⟩
    intro i hi
    cases i with
    | zero => exact initial
    | succ i =>
      rw [show s+(i+1)=s+1+i by omega]
      exact safe i (by omega)

/-- Unpacks the `112`-bit certificate record of node `i` from `Rule30Certificates.EtherDelaySlope`. -/
noncomputable def node (i : Nat) := (blocks (i / 128) >>> (112 * (i%128))) % 2^112
/-- Retained suffix window width (`6` bits at offset `42`) of a packed certificate node. -/
def widthOf (a : Nat) := (a >>> 42) % 64
/-- Cycle step index `0 .. 23` (`5` bits at offset `48`) of a packed certificate node. -/
def phaseOf (a : Nat) := (a >>> 48) % 32
/-- Packed Boolean suffix window (`42` low bits) of a packed certificate node. -/
def code (a : Nat) := a % 2^42
/-- Successor node index (`13` bits) of a packed certificate node under eastern input bits `(x, y)`. -/
def next (a : Nat) (x y : Bool) :=
  (a >>> (53+13*(x.toNat+2*y.toNat))) % 8192

private noncomputable def lookup (i : Nat) : Nat := Nat.rec (node 0) (fun j _ => node (j+1)) i

private theorem lookup_eq (i : Nat) : lookup i = node i := by
  cases i <;> rfl

private noncomputable def link (a : Nat) (x y : Bool) :=
  let j := next a x y
  let b := lookup j
  let t := phaseOf a
  let w := widthOf a
  let s := widthOf b
  let z := code b
  decide (j < 6532) && (phaseOf b == (t+1)%24) &&
    (if t=23 then
      decide (13 ≤ s ∧ s ≤ w+7) && (z%128 == 32) &&
        ((z >>> 7)%64 == 32 || (z >>> 7)%64 == 48) &&
        (target w (s-7) (code a) x y == z >>> 7)
     else decide (s ≤ w) && (target w s (code a) x y == z))

private noncomputable def valid (i : Nat) :=
  let a := node i
  decide (phaseOf a < 24 ∧ 6 ≤ widthOf a) &&
    (code a % 64 == if phaseOf a % 2 = 0 then 32 else 25) &&
    link a false false && link a true false && link a false true && link a true true

private theorem pages : allBelow (fun b => allBelow
    (fun r => let i := 128*b+r; !decide (i<6532) || valid i) 128) 52 = true := by
  decide +kernel

private theorem valid_at {i : Nat} (hi : i < 6532) : valid i = true := by
  have e := allBelow_spec (allBelow_spec pages (i/128) (by omega)) (i%128) (by omega)
  simpa only [Nat.div_add_mod,decide_eq_true hi,Bool.not_true,Bool.false_or] using e

/-- At white sample `s`, `R`'s window of width `7 * k + w` equals `k` pure-ether bricks followed by `decodeW w a`. -/
def Holds (R : Nat → Bool) (s k w a : Nat) :=
  winW (7*k+w) R (2*s+1) = pad k (clock s) (decodeW w a)

private theorem decode_take (a w d : Nat) (le : d ≤ w) :
    (decodeW w a).take d = decodeW d (a%2^d) := by
  unfold decodeW
  rw [Rule30SidewaysLocks.seg_take _ _ _ le]
  apply Rule30Ether.seg_congr
  intro i hi
  simp [Nat.testBit_mod_two_pow,hi]

private theorem guard {R s k w a} (h : Holds R s k w a) (le : 6 ≤ w)
    (first : a%64 = if s%2 = 0 then 32 else 25) :
    u R s = decide (s%2=1) ∧
    decodeW w a = frame 0 (clock s) ((decodeW w a).drop 6) := by
  have pre : (decodeW w a).take 6 = etherRow 3 (clock s) 6 := by
    rw [decode_take _ _ _ le]
    change decodeW 6 (a%64) = _
    rw [first,clock]
    rcases (show s%2=0 ∨ s%2=1 by omega) with g|g <;> rw [g] <;> decide
  have shape : decodeW w a = frame 0 (clock s) ((decodeW w a).drop 6) := by
    rw [frame,← pre,List.take_append_drop]
  refine ⟨?_,shape⟩
  have e : u R s = (winW (7*k+w) R (2*s+1)).headD false := by
    rw [show 7*k+w = (7*k+w-1)+1 by omega,winW_head]
    rfl
  rw [e,h,shape,pad_frame]
  rcases (show s%2=0 ∨ s%2=1 by omega) with g|g <;>
    rw [clock,g] <;> cases k <;> rfl

private theorem move {R s k w a} (h : Holds R s k w a)
    (shape : decodeW w a = frame 0 (clock s) ((decodeW w a).drop 6))
    (v : Nat) (le : v ≤ w) :
    Holds R (s+1) k v (target w v a (drv altCol R (2*s+1) (7*k+w+1))
      (drv altCol R (2*s+1) (7*k+w+2))) := by
  rw [Holds,show 2*(s+1)+1 = 2*s+1+2 by omega,
    ← take_window (7*k+w) _ _ _ (by omega),winW_dstep _ _ _ (by omega),
    h,pad_step k s _ _ _ (fun _ => shape),pad_take,packed_target _ _ _ _ _ le]

private theorem promote {R s k w a} (ph : s%2=0) (le : 7 ≤ w) (br : a%128=32)
    (h : Holds R s (k+1) (w-7) (a >>> 7)) : Holds R s k w a := by
  have pre : decodeW 7 a = brick 0 := by
    have p := decode_take a 7 7 (by omega)
    have l : (decodeW 7 a).length = 7 := length_seg _ _
    rw [List.take_of_length_le (by omega : (decodeW 7 a).length ≤ 7)] at p
    change decodeW 7 a = decodeW 7 (a%128) at p
    rw [p,br]
    decide
  have form : decodeW w a = brick 0 ++ decodeW (w-7) (a >>> 7) := by
    rw [← pre]
    unfold decodeW
    conv => lhs; rw [show w=7+(w-7) by omega,seg_join]
    simp only [Nat.testBit_shiftRight]
  unfold Holds at *
  rw [show 7*k+w=7*(k+1)+(w-7) by omega,h,form,show clock s=0 by simp [clock,ph],pad_more]

private theorem last_three {R s w a} (ph : s%2=0) (le : 6 ≤ w) (mask : a%64=32 ∨ a%64=48)
    (h : Holds R s 0 w a) :
    ∀ i, i < 3 → u R (s+i) = decide ((s+i)%2=1) := by
  let p : Page := (6,[32,48])
  let qs : List Page := [(6,[25,45,13]),(6,[32,48,20,52,60])]
  have ok : verify false 0 p qs = true := by decide +kernel
  have start : At R s 0 p := by
    refine ⟨decodeW 6 (a%64),?_,?_⟩
    · rcases mask with e|e <;> rw [e] <;> decide
    · change winW 6 R (2*s+1) = decodeW 6 (a%64)
      change winW (7*0+w) R _ = _ at h
      rw [← take_window (7*0+w) _ _ _ (by omega),h,pad,decode_take a w 6 le]
  intro i hi
  exact (verify_sound qs ok start ph (by omega)).1 i (show i ≤ 2 by omega)

theorem retained (R : Nat → Bool) (d : Nat) :
    ∀ s k i, i < 6532 → phaseOf (node i)%2 = s%2 →
      Holds R s k (widthOf (node i)) (code (node i)) →
      d + phaseOf (node i) < 24*k+27 →
      u R (s+d) = decide ((s+d)%2=1) := by
  induction d with
  | zero =>
    intro s k i hi ph h _
    have v := valid_at hi
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,ph] at v
    exact (guard h v.1.1.1.1.1.2 v.1.1.1.1.2).1
  | succ d ih =>
    intro s k i hi ph h bound
    let a := node i
    have v := valid_at hi
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at v
    obtain ⟨⟨⟨⟨⟨⟨small,le⟩,lo⟩,l0⟩,l1⟩,l2⟩,l3⟩ := v
    rw [ph] at lo
    have shape := (guard h le lo).2
    let x := drv altCol R (2*s+1) (7*k+widthOf a+1)
    let y := drv altCol R (2*s+1) (7*k+widthOf a+2)
    have edge : link a x y = true := by
      cases x <;> cases y <;> assumption
    let j := next a x y
    let b := node j
    simp only [link,lookup_eq,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at edge
    obtain ⟨⟨hj,time⟩,step⟩ := edge
    change phaseOf b = (phaseOf a+1)%24 at time
    change phaseOf a < 24 at small
    change phaseOf a%2 = s%2 at ph
    change d+1+phaseOf a < 24*k+27 at bound
    have odd : phaseOf b%2 = (s+1)%2 := by omega
    rw [show s+(d+1)=s+1+d by omega]
    by_cases endPhase : phaseOf a = 23
    · rw [ite_eq_left endPhase] at step
      simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at step
      obtain ⟨⟨⟨⟨size,cap⟩,br⟩,mask⟩,eq⟩ := step
      change 13 ≤ widthOf b at size
      change widthOf b ≤ widthOf (node i)+7 at cap
      have moved := move h shape (widthOf b-7) (by omega)
      change target (widthOf a) (widthOf b-7) (code a) x y = code b >>> 7 at eq
      change Holds R (s+1) k (widthOf b-7) (target (widthOf a) (widthOf b-7) (code a) x y) at moved
      rw [eq] at moved
      cases k with
      | zero => exact last_three (by omega) (by omega) mask moved d (by omega)
      | succ k =>
        have lift := promote (w:=widthOf b) (a:=code b) (by omega) (by omega) br moved
        exact ih (s+1) k j hj odd lift (show d+phaseOf b < 24*k+27 by omega)
    · rw [ite_eq_right endPhase,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at step
      have moved := move h shape (widthOf b) step.1
      change Holds R (s+1) k (widthOf b) (target (widthOf a) (widthOf b) (code a) x y) at moved
      rw [step.2] at moved
      exact ih (s+1) k j hj odd moved (show d+phaseOf b < 24*k+27 by omega)

private theorem initial_pad (k : Nat) {R : Nat → Bool}
    (h : winW (20+7*k) R 1 = etherRow 3 0 (20+7*k)) :
    winW (7*k+20) R 1 = pad k 0 (decodeW 20 528416) := by
  rw [show 7*k+20=20+7*k by omega,h]
  clear h
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pad,← ih,show 20+7*(k+1)=7+(20+7*k) by omega]
    unfold etherRow brick
    rw [seg_join _ 7 (20+7*k)]
    congr 1
    apply Rule30Ether.seg_congr
    intro i _
    apply ether_congr _ rfl
    omega

/-- Every right half `R` matching `20 + 7 * k` cells of `etherRow 3 0` at tick `1` satisfies
`u R i = decide (i % 2 = 1)` for all `i < 24 * k + 35`. -/
theorem ether_delay_24 (k : Nat) (R : Nat → Bool)
    (h : winW (20+7*k) R 1 = etherRow 3 0 (20+7*k)) :
    ∀ i < 24*k+35, u R i = decide (i%2=1) := by
  have e := initial_pad k h
  have facts : phaseOf (node 103) = 16 ∧ widthOf (node 103) = 13 ∧
      code (node 103) = 4128 := by decide +kernel
  have init : Holds R 0 (k+1) (widthOf (node 103)) (code (node 103)) := by
    rw [Holds,facts.2.1,facts.2.2,show 7*(k+1)+13=7*k+20 by omega]
    change winW (7*k+20) R 1 = pad (k+1) 0 (decodeW 13 4128)
    change winW (7*k+20) R 1 = pad k 0 (decodeW 20 528416) at e
    rw [e,← pad_more,show decodeW 20 528416 = brick 0 ++ decodeW 13 4128 by decide]
  intro i hi
  simpa only [Nat.zero_add] using retained R i 0 (k+1) 103 (by decide)
    (by rw [facts.1]) init (by rw [facts.1]; omega)

end Ruliology.CellularAutomata.Rule30EtherDelaySlope
