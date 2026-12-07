module
public import Ruliology.CellularAutomata.Rule30EtherLockTower
public import Ruliology.CellularAutomata.Rule30LeftRichness

/-!
# Pure-ether controlled-walk equivalence, the 15-brick self-healing cutoff, and width-101 exclusion

Characterizes pure-ether sideways lock tables `TableAt (V + 1) (etherRow 3 0 (V + 1))` by parity
agreement along all controlled `dstep` walks (`table_iff_walk`, `escape_iff`) and reduces all-width
pure-ether table nonexistence to cofinal widths `6 + 7 * k` (`all_width_iff_brick_escapes`). On the
explicit family `M_d` prepending `d` seven-cell phase-3 ether bricks to `0x7ccda4f2805a7828`,
`candidate_cutoff` proves `good (rh (candidateCode d)) ↔ 15 ≤ d` via `graft_eq` and `prepend_good`
(self-healing into `lock2` at `d = 15`). Restarting `d = 14` at tick `28` (`physical101`) excludes
all pure-ether tables of width `1 ≤ W ≤ 101` (`no_table_through_101`, `no_capture_through_101`).
Also proves strict over-approximation of the six-cell strip cover via the ten-tick impossible word
`0200001201` (`spurious_eastern_word`).
-/

@[expose] public section
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Ruliology.CellularAutomata.Rule30PureEtherEscape

open Rule30Ether Rule30EtherLockTower Rule30StripCertificates Rule30SidewaysLocks
open Rule30PeriodTwoSideways Rule30PeriodTwoCoupled Rule30Jen
open Rule30DrivenPrefix (packed packed_sound)

inductive Walk (v : List Bool) : Nat → List Bool → Prop where
  | start : Walk v 0 v
  | step {n w} (h : Walk v n w) (x y : Bool) : Walk v (n+1) (dstep w x y)

private theorem lin_length : ∀ w : List Bool, (lin3 w).length = w.length - 2
  | [] | [_] | [_,_] => rfl
  | a :: b :: c :: w => by
    change (lin3 (b::c::w)).length + 1 = _
    rw [lin_length]
    simp

theorem dstep_length (w : List Bool) (x y : Bool) : (dstep w x y).length = w.length := by
  simp [dstep,lin_length]

theorem Walk.length_eq {v w n} (h : Walk v n w) : w.length = v.length := by
  induction h with
  | start => rfl
  | step h x y ih => simpa only [dstep_length] using ih

theorem Walk.in_table {W p word codes k v w n} (hp : 0 < p) (hk : k < p)
    (hc : lockCheck W p word codes = true) (hv : v ∈ cls W codes k) (h : Walk v n w) :
    w ∈ cls W codes ((k+n)%p) := by
  induction h with
  | start => simpa [Nat.mod_eq_of_lt hk] using hv
  | @step n w h x y ih =>
    have e : ((k+n)%p+1)%p = (k+(n+1))%p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    rw [← e]
    exact succIn_spec (lockCheck_spec hc (Nat.mod_lt _ hp) ih).2 x y

def atPhase (W k : Nat) (w : List Bool) : Prop :=
  ∃ n, n%2 = k ∧ Walk (etherRow 3 0 W) n w

noncomputable def phaseCodes' (W k : Nat) : List Nat := by
  classical
  exact (List.range (2^W)).filter fun c => decide (atPhase W k (decodeW W c))

noncomputable def classes (W : Nat) := [phaseCodes' W 0, phaseCodes' W 1]

theorem enc_bound : ∀ w : List Bool, encList w < 2^w.length
  | [] => by decide
  | a :: w => by
    have := enc_bound w
    cases a <;> simp only [encList, List.length_cons, Nat.pow_succ, Bool.false_eq_true,
      ↓reduceIte] <;> omega

theorem class_spec (W k : Nat) (hk : k < 2) (w : List Bool) :
    w ∈ cls W (classes W) k ↔ atPhase W k w := by
  classical
  have get : (classes W).getD k [] = phaseCodes' W k := by
    obtain rfl | rfl : k=0 ∨ k=1 := by omega
    all_goals rfl
  simp only [cls, get, List.mem_map, phaseCodes', List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨c,⟨_,h⟩,rfl⟩
    exact h
  · intro h
    obtain ⟨n,hn,path⟩ := h
    have len : w.length = W := path.length_eq.trans (length_seg _ _)
    have dec : decodeW W (encList w) = w := len ▸ decode_self w
    refine ⟨encList w, ⟨len ▸ enc_bound w, ?_⟩, dec⟩
    rw [dec]
    exact ⟨n,hn,path⟩

theorem word_read (k : Nat) (hk : k<2) :
    ([false,true] : List Bool).getD k false = decide (k=1) := by
  obtain rfl | rfl : k=0 ∨ k=1 := by omega
  all_goals rfl

theorem table_iff_walk (V : Nat) :
    TableAt (V+1) (etherRow 3 0 (V+1)) ↔
      ∀ n w, Walk (etherRow 3 0 (V+1)) n w → w.headD false = decide (n%2=1) := by
  constructor
  · rintro ⟨p,word,codes,k,hp,hk,hc,hv⟩ n w path
    have read := (lockCheck_spec hc (Nat.mod_lt _ hp) (path.in_table hp hk hc hv)).1
    let d := V+1
    have bound : V+1 ≤ depth d := by unfold d depth; omega
    have eq := pure_window d 0 (V+1) bound
    change winW (V+1) (seedTower d) (2*0+1) = etherRow 3 0 (V+1) at eq
    have b := u_of_lock hc hp (seedTower d) (s0:=0) hk (eq ▸ hv) n
    have e := (family d 1 0 _ (seed_entry d)).1 n
    rw [read, ← b, e]
    by_cases hn : n%2=1
    · simp [hn,show (1+n)%2=0 by omega]
    · simp [hn,show (1+n)%2≠0 by omega]
  · intro safe
    refine ⟨2,[false,true],classes (V+1),0,by decide,by decide,?_,?_⟩
    · apply List.all_eq_true.mpr
      intro k hk
      have lt := List.mem_range.mp hk
      apply List.all_eq_true.mpr
      intro w hw
      obtain ⟨n,hn,h⟩ := (class_spec _ _ lt w).mp hw
      have suc (x y : Bool) : dstep w x y ∈ cls (V+1) (classes (V+1)) ((k+1)%2) := by
        apply (class_spec _ _ (by omega) _).mpr
        exact ⟨n+1, by omega, h.step x y⟩
      simp only [Bool.and_eq_true, beq_iff_eq, succIn, List.contains_iff_mem]
      exact ⟨(safe n w h).trans (by rw [word_read _ lt,hn]),
        ⟨⟨⟨suc false false, suc false true⟩, suc true false⟩, suc true true⟩⟩
    · exact (class_spec _ _ (by decide) _).mpr ⟨0,rfl,.start⟩

theorem escape_iff (V : Nat) :
    ¬ TableAt (V+1) (etherRow 3 0 (V+1)) ↔
      ∃ n w, Walk (etherRow 3 0 (V+1)) n w ∧ w.headD false ≠ decide (n%2=1) := by
  classical
  rw [table_iff_walk]
  simp

private theorem lin_prefix : ∀ (a b : List Bool), a <+: b → lin3 a <+: lin3 b
  | [], _, _ => List.nil_prefix
  | [_], _, _ => List.nil_prefix
  | [_,_], _, _ => List.nil_prefix
  | i::j::k::s, _, ⟨tail,rfl⟩ => by
    obtain ⟨v,hv⟩ := lin_prefix (j::k::s) ((j::k::s)++tail) ⟨tail,rfl⟩
    exact ⟨v,congrArg (List.cons (rule i j k)) hv⟩

theorem project_step (w : List Bool) (m : Nat) (two : m+2≤w.length) (x y : Bool) :
    ∃ a b, (dstep w x y).take m = dstep (w.take m) a b := by
  have hlen : 2 ≤ (w.drop m).length := by rw [List.length_drop]; omega
  obtain ⟨a,b,tail,h⟩ : ∃ a b tail, w.drop m = a::b::tail := by
    cases h : w.drop m with
    | nil => simp [h] at hlen
    | cons a l =>
      cases l with
      | nil => simp [h] at hlen
      | cons b tail => exact ⟨a,b,tail,rfl⟩
  have split := List.take_append_drop m w
  rw [h] at split
  have pre : (false::(w.take m ++ [a,b])) <+: (false::(w ++ [x,y])) := by
    refine ⟨tail++[x,y],?_⟩
    conv => rhs; rw [← split]
    simp [List.append_assoc]
  obtain ⟨v,hv⟩ := lin_prefix _ _ pre
  have twice := lin_prefix _ _ (show (true::lin3 (false::(w.take m ++ [a,b]))) <+:
      (true::lin3 (false::(w ++ [x,y]))) from ⟨v,congrArg (List.cons true) hv⟩)
  obtain ⟨z,hz⟩ := twice
  change dstep (w.take m) a b ++ z = dstep w x y at hz
  refine ⟨a,b,?_⟩
  rw [← hz,List.take_append_of_le_length (by rw [dstep_length,List.length_take]; omega),
    List.take_of_length_le (by rw [dstep_length,List.length_take]; omega)]

theorem Walk.project {u v n} (h : Walk u n v) (m : Nat) (two : m+2≤u.length) :
    Walk (u.take m) n (v.take m) := by
  induction h with
  | start => exact .start
  | @step n w h x y ih =>
    obtain ⟨a,b,eq⟩ := project_step w m (by rwa [h.length_eq]) x y
    rw [eq]
    exact ih.step a b

theorem all_width_iff_brick_escapes :
    (∀ W, 0<W → ¬ TableAt W (etherRow 3 0 W)) ↔
    ∀ k, ∃ n w, Walk (etherRow 3 0 (depth k)) n w ∧ w.headD false ≠ decide (n%2=1) := by
  constructor
  · intro no k
    obtain ⟨V,hV⟩ : ∃ V, depth k=V+1 := ⟨depth k-1,by unfold depth; omega⟩
    rw [hV]
    exact (escape_iff V).mp (hV ▸ no (depth k) (by unfold depth; omega))
  · intro escapes W pos
    obtain ⟨V,rfl⟩ : ∃ V, W=V+1 := ⟨W-1,by omega⟩
    obtain ⟨n,w,path,bad⟩ := escapes (V+1)
    have two : (V+1)+2≤depth (V+1) := by unfold depth; omega
    have proj := path.project (V+1) (by simpa only [etherRow,length_seg] using two)
    rw [show (etherRow 3 0 (depth (V+1))).take (V+1) = etherRow 3 0 (V+1) from
      seg_take _ _ _ (by omega)] at proj
    apply (escape_iff V).mpr
    refine ⟨n,w.take (V+1),proj,?_⟩
    cases w <;> exact bad

def good (R : Nat → Bool) := ∀ s, u R s = decide (s%2=1)

def prepend (R : Nat → Bool) (p : Nat) : Bool :=
  if p=0 then false else if p ≤ 7 then ether (3+p) 3 else R (p-7)

def graft (R : Nat → Bool) (t p : Nat) : Bool :=
  if p ≤ 7 then ether (3+p) ((3+t)%4) else drv altCol R t (p-7)

theorem gate_ether (s : Nat) : ether 4 ((3+(2*s+1))%4) = decide (s%2=1) := by
  have h : s%2=0 ∨ s%2=1 := by omega
  rcases h with h | h
  · rw [show (3+(2*s+1))%4=0 by omega, h]
    rfl
  · rw [show (3+(2*s+1))%4=2 by omega, h]
    rfl

theorem port (t : Nat) : ether 10 ((3+t)%4) = altCol t := by
  rw [altCol_eq_B4_three]
  exact ether_congr (by decide) (by omega)

def localBit (f : Nat) (z : Bool) (p : Nat) :=
  if p≤7 then ether (3+p) f else z

theorem brick_law : ∀ f : Fin 4, ∀ p : Fin 7, ∀ z : Bool,
    (ether 10 f.val = false → z = ether 4 f.val) →
    ether (3+(p.val+1)) ((f.val+1)%4) =
      rule (localBit f.val z p.val) (localBit f.val z (p.val+1))
        (localBit f.val z (p.val+2)) := by decide

theorem graft_step (R : Nat → Bool) (t p : Nat)
    (mask : ether 10 ((3+t)%4) = false → drv altCol R t 1 = ether 4 ((3+t)%4)) :
    graft R (t+1) (p+1) = rule (graft R t p) (graft R t (p+1)) (graft R t (p+2)) := by
  let f := (3+t)%4
  let z := drv altCol R t 1
  by_cases small : p<7
  · have localEq (i : Nat) (hi : i≤8) : graft R t i = localBit f z i := by
      by_cases h7 : i≤7
      · simp [graft,localBit,f,h7]
      · have := show i=8 by omega
        subst i
        rfl
    rw [localEq _ (by omega),localEq _ (by omega),localEq _ (by omega)]
    have e := brick_law ⟨f,by dsimp [f]; omega⟩ ⟨p,small⟩ z mask
    simpa only [graft, ite_eq_left (show p+1≤7 by omega),
      show (3+(t+1))%4=(f+1)%4 by dsimp [f]; omega] using e
  · obtain ⟨j,rfl⟩ : ∃ j, p=j+7 := ⟨p-7,by omega⟩
    have left : graft R t (j+7) = drv altCol R t j := by
      cases j with
      | zero => exact (port t).trans (drv_col0 ..).symm
      | succ j => simp [graft]
    rw [left]
    simpa [graft] using (drv_isR30 altCol R t j)

theorem graft_rule {R : Nat → Bool} (h : good R) : IsR30 (graft R) := by
  intro t p
  apply graft_step
  rw [port t]
  intro he
  have odd : t%2=1 := by unfold altCol at he; simp at he; omega
  obtain ⟨s,rfl⟩ : ∃ s, t=2*s+1 := ⟨t/2,by omega⟩
  exact (h s).trans (gate_ether s).symm

theorem graft_init (R : Nat → Bool) (p : Nat) : drv altCol (prepend R) 0 p = graft R 0 p := by
  cases p with
  | zero => rfl
  | succ p =>
    rw [drv_init _ _ _ (by omega)]
    by_cases hp : p+1≤7
    · simp [prepend,graft,hp]
    · simp only [prepend,Nat.succ_ne_zero,↓reduceIte,hp,graft]
      exact (drv_init _ _ _ (by omega)).symm

theorem graft_one (R : Nat → Bool) (p : Nat) : drv altCol (prepend R) 1 p = graft R 1 p := by
  cases p with
  | zero => rfl
  | succ p =>
    rw [drv_isR30,graft_init,graft_init,graft_init]
    exact (graft_step R 0 p (fun h => by change true = false at h; contradiction)).symm

theorem graft_eq {R : Nat → Bool} (h : good R) (t p : Nat) :
    drv altCol (prepend R) t p = graft R t p := by
  induction t generalizing p with
  | zero => exact graft_init R p
  | succ t ih =>
    cases p with
    | zero =>
      rw [drv_col0,altCol_eq_B4_three]
      exact ether_congr rfl (by omega)
    | succ p =>
      rw [drv_isR30,ih,ih,ih]
      exact (graft_rule h t p).symm

theorem prepend_good {R : Nat → Bool} (h : good R) : good (prepend R) := by
  intro s
  exact (graft_eq h (2*s+1) 1).trans (gate_ether s)

def bricks (R : Nat → Bool) : Nat → Nat → Bool
  | 0 => R
  | k+1 => prepend (bricks R k)

theorem bricks_good {R : Nat → Bool} (h : good R) (k : Nat) : good (bricks R k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact prepend_good ih

def seed98 : Nat := 0x1f33693ca0169e0a37efdfbf7efdfbf7efdfbf7ef

theorem physical98 :
    Rule30ZeroBoundary.FinSupp (rh seed98) ∧
    winW 98 (rh seed98) 1 = etherRow 3 0 98 ∧ u (rh seed98) 373 = false := by
  refine ⟨Rule30ZeroBoundary.IntegerForm.finSupp_rowOfNat _,?_,?_⟩
  · rw [Rule30DepthThirteenLock.window_packed]
    decide +kernel
  · change drv altCol (rh seed98) (2*373+1) (0+1) = false
    rw [← packed_sound altCol _ seed98 (fun _ => rfl)]
    decide +kernel

def addBrick (m : Nat) := (m <<< 7) ||| 111

theorem prepend_rh (m : Nat) : prepend (rh m) = rh (addBrick m) := by
  funext p
  cases p with
  | zero => rfl
  | succ j =>
    change (if j+1=0 then false else if j+1≤7 then ether (3+(j+1)) 3
      else rh m (j+1-7)) = (addBrick m).testBit j
    simp only [Nat.succ_ne_zero, ↓reduceIte, addBrick, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hj : j<7
    · have small : ∀ i : Fin 7, ether (3+(i.val+1)) 3 = (111 : Nat).testBit i.val := by decide
      simpa [show j+1≤7 by omega,show ¬7≤j by omega,hj] using small ⟨j,hj⟩
    · have hz : (111 : Nat).testBit j=false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (by decide : 111<2^7) (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [show ¬j+1≤7 by omega,show 7≤j by omega,hz,show j+1-7=(j-7)+1 by omega]
      rfl

def past (m N : Nat) := (List.range N).all fun s =>
  (packed altCol m (2*s+1)).testBit 0 == decide (s%2=1)

theorem past_read {m N : Nat} (h : past m N = true) {s : Nat} (hs : s<N) :
    u (rh m) s = decide (s%2=1) := by
  have e := List.all_eq_true.mp h s (List.mem_range.mpr hs)
  have eq := beq_iff_eq.mp e
  exact (packed_sound altCol (rh m) m (fun _ => rfl) (2*s+1) 0).symm.trans eq

def arrest (m N : Nat) := past m N && decide
  (decodeW 19 (packed altCol m (2*N+1)) ∈ cls 19 lock2Codes 0)

theorem good_of_arrest {m N : Nat} (odd : N%2=1) (h : arrest m N = true) : good (rh m) := by
  obtain ⟨hh,he⟩ := (Bool.and_eq_true _ _).mp h
  have hw : winW 19 (rh m) (2*N+1) ∈ cls 19 lock2Codes 0 := by
    rw [Rule30DepthThirteenLock.window_packed]
    exact of_decide_eq_true he
  intro s
  by_cases lt : s<N
  · exact past_read hh lt
  · have e := u_of_lock (V:=18) lock2_ok (by decide) _ (s0:=N) (k:=0) (by decide) hw (s-N)
    rw [Nat.zero_add,word2_mod_two,show N+(s-N)=s by omega] at e
    by_cases hs : s%2=1
    · simpa [hs,show (s-N)%2=0 by omega] using e
    · simpa [hs,show (s-N)%2≠0 by omega] using e

theorem first_flip_98 : ∀ s, s<373 → u (rh seed98) s = decide (s%2=1) :=
  fun _ hs => past_read (m:=seed98) (N:=373) (by decide +kernel) hs

theorem translated_challengers_pin (k : Nat) :
    good (bricks (prepend (rh challenger)) k) ∧ good (bricks (prepend (rh seed98)) k) := by
  rw [prepend_rh,prepend_rh]
  exact ⟨bricks_good (good_of_arrest (N:=261) (by decide) (by decide +kernel)) k,
    bricks_good (good_of_arrest (N:=383) (by decide) (by decide +kernel)) k⟩

def candidateCode : Nat → Nat
  | 0 => 0x7ccda4f2805a7828
  | d+1 => addBrick (candidateCode d)

theorem candidate_shift (d k : Nat) :
    bricks (rh (candidateCode d)) k = rh (candidateCode (d+k)) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [bricks,ih,prepend_rh]; rfl

theorem candidate_prefix (d : Nat) :
    (∀ p, 0<p → p≤7*d → drv altCol (rh (candidateCode d)) 1 p = ether (3+p) 0) ∧
    drv altCol (rh (candidateCode d)) 1 (7*d+1) ≠ ether (3+(7*d+1)) 0 := by
  induction d with
  | zero => exact ⟨fun p h j => by omega,by decide⟩
  | succ d ih =>
    rw [candidateCode,← prepend_rh]
    constructor
    · intro p hp bound
      rw [graft_one]
      by_cases h7 : p≤7
      · simp [graft,h7]
      · rw [graft,ite_eq_right h7,ih.1 (p-7) (by omega) (by omega)]
        exact ether_congr (by omega) rfl
    · rw [graft_one,graft,ite_eq_right (show ¬7*(d+1)+1≤7 by omega),
        show 7*(d+1)+1-7=7*d+1 by omega]
      exact fun e => ih.2 (e.trans (ether_congr (by omega) rfl))

theorem candidate_cutoff (d : Nat) :
    good (rh (candidateCode d)) ↔ 15≤d := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro low
    have e := bricks_good h (14-d)
    rw [candidate_shift,show d+(14-d)=14 by omega] at e
    have read := e 373
    change u (rh seed98) 373 = true at read
    rw [physical98.2.2] at read
    contradiction
  · intro hd
    have base := (translated_challengers_pin 0).2
    change good (prepend (rh seed98)) at base
    rw [prepend_rh] at base
    change good (rh (candidateCode 15)) at base
    have e := bricks_good base (d-15)
    rwa [candidate_shift,show 15+(d-15)=d by omega] at e

def seed101 : Nat := packed altCol seed98 28

theorem physical101 :
    Rule30ZeroBoundary.FinSupp (rh seed101) ∧
    winW 101 (rh seed101) 1 = etherRow 3 0 101 ∧
    winW 102 (rh seed101) 1 ≠ etherRow 3 0 102 ∧
    (∀ s, s<359 → u (rh seed101) s = decide (s%2=1)) ∧ u (rh seed101) 359 = false := by
  refine ⟨Rule30ZeroBoundary.IntegerForm.finSupp_rowOfNat _,?_,?_,?_,?_⟩
  · rw [Rule30DepthThirteenLock.window_packed]; decide +kernel
  · rw [Rule30DepthThirteenLock.window_packed]; decide +kernel
  · exact fun _ hs => past_read (m:=seed101) (N:=359) (by decide +kernel) hs
  · change drv altCol (rh seed101) (2*359+1) (0+1) = false
    rw [← packed_sound altCol _ seed101 (fun _ => rfl)]
    decide +kernel

theorem no_table_through_101 (V : Nat) (bound : V+1≤101) :
    ¬ TableAt (V+1) (etherRow 3 0 (V+1)) := by
  apply competing_prefix V (rh seed101)
  · rw [← take_window 101 _ _ _ bound,physical101.2.1]
    exact seg_take _ _ _ bound
  · exact ⟨359,by rw [physical101.2.2.2.2]; decide⟩

theorem no_capture_through_101 (d W : Nat) (pos : 0<W) (b : W≤101) (le : W≤depth d) :
    ¬ Captured W (seedTower d) := by
  obtain ⟨V,rfl⟩ : ∃ V, W=V+1 := ⟨W-1,by omega⟩
  exact fun c => no_table_through_101 V b ((capture_iff_pure _ _ le).mp c)

theorem rebased_challenger_pins (k : Nat) : good (bricks (prepend (rh seed101)) k) := by
  rw [prepend_rh]
  exact bricks_good (good_of_arrest (N:=369) (by decide) (by decide +kernel)) k

open Rule30LeftRichnessStripCert (segment dfaWords)

def hear : List Bool → List Bool → List Bool
  | [], _ => []
  | b::bs, w => (b || w.headD false) :: hear bs (lin3 (b::w))

theorem hear_cone {F : Nat → Nat → Bool} (hF : IsR30 F) (n t : Nat) :
    hear (segment (fun s => F s 0) t n) (rowOf F t 0 n) =
      segment (fun s => F s 0 || F s 1) t n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have e : rowOf F (t+1) 0 n = lin3 (F t 0 :: rowOf F t 0 (n+1)) := by
      rw [rowOf_succ hF]
      unfold rowOf
      rw [seg_succ]
    simp only [segment,hear,rowOf_head,← e,ih]

def boundaryWord : List Bool := [false,true,false,false,false,false,false,true,false,false]
def orWord : List Bool := [false,true,false,false,false,false,true,true,false,true]

theorem spurious_eastern_word :
    orWord ∈ dfaWords 0 boundaryWord ∧
    ∀ (F : Nat → Nat → Bool), IsR30 F → ∀ t,
      ¬ (segment (fun s => F s 0) t 10 = boundaryWord ∧
         segment (fun s => F s 0 || F s 1) t 10 = orWord) := by
  constructor
  · decide +kernel
  · intro F hF t h
    have eq := hear_cone hF 10 t
    rw [h.1,h.2] at eq
    let w := rowOf F t 0 10
    have len : w.length=10 := length_seg _ _
    have check : ∀ i : Fin 1024, hear boundaryWord (decodeW 10 i.val) ≠ orWord := by
      decide +kernel
    have small : encList w < 1024 := by
      have e := enc_bound w
      rwa [len] at e
    exact check ⟨encList w,small⟩ (by
      change hear boundaryWord (decodeW 10 (encList w)) = orWord
      rw [show decodeW 10 (encList w) = w from len ▸ decode_self w]
      exact eq)

end Ruliology.CellularAutomata.Rule30PureEtherEscape
