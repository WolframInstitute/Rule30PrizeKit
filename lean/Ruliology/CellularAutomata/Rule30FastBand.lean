module

public import Ruliology.CellularAutomata.Rule30OuterCover
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Certificates.OuterCoverPairs
public import Ruliology.CellularAutomata.Rule30Certificates.OuterCoverTwoStage

/-! An eight-tick contraction can carry a ten-cell cover toward the wall
faster than the row grows. Intersperse eight- and ten-tick stages to retain
the smaller asymptotic rate and leave a bounded inner suffix. -/
@[expose] public section

namespace Ruliology.CellularAutomata.Rule30FastBand

open Rule30ZeroBoundary IntegerForm Rule30LateTwins Rule30OuterCover

def quickExtensions (u : Nat) : List Nat :=
  ((List.range 1024).map fun z => iterR 8 (1024*u+z)).eraseDups

private theorem quick_mem (u v : Nat) :
    v ∈ quickExtensions u ↔ ∃ z < 1024, iterR 8 (1024*u+z) = v := by
  simp [quickExtensions]

private theorem quick_hit (u x : Nat) (cut : x >>> 10 = u) :
    iterR 8 x ∈ quickExtensions u := by
  apply (quick_mem ..).mpr
  refine ⟨x%1024, Nat.mod_lt _ (by decide), ?_⟩
  rw [←cut,Nat.shiftRight_eq_div_pow,Nat.div_add_mod]

private theorem trim_nodup (xs : List Nat) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp, trim_nodup _⟩
termination_by xs.length
decreasing_by
  have := List.length_filter_le (fun b => !b == x) xs
  simpa using Nat.lt_succ_of_le this

private theorem quick_size (u : Nat) : (quickExtensions u).length ≤ 27 := by
  obtain ⟨C,len,hit⟩ := one_block u
  apply Nat.le_trans (List.Nodup.length_le_of_subset (trim_nodup _) (l₂ := C) ?_) len
  intro x hx
  obtain ⟨z,hz,rfl⟩ := (quick_mem ..).mp hx
  apply hit
  rw [Nat.shiftRight_eq_div_pow]
  omega

inductive Stage where | quick | slow deriving DecidableEq

def ticks : Stage → Nat | .quick => 8 | .slow => 10
def cap : Stage → Nat | .quick => 27 | .slow => 23
def extend : Stage → Nat → List Nat | .quick => quickExtensions | .slow => extensions

private theorem ticks_le (a : Stage) : ticks a ≤ 10 := by cases a <;> decide
private theorem stage_size (a : Stage) (u : Nat) : (extend a u).length ≤ cap a := by
  cases a
  · exact quick_size u
  · exact extensions_size u

private theorem stage_hit (a : Stage) (u x : Nat) (cut : x >>> 10 = u) :
    iterR (ticks a) x ∈ extend a u := by
  cases a
  · exact quick_hit _ _ cut
  · exact extensions_hit _ _ cut

/-- The last stage in physical time is at the head of the schedule. -/
def frontier : List Stage → List Nat
  | [] => [0]
  | a :: rest => (frontier rest).flatMap (extend a)
def elapsed (P : List Stage) := (P.map ticks).sum
def limit (P : List Stage) := (P.map cap).prod
def margin : List Stage → Nat | [] => 0 | a :: _ => ticks a

theorem frontier_size (P : List Stage) : (frontier P).length ≤ limit P := by
  induction P with
  | nil => decide
  | cons a rest ih =>
    have bound (xs : List Nat) : (xs.flatMap (extend a)).length ≤ cap a * xs.length := by
      induction xs with
      | nil => simp
      | cons x xs h =>
        simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
        have := stage_size a x
        omega
    exact Nat.le_trans (bound _) (Nat.mul_le_mul_left _ ih)

/-- The time cost and the space needed by the last stage are separate.
At the preceding stage its available margin is at least ten. -/
theorem frontier_hit (P : List Stage) (y t : Nat) (nz : y ≠ 0)
    (age : elapsed P ≤ t) (space : 10*P.length + margin P ≤ y.log2+t+1) :
    leading (10*P.length) (iter F t y) ∈ frontier P := by
  induction P generalizing t with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,frontier,leading,Nat.sub_zero,List.mem_singleton,
      Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt Nat.lt_log2_self
  | cons a rest ih =>
    let s := t - ticks a
    have age' : ticks a + elapsed rest ≤ t := age
    have split : s + ticks a = t := by dsimp [s]; omega
    have height : 10*rest.length+10+ticks a ≤ y.log2+t+1 := by
      simpa [margin,Nat.mul_succ] using space
    have priorMargin : margin rest ≤ 10 := by cases rest <;> simp [margin,ticks_le]
    have prior := ih s (by omega) (by omega)
    have room : 10*rest.length+10 ≤ y.log2+s+1 := by omega
    have cut := longer_cut (10*rest.length) 10 (iter F s y) (by rwa [growing_width nz])
    simp only [List.length_cons,Nat.mul_succ]
    rw [←split,leading_later nz s (ticks a) _ room]
    exact List.mem_flatMap.mpr ⟨_,prior,stage_hit a _ _ cut⟩

/-- Spend q fast stages gaining two sites each on the growing width, then
use slow stages for the bulk, with one final fast stage at the inner end. -/
def schedule (q s : Nat) : List Stage :=
  .quick :: (List.replicate s .slow ++ List.replicate q .quick)

private theorem schedule_length (q s : Nat) : (schedule q s).length = q+s+1 := by
  simp [schedule,Nat.add_comm]

private theorem uniform_schedule (a : Stage) (n : Nat) :
    elapsed (List.replicate n a) = n*ticks a ∧ limit (List.replicate n a) = cap a ^ n := by
  induction n with
  | zero => simp [elapsed,limit]
  | succ n ih =>
    simp only [List.replicate_succ,elapsed,List.map_cons,List.sum_cons,limit,List.prod_cons]
    change ticks a + elapsed _ = _ ∧ cap a * limit _ = _
    rw [ih.1,ih.2,Nat.succ_mul,Nat.pow_succ]
    exact ⟨Nat.add_comm ..,Nat.mul_comm ..⟩

theorem schedule_time (q s : Nat) : elapsed (schedule q s) = 8*q+10*s+8 := by
  simp only [schedule,elapsed,List.map_cons,List.sum_cons,List.map_append,List.sum_append]
  change 8+(elapsed _ + elapsed _) = _
  rw [(uniform_schedule .slow s).1,(uniform_schedule .quick q).1]
  simp [ticks,Nat.mul_comm,Nat.add_comm]

theorem schedule_size (q s : Nat) :
    (frontier (schedule q s)).length ≤ 27^(q+1)*23^s := by
  apply Nat.le_trans (frontier_size _)
  simp only [schedule,limit,List.map_cons,List.prod_cons,List.map_append,List.prod_append]
  change 27*(limit _ * limit _) ≤ _
  rw [(uniform_schedule .slow s).2,(uniform_schedule .quick q).2]
  simp [cap,Nat.pow_succ,Nat.mul_comm,Nat.mul_left_comm]

theorem polynomial_overhead (q : Nat) :
    (frontier (schedule q (2^q))).length ≤ 2*(q+2^q+1)*23^(q+2^q+1) := by
  apply Nat.le_trans (schedule_size q _)
  have h := Nat.pow_le_pow_left (show 27 ≤ 2*23 by decide) (q+1)
  rw [Nat.mul_pow] at h
  have h' := Nat.mul_le_mul_right (23^(2^q)) h
  rw [Nat.mul_assoc,←Nat.pow_add,Nat.pow_succ 2 q] at h'
  have e : q+1+2^q=q+2^q+1 := by omega
  rw [e] at h'
  exact Nat.le_trans h' (Nat.mul_le_mul_right _ (by omega))

def fullRows (q s r : Nat) : List Nat :=
  (frontier (schedule q s)).flatMap fun u =>
    (List.range (2^(8+r))).map fun z => 2^(8+r)*u+z

theorem fullRows_length (q s r : Nat) :
    (fullRows q s r).length = (frontier (schedule q s)).length * 2^(8+r) := by
  unfold fullRows
  generalize frontier (schedule q s) = L
  induction L with
  | nil => simp
  | cons u L ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_range,
      List.length_cons,Nat.succ_mul,ih]
    omega

/-- Every starting width eventually fits into the *same* bounded-suffix
test. The width of the free inner part is independent of the seed. -/
theorem fullRows_hit (q s r y t : Nat) (nz : y ≠ 0) (age : 8*q+10*s+8 ≤ t)
    (width : y.log2+t+1 = 10*(q+s+1)+8+r) :
    iter F t y ∈ fullRows q s r := by
  let w := iter F t y
  have band := frontier_hit (schedule q s) y t nz (by rwa [schedule_time]) (by
    rw [schedule_length,width]; change 10*(q+s+1)+8 ≤ _; omega)
  rw [schedule_length] at band
  have bw : w.log2+1=10*(q+s+1)+8+r := by dsimp [w]; rwa [growing_width nz]
  have cast : (w.log2+1)-10*(q+s+1) = 8+r := by omega
  change leading _ w ∈ _ at band
  simp only [leading,cast,Nat.shiftRight_eq_div_pow] at band
  apply List.mem_flatMap.mpr
  refine ⟨_,band,List.mem_map.mpr ⟨w%2^(8+r), List.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),?_⟩⟩
  exact Nat.div_add_mod _ _

/-- A finite list's individual deadlines have a common strict bound. -/
private theorem uniformBound (xs : List Nat)
    (h : ∀ x ∈ xs, ∃ j, iter G j x % 2 = 0) :
    ∃ K, ∀ x ∈ xs, ∃ j < K, iter G j x % 2 = 0 := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons a xs ih =>
    obtain ⟨j,hj⟩ := h a List.mem_cons_self
    obtain ⟨k,hk⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨k+j+1,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | rest
    · exact ⟨j,by omega,hj⟩
    · obtain ⟨n,hn,pin⟩ := hk x rest
      exact ⟨n,by omega,pin⟩

/-- Exact reduction: cofinally many list tests for each suffix length
eight and nine suffice. A test quantifies over a finite computable list
and a single finite time horizon. -/
theorem q01_iff_bounded_suffix (slowStages : Nat → Nat) :
    Q01 ↔ ∀ r < 2, ∀ b : Nat, ∃ q ≥ b, ∃ K,
      ∀ x ∈ fullRows q (slowStages q) r, ∃ j < K, iter G j x % 2 = 0 := by
  constructor
  · intro h r _ b
    exact ⟨b,Nat.le_refl _,uniformBound _ (fun x _ => Q01_iff_integer.mp h x)⟩
  · intro test
    apply Q01_iff_integer.mpr
    intro x
    by_cases nz : x=0
    · subst x; exact ⟨0,rfl⟩
    let a := x.log2
    let r := (a+1)%2
    obtain ⟨q,hq,K,all⟩ := test r (by dsimp [r]; omega) a
    let s := slowStages q
    let width := 10*(q+s+1)+8+r
    let n := 5*(q+s+1)+4-(a+1)/2
    have pieces : 2*((a+1)/2)+r=a+1 := Nat.div_add_mod _ _
    have available : q ≤ q+s := Nat.le_add_right ..
    have fit : a+2*n+1=width := by dsimp only [n,width]; omega
    have age : 8*q+10*s+8 ≤ 2*n := by dsimp [width] at fit; omega
    have mem := fullRows_hit q s r x (2*n) nz age fit
    obtain ⟨j,_,white⟩ := all _ mem
    rw [←iter_G_eq_iter_F_two_mul] at white
    exact ⟨n+j,by rwa [iter_add]⟩

/-- Those suffixes which pass every even check determined by the suffix
alone. There are sixteen choices at either of the two selected widths. -/
def suffixes (r : Nat) : List Nat :=
  (List.range (2^(8+r))).filter fun z =>
    (List.range (4+r)).all fun j => iter G j z % 2 == 1

theorem sixteen (r : Nat) (hr : r < 2) : (suffixes r).length = 16 := by
  have casesR : r=0 ∨ r=1 := by omega
  rcases casesR with rfl | rfl <;> decide +kernel

/-- Dropping the ninth bit gives a bijection of the two lists. These
are the same sixteen choices, with one forced extension at odd width. -/
theorem suffix_pairing : ∀ z : Fin 256,
    (if z.val ∈ suffixes 1 then 1 else 0) + (if z.val+256 ∈ suffixes 1 then 1 else 0) =
      (if z.val ∈ suffixes 0 then 1 else 0 : Nat) := by decide +kernel

private theorem suffix_spec (r z : Nat) :
    z ∈ suffixes r ↔ z < 2^(8+r) ∧ ∀ j < 4+r, iter G j z % 2 = 1 := by
  simp [suffixes,List.all_eq_true]

private theorem suffix_observation {H z j : Nat} (big : 2*j < H)
    (small : z < 2^H) (u : Nat) :
    iter G j (2^H*u+z) % 2 = iter G j z % 2 := by
  let x := 2^H*u+z
  have low : x % 2^H = z := by
    dsimp [x]
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt small]
  have same := zrow_light_cone (L := rowOfNat x) (L' := rowOfNat z) (2*j) 1 (by
    intro i pos hi
    cases i with
    | zero => omega
    | succ i =>
      change x.testBit i = z.testBit i
      rw [←low,Nat.testBit_mod_two_pow]
      simp [show i < H by omega])
  simp only [zrow_rowOfNat_col1,Nat.testBit_zero] at same
  change iter G j x % 2 = _
  rw [iter_G_eq_iter_F_two_mul,iter_G_eq_iter_F_two_mul]
  by_cases a : iter F (2*j) x % 2 = 1 <;>
    by_cases b : iter F (2*j) z % 2 = 1 <;> simp_all <;> omega

/-- Cofinal tests on only sixteen named inner suffixes at either parity,
with every outer list and suffix independent of the initial seed width. -/
theorem q01_iff_sixteen (slowStages : Nat → Nat) :
    Q01 ↔ ∀ r < 2, ∀ b : Nat, ∃ q ≥ b, ∃ K,
      ∀ u ∈ frontier (schedule q (slowStages q)), ∀ z ∈ suffixes r,
        ∃ j < K, iter G j (2^(8+r)*u+z) % 2 = 0 := by
  constructor
  · intro h r hr b
    obtain ⟨q,hq,K,ok⟩ := (q01_iff_bounded_suffix slowStages).mp h r hr b
    refine ⟨q,hq,K,fun u hu z hz => ok _ ?_⟩
    exact List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr
      ⟨z,List.mem_range.mpr ((suffix_spec ..).mp hz).1,rfl⟩⟩
  · intro h
    apply (q01_iff_bounded_suffix slowStages).mpr
    intro r hr b
    obtain ⟨q,hq,K,ok⟩ := h r hr b
    refine ⟨q,hq,K+4+r,fun x hx => ?_⟩
    obtain ⟨u,hu,hx'⟩ := List.mem_flatMap.mp hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx'
    have small := List.mem_range.mp hz
    by_cases pass : ∀ j < 4+r, iter G j z % 2 = 1
    · obtain ⟨j,hj,white⟩ := ok u hu z ((suffix_spec ..).mpr ⟨small,pass⟩)
      exact ⟨j,by omega,white⟩
    · obtain ⟨j,hj⟩ := Classical.not_forall.mp pass
      have k : j < 4+r := Classical.byContradiction (fun h' => hj (fun h => (h' h).elim))
      refine ⟨j,by omega,?_⟩
      rw [suffix_observation (by omega) small]
      have odd : iter G j z % 2 ≠ 1 := fun odd => hj (fun _ => odd)
      omega

/-- Instead of assigning a free terminal suffix, produce the entire last
row by eight physical ticks on a predecessor that passes its local tests. -/
def parentStages (q s : Nat) : List Stage :=
  List.replicate s .slow ++ List.replicate q .quick

def parentSuffixes (r : Nat) : List Nat :=
  (List.range (2^(10+r))).filter fun z =>
    (List.range (5+r)).all fun j => iter G j z % 2 == 1

theorem thirty_two (r : Nat) (hr : r < 2) : (parentSuffixes r).length = 32 := by
  have casesR : r=0 ∨ r=1 := by omega
  rcases casesR with rfl | rfl <;> decide +kernel

theorem parent_size (q s : Nat) :
    (frontier (parentStages q s)).length ≤ 27^q*23^s := by
  apply Nat.le_trans (frontier_size _)
  simp only [parentStages,limit,List.map_append,List.prod_append]
  change limit _ * limit _ ≤ _
  rw [(uniform_schedule .slow s).2,(uniform_schedule .quick q).2]
  simp [cap,Nat.mul_comm]

/-- Only 32 complete candidate rows per parent band at either parity.
Eight final physical ticks tie the new inner part to the new outer block. -/
theorem q01_iff_coherent (slowStages : Nat → Nat) :
    Q01 ↔ ∀ r < 2, ∀ b : Nat, ∃ q ≥ b, ∃ K,
      ∀ u ∈ frontier (parentStages q (slowStages q)), ∀ z ∈ parentSuffixes r,
        ∃ j < K, iter G j (iter F 8 (2^(10+r)*u+z)) % 2 = 0 := by
  constructor
  · intro h r _ b
    let C := (frontier (parentStages b (slowStages b))).flatMap fun u =>
      (parentSuffixes r).map fun z => iter F 8 (2^(10+r)*u+z)
    obtain ⟨K,ok⟩ := uniformBound C (fun x _ => Q01_iff_integer.mp h x)
    refine ⟨b,Nat.le_refl _,K,fun u hu z hz => ok _ ?_⟩
    exact List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨z,hz,rfl⟩⟩
  · intro test
    apply Q01_iff_integer.mpr
    intro x
    apply Classical.byContradiction
    intro no
    have alive (j : Nat) : iter G j x % 2 = 1 := by have := not_exists.mp no j; omega
    have nz : x ≠ 0 := by intro e; subst x; exact (by decide : (0:Nat)%2 ≠ 1) (alive 0)
    let a := x.log2
    let r := (a+1)%2
    have parity : r < 2 := Nat.mod_lt _ (by decide)
    obtain ⟨q,hq,K,ok⟩ := test r parity a
    let s := slowStages q
    let P := parentStages q s
    let n := 5*(q+s+1)-(a+1)/2
    have pieces : 2*((a+1)/2)+r=a+1 := Nat.div_add_mod _ _
    have available : q ≤ q+s := Nat.le_add_right ..
    have width : a+2*n+1=10*(q+s+1)+r := by dsimp only [n]; omega
    have cost : elapsed P = 8*q+10*s := by
      have e := schedule_time q s
      change 8+elapsed P = _ at e
      omega
    have len : P.length=q+s := by simp [P,parentStages,Nat.add_comm]
    have room : margin P ≤ 10 := by cases P <;> simp [margin,ticks_le]
    have seen := frontier_hit P x (2*n) nz (by rw [cost]; omega) (by
      rw [len]; change 10*(q+s)+margin P ≤ a+2*n+1; omega)
    let w := iter F (2*n) x
    let z := w%2^(10+r)
    let u := w/2^(10+r)
    have decomp : 2^(10+r)*u+z=w := Nat.div_add_mod ..
    have bw : w.log2+1=10*(q+s)+10+r := by
      dsimp [w]; rw [growing_width nz]; change a+2*n+1=_; omega
    have inBand : u ∈ frontier P := by
      rw [len] at seen
      change leading (10*(q+s)) w ∈ _ at seen
      simpa [leading,bw,show 10*(q+s)+10+r-10*(q+s)=10+r by omega,
        u,Nat.shiftRight_eq_div_pow] using seen
    have small : z < 2^(10+r) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have continued (j : Nat) : iter G j w % 2 = 1 := by
      have e := alive (n+j)
      rw [iter_add,iter_G_eq_iter_F_two_mul x n] at e
      exact e
    have pin : z ∈ parentSuffixes r := by
      simp only [parentSuffixes,List.mem_filter,List.mem_range,List.all_eq_true,beq_iff_eq]
      refine ⟨small,fun j hj => ?_⟩
      rw [←suffix_observation (H:=10+r) (u:=u) (by omega) small,decomp]
      exact continued j
    obtain ⟨j,_,dead⟩ := ok u inBand z pin
    rw [decomp,show 8=2*4 by decide,←iter_G_eq_iter_F_two_mul] at dead
    have e := continued (4+j)
    rw [iter_add] at e
    omega

private def firstDifference (x y d : Nat) : Prop :=
  (∀ i < d, x.testBit i = y.testBit i) ∧ x.testBit d ≠ y.testBit d

private theorem firstDifference_step (d x y : Nat) (h : firstDifference x y (d+2)) :
    firstDifference (R x) (R y) d := by
  constructor
  · intro i hi
    simp only [R,Nat.testBit_xor,Nat.testBit_shiftRight,Nat.testBit_or]
    rw [h.1 (2+i) (by omega),h.1 (1+i) (by omega),h.1 i (by omega)]
  · simp only [R,Nat.testBit_xor,Nat.testBit_shiftRight,Nat.testBit_or]
    rw [h.1 (1+d) (by omega),h.1 d (by omega),Nat.add_comm 2 d]
    have flip (b c e : Bool) (ne : b ≠ c) : xor b e ≠ xor c e := by
      cases b <;> cases c <;> cases e <;> simp_all
    exact flip _ _ _ h.2

private theorem firstDifference_run (H d x y : Nat) (h : firstDifference x y (d+2*H)) :
    firstDifference (iterR H x) (iterR H y) d := by
  induction H generalizing x y with
  | zero => simpa [iterR] using h
  | succ H ih =>
    apply ih
    apply firstDifference_step
    rwa [show d+2*H+2 = d+2*(H+1) by omega]

/-- The obstruction to reading the next suffix from the preceding suffix
alone. A single changed exterior bit, 6 places farther out at a fast
stage or 10 at a slow stage, reaches the requested output bit. Both inputs
here are unrestricted, so the frontier may impose further correlations. -/
theorem suffix_reach (a : Stage) (d : Nat) :
    let u := 2^(d+2*ticks a-10)
    (∀ i ≤ d, u.testBit i = (0:Nat).testBit i) ∧
      (iterR (ticks a) (1024*u)).testBit d ≠ (iterR (ticks a) 0).testBit d := by
  have range : 10 < 2*ticks a := by cases a <;> decide
  dsimp only
  constructor
  · intro i hi
    simp [show d+2*ticks a-10 ≠ i by omega]
  · have e : 1024 * 2^(d+2*ticks a-10) = 2^(d+2*ticks a) := by
      change 2^10 * _ = _
      rw [←Nat.pow_add]; congr 1; omega
    rw [e]
    apply (firstDifference_run (ticks a) d _ _ ?_).2
    constructor
    · intro i hi; simp [show d+2*ticks a ≠ i by omega]
    · simp

end Ruliology.CellularAutomata.Rule30FastBand
