module
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30SidewaysLocks

/-!
# Parametric all-tail period-2 sideways ether-lock tower (`W_d = 19 + 7 d`)

For every depth rung `d : Nat` at window width `width d = 19 + 7 * d`, the two-phase 53-window
table `towerCodes d` (`6 + 7 * d` odd-tick columns of `Rule30Ether` followed by
`Rule30Ether.wallStates`) passes `Rule30SidewaysLocks.lockCheck` (`lockCheck_tower`), forcing an
alternating gate `u R`, infinitely supported sideways row `Psi R`, and permanent avoidance of
`Rule30GateTrap.trap` across every infinite tail (`family`, `prefix_transfer`). Explicit finitely
supported seeds `seedTower d` enter rung `d` at tick `1` and never enter any shallower rung `e < d`
(`no_smaller_rung`, `first_rung_unbounded`). Furthermore, no single positive-width `lockCheck` table
covers all trap-avoiding finite seeds (`no_single_exterior_table`), and unbounded per-seed capture
width reduces to pure-ether table nonexistence (`unbounded_iff_no_pure_table`).
-/

@[expose] public section
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Ruliology.CellularAutomata.Rule30EtherLockTower

open Rule30Ether Rule30StripCertificates Rule30SidewaysLocks Rule30PeriodTwoSideways Rule30Jen
open Rule30PeriodTwoCoupled (altCol)
open Rule30ZeroBoundary (FinSupp)

def depth (d : Nat) := 6 + 7*d
def width (d : Nat) := 19 + 7*d
def phase (k : Nat) := if k % 2 = 0 then 2 else 0
def brick (f : Nat) := etherRow 3 f 7
def frame : Nat → Nat → List Bool → List Bool
  | 0, f, v => etherRow 3 f 6 ++ v
  | d+1, f, v => brick f ++ frame d f v

def InEtherWallLock (d k : Nat) (w : List Bool) : Prop :=
  ∃ v, (phase k,v) ∈ wallStates ∧ w = frame d (phase k) v

theorem frame_length (d f : Nat) (v : List Bool) (hv : v.length = 13) :
    (frame d f v).length = width d := by
  induction d with
  | zero => simp [frame, etherRow, length_seg, hv, width]
  | succ d ih => simp [frame, brick, etherRow, length_seg, ih, width]; omega

theorem wall_length : ∀ e ∈ wallStates, e.2.length = 13 := by decide +kernel

def wallStep (f : Nat) (v : List Bool) (x : Bool) := lin3 (ether 2 f :: (v ++ [x]))

def afterWall (f : Nat) (v : List Bool) (x y : Bool) :=
  wallStep ((f+1)%4) (wallStep f v x) (rule (v.getLastD false) x y)

theorem base_shape : ∀ e ∈ wallStates, e.1 = 0 ∨ e.1 = 2 → ∀ x y : Bool,
    dstep (frame 0 e.1 e.2) x y = frame 0 ((e.1+2)%4) (afterWall e.1 e.2 x y) := by
  decide +kernel

theorem base_step : ∀ e ∈ wallStates, e.1 = 0 ∨ e.1 = 2 → ∀ x y : Bool,
    ((e.1+2)%4, afterWall e.1 e.2 x y) ∈ wallStates ∧
    dstep (frame 0 e.1 e.2) x y = frame 0 ((e.1+2)%4) (afterWall e.1 e.2 x y) := by
  intro e he hf x y
  have h := (wall_facts ((wall_facts he).2 x)).2 (rule (e.2.getLastD false) x y)
  rw [show ((e.1+1)%4+1)%4=(e.1+2)%4 by omega] at h
  exact ⟨h,base_shape e he hf x y⟩

theorem next_brick (d f : Nat) (hf : f = 0 ∨ f = 2) (v : List Bool) (x y : Bool) :
    dstep (frame (d+1) f v) x y = brick ((f+2)%4) ++ dstep (frame d f v) x y := by
  rcases hf with rfl | rfl <;> cases d <;> rfl

theorem frame_step (d f : Nat) (v : List Bool) (hf : f = 0 ∨ f = 2)
    (hv : (f,v) ∈ wallStates) (x y : Bool) :
    dstep (frame d f v) x y = frame d ((f+2)%4) (afterWall f v x y) := by
  induction d with
  | zero => exact (base_step (f,v) hv hf x y).2
  | succ d ih => rw [next_brick d f hf, ih]; rfl

theorem phase_vals (k : Nat) : phase k = 0 ∨ phase k = 2 := by
  unfold phase; split <;> simp

theorem phase_succ (k : Nat) : phase ((k+1)%2) = (phase k+2)%4 := by
  unfold phase; split <;> split <;> omega

theorem closed (d k : Nat) {w : List Bool} (h : InEtherWallLock d k w) (x y : Bool) :
    InEtherWallLock d ((k+1)%2) (dstep w x y) := by
  obtain ⟨v,hv,rfl⟩ := h
  refine ⟨afterWall (phase k) v x y, ?_, ?_⟩
  · rw [phase_succ]; exact (base_step (phase k,v) hv (phase_vals k) x y).1
  · rw [phase_succ]; exact frame_step d _ v (phase_vals k) hv x y

theorem read_head (d k : Nat) {w : List Bool} (h : InEtherWallLock d k w) :
    w.headD false = decide (k%2 = 0) := by
  obtain ⟨v,_,rfl⟩ := h
  by_cases hk : k%2 = 0
  · simp only [phase, hk, decide_true]; cases d <;> rfl
  · simp only [phase, hk, decide_false]; cases d <;> rfl

theorem persists (d k s : Nat) (R : Nat → Bool)
    (h : InEtherWallLock d k (winW (width d) R (2*s+1))) (n : Nat) :
    InEtherWallLock d ((k+n)%2) (winW (width d) R (2*(s+n)+1)) := by
  induction n with
  | zero => simpa [InEtherWallLock,phase] using h
  | succ n ih =>
    rw [show 2*(s+(n+1))+1 = (2*(s+n)+1)+2 by omega, winW_dstep _ _ _ (by omega)]
    rw [show (k+(n+1))%2 = ((k+n)%2+1)%2 by omega]
    exact closed d _ ih _ _

theorem family (d k s : Nat) (R : Nat → Bool)
    (h : InEtherWallLock d k (winW (width d) R (2*s+1))) :
    (∀ n, u R (s+n) = decide ((k+n)%2 = 0)) ∧ EventuallyPeriodic (u R) ∧
    ¬ FinSupp (Psi R) ∧ ∀ t, t%2=1 → Rule30GateTrap.win R t ∉ Rule30GateTrap.trap := by
  have read (n : Nat) : u R (s+n) = decide ((k+n)%2=0) := by
    have e := read_head _ _ (persists d k s R h n)
    rw [show width d = (18+7*d)+1 by unfold width; omega, winW_head, Nat.mod_mod] at e
    exact e
  have per : EventuallyPeriodic (u R) := by
    refine ⟨s,2,by decide,fun t ht => ?_⟩
    obtain ⟨n,rfl⟩ : ∃ n, t=s+n := ⟨t-s,by omega⟩
    rw [show s+n+2=s+(n+2) by omega,read,read,show (k+(n+2))%2=(k+n)%2 by omega]
  refine ⟨read,per,not_finSupp_Psi_of_eventuallyPeriodic R per,?_⟩
  apply not_mem_trap_of_recurring_two_gap
  intro N
  refine ⟨s+(2*N+k),by omega,?_,?_⟩
  · rw [read]; exact decide_eq_true (by omega)
  · rw [show s+(2*N+k)+2=s+(2*N+k+2) by omega,read]; exact decide_eq_true (by omega)

def wall3 : List Bool := [false,true,true,true,true,true,false,true,false,false,false,false,false]
theorem wall3_ok : (3,wall3) ∈ wallStates := by decide

def seedTower (d : Nat) (p : Nat) : Bool :=
  if p=0 then false else (frame d 3 wall3).getD (p-1) false

theorem seed_finite (d : Nat) : FinSupp (seedTower d) := by
  refine ⟨width d, fun p hp => ?_⟩
  have hl := frame_length d 3 wall3 (by decide)
  simp only [seedTower, ite_eq_right (show p ≠ 0 by omega), List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (show (frame d 3 wall3).length ≤ p-1 by omega)]
  rfl

def evenStep (w : List Bool) (x : Bool) := lin3 (true :: (w ++ [x]))

theorem even_brick (d : Nat) (x : Bool) :
    evenStep (frame (d+1) 3 wall3) x = brick 0 ++ evenStep (frame d 3 wall3) x := by
  cases d <;> rfl

def firstWall (x : Bool) := (evenStep (frame 0 3 wall3) x).drop 6

theorem entry_shape (d : Nat) (x : Bool) :
    evenStep (frame d 3 wall3) x = frame d 0 (firstWall x) := by
  induction d with
  | zero => cases x <;> rfl
  | succ d ih => rw [even_brick,ih]; rfl

theorem seed_entry (d : Nat) : InEtherWallLock d 1 (winW (width d) (seedTower d) 1) := by
  let F := drv altCol (seedTower d)
  have hrow : rowOf F 0 0 (width d) = frame d 3 wall3 := by
    unfold rowOf
    rw [← frame_length d 3 wall3 (by decide)]
    conv => rhs; rw [← seg_getD_self (frame d 3 wall3)]
    apply Rule30Ether.seg_congr
    intro i _
    change drv altCol (seedTower d) 0 (0+i+1) = _
    rw [Nat.zero_add, drv_init _ _ _ (by omega)]
    simp [seedTower]
  let x := F 0 (0+width d+1)
  refine ⟨firstWall x, ?_, ?_⟩
  · change (0,firstWall x) ∈ wallStates; cases x <;> decide
  · change rowOf F (0+1) 0 (width d) = _
    rw [rowOf_succ (drv_isR30 _ _),hrow]
    exact entry_shape d x

theorem seg_join (f : Nat → Bool) (m n : Nat) :
    seg f (m+n) = seg f m ++ seg (fun i => f (m+i)) n := by
  induction m generalizing f with
  | zero => simp [seg]
  | succ m ih =>
    rw [Nat.succ_add]
    change f 0 :: seg (fun i => f (i+1)) (m+n) = f 0 :: (_ ++ _)
    rw [ih]
    congr 3
    funext i
    congr 1
    omega

theorem frame_ether (d f : Nat) (v : List Bool) :
    frame d f v = etherRow 3 f (depth d) ++ v := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show depth (d+1) = 7 + depth d by unfold depth; omega]
    unfold etherRow
    rw [seg_join _ 7 (depth d), frame, ih, List.append_assoc]
    congr 2
    apply Rule30Ether.seg_congr
    intro i _
    apply ether_congr _ rfl
    omega

theorem prefix_transfer (d k s : Nat) (R S : Nat → Bool)
    (pre : ∀ i, i < width d + (2*s+1) → S (i+1) = R (i+1))
    (h : InEtherWallLock d k (winW (width d) R (2*s+1))) :
    InEtherWallLock d k (winW (width d) S (2*s+1)) := by
  have eq0 : rowOf (drv altCol S) 0 0 (width d + (2*s+1)) =
      rowOf (drv altCol R) 0 0 (width d + (2*s+1)) := by
    apply Rule30Ether.seg_congr
    intro i hi
    simp only [Nat.zero_add, drv_init _ _ _ (show 0 < i+1 by omega)]
    exact pre i hi
  have eqt := (Rule30GateTrap.rowOf_evolve S (2*s+1) 0 (width d)).trans
    ((congrArg (Rule30GateTrap.evolve 0 (2*s+1)) eq0).trans
      (Rule30GateTrap.rowOf_evolve R (2*s+1) 0 (width d)).symm)
  rw [show winW (width d) S (2*s+1) = winW (width d) R (2*s+1) by
    simpa only [Nat.zero_add,winW] using eqt]
  exact h

theorem decode_self : ∀ (w : List Bool), decodeW w.length (encList w) = w
  | [] => rfl
  | x :: l => by
    have h0 : (encList (x :: l)).testBit 0 = x := by
      cases x <;> simp [encList] <;> omega
    have h1 : (fun i => (encList (x :: l)).testBit (i + 1)) = (fun i => (encList l).testBit i) := by
      funext i
      rw [Nat.testBit_succ]
      congr 1
      cases x <;> simp [encList] <;> omega
    change (encList (x :: l)).testBit 0 ::
      seg (fun i => (encList (x :: l)).testBit (i + 1)) l.length = x :: l
    rw [h0,h1]
    exact congrArg (List.cons x) (decode_self l)

def phaseCodes (d k : Nat) : List Nat :=
  (wallStates.filter fun e => e.1 == phase k).map fun e => encList (frame d (phase k) e.2)
def towerCodes (d : Nat) := [phaseCodes d 0, phaseCodes d 1]

theorem code_spec (d k : Nat) (hk : k<2) (w : List Bool) :
    w ∈ cls (width d) (towerCodes d) k ↔ InEtherWallLock d k w := by
  have get : (towerCodes d).getD k [] = phaseCodes d k := by
    obtain rfl | rfl : k=0 ∨ k=1 := by omega
    all_goals rfl
  unfold cls
  rw [get]
  constructor
  · intro hw
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hw
    obtain ⟨⟨f,v⟩,hf,rfl⟩ := List.mem_map.mp hc
    obtain ⟨hv,he⟩ := List.mem_filter.mp hf
    have eq : f = phase k := beq_iff_eq.mp he
    subst f
    refine ⟨v,hv,?_⟩
    rw [← frame_length d (phase k) v (wall_length _ hv)]
    exact decode_self _
  · rintro ⟨v,hv,rfl⟩
    apply List.mem_map.mpr
    refine ⟨encList (frame d (phase k) v),List.mem_map.mpr ⟨(phase k,v),
      List.mem_filter.mpr ⟨hv,by simp⟩,rfl⟩,?_⟩
    rw [← frame_length d (phase k) v (wall_length _ hv)]
    exact decode_self _

theorem lockCheck_tower (d : Nat) : lockCheck (width d) 2 word2 (towerCodes d) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  have lt := List.mem_range.mp hk
  apply List.all_eq_true.mpr
  intro w hw
  have h := (code_spec d k lt w).mp hw
  have bit : word2.getD k false = decide (k%2=0) := by
    simpa [Nat.mod_eq_of_lt lt] using word2_mod_two k
  have good (x y : Bool) := (code_spec d ((k+1)%2) (by omega) _).mpr (closed d k h x y)
  simp only [Bool.and_eq_true,beq_iff_eq,succIn,List.contains_iff_mem]
  exact ⟨(read_head _ _ h).trans bit.symm,⟨⟨⟨good false false,good false true⟩,good true false⟩,good true true⟩⟩

theorem short_wall_gap : ∀ a ∈ wallStates, ∀ k : Fin 2,
    (frame 0 a.1 a.2).take 13 ≠ brick (phase k.val) ++ etherRow 3 (phase k.val) 6 := by
  decide +kernel

theorem head13 (d k : Nat) (v : List Bool) :
    (frame (d+1) (phase k) v).take 13 = brick (phase k) ++ etherRow 3 (phase k) 6 := by
  rcases phase_vals k with h | h <;> rw [h] <;> cases d <;> rfl

theorem no_short_frame (e d k g : Nat) (lt : e<d) (v u tail : List Bool)
    (hu : (g,u) ∈ wallStates) :
    frame d (phase k) v ≠ frame e g u ++ tail := by
  induction e generalizing d with
  | zero =>
    cases d with
    | zero => omega
    | succ d =>
      intro eq
      have h := congrArg (List.take 13) eq
      rw [List.take_append_of_le_length (show 13 ≤ (frame 0 g u).length by
        rw [frame_length _ _ _ (wall_length _ hu)]; decide),head13] at h
      have gap := short_wall_gap (g,u) hu ⟨k%2,by omega⟩
      simp only [phase,Nat.mod_mod] at gap
      exact gap h.symm
  | succ e ih =>
    cases d with
    | zero => omega
    | succ d =>
      intro eq
      have h := congrArg (List.drop 7) eq
      simp only [frame,List.append_assoc] at h
      rw [List.drop_left' (show (brick (phase k)).length=7 from length_seg _ _),
        List.drop_left' (show (brick g).length=7 from length_seg _ _)] at h
      exact ih d (by omega) h

theorem no_smaller_rung (d e : Nat) (lt : e<d) (s k : Nat) :
    ¬ InEtherWallLock e k (winW (width e) (seedTower d) (2*s+1)) := by
  obtain ⟨v,_,hv⟩ := persists d 1 0 (seedTower d) (seed_entry d) s
  simp only [Nat.zero_add] at hv
  rintro ⟨u,hu,he⟩
  let w := winW (width d) (seedTower d) (2*s+1)
  have take : w.take (width e) = winW (width e) (seedTower d) (2*s+1) := by
    apply seg_take
    unfold width; omega
  exact no_short_frame e d _ _ lt v u (w.drop (width e)) hu
    (hv.symm.trans ((List.take_append_drop (width e) w).symm.trans (by rw [take,he])))


theorem take_window (W V t : Nat) (R : Nat → Bool) (le : V≤W) :
    (winW W R t).take V = winW V R t := seg_take W V _ le

theorem pure_window (d s W : Nat) (le : W ≤ depth d) :
    winW W (seedTower d) (2*s+1) = etherRow 3 (phase (1+s)) W := by
  obtain ⟨v,_,hv⟩ := persists d 1 0 (seedTower d) (seed_entry d) s
  simp only [Nat.zero_add,phase,Nat.mod_mod] at hv
  rw [← take_window (width d) W _ _ (by unfold width depth at *; omega),hv,frame_ether]
  rw [List.take_append_of_le_length (by simpa only [etherRow,length_seg] using le)]
  apply seg_take _ _ _ le

def TableAt (W : Nat) (w : List Bool) : Prop :=
  ∃ (p : Nat) (word : List Bool) (codes : List (List Nat)) (k : Nat),
    0<p ∧ k<p ∧ lockCheck W p word codes=true ∧ w ∈ cls W codes k

def Captured (W : Nat) (R : Nat → Bool) : Prop :=
  ∃ s, TableAt W (winW W R (2*s+1))

theorem capture_iff_pure (W d : Nat) (le : W ≤ depth d) :
    Captured W (seedTower d) ↔ TableAt W (etherRow 3 0 W) := by
  constructor
  · rintro ⟨s,p,word,codes,k,hp,hk,hc,hw⟩
    let j := s%2
    have hn := lock_forever hc hp (seedTower d) (by omega) hk hw j
    rw [show 2*s+1+2*j=2*(s+j)+1 by omega,pure_window _ _ _ le] at hn
    have ph : phase (1+(s+j))=0 := by unfold phase; dsimp [j]; split <;> omega
    exact ⟨p,word,codes,_,hp,Nat.mod_lt _ hp,hc,ph ▸ hn⟩
  · intro h
    refine ⟨0,?_⟩
    rw [pure_window _ _ _ le]
    exact h

theorem first_rung_unbounded (B : Nat) :
    ∃ d, B < width d ∧ FinSupp (seedTower d) ∧
      InEtherWallLock d 1 (winW (width d) (seedTower d) 1) ∧
      (∀ t, t%2=1 → Rule30GateTrap.win (seedTower d) t ∉ Rule30GateTrap.trap) ∧
      ∀ e, width e ≤ B → ∀ s k, ¬ InEtherWallLock e k (winW (width e) (seedTower d) (2*s+1)) := by
  refine ⟨B+1,by unfold width; omega,seed_finite _,seed_entry _,(family _ 1 0 _ (seed_entry _)).2.2.2,?_⟩
  intro e he s k
  exact no_smaller_rung _ e (by unfold width at he; omega) s k

theorem captured_own (d : Nat) : Captured (width d) (seedTower d) :=
  ⟨0,2,word2,towerCodes d,1,by decide,by decide,lockCheck_tower d,
    (code_spec d 1 (by decide) _).mpr (seed_entry d)⟩

theorem unbounded_iff_no_pure_table :
    (∀ B, ∃ d, ∀ W, 0<W → W≤B → ¬ Captured W (seedTower d)) ↔
      ∀ W, 0<W → ¬ TableAt W (etherRow 3 0 W) := by
  constructor
  · intro h W hp ht
    obtain ⟨d,hd⟩ := h (width W)
    by_cases le : W ≤ depth d
    · exact hd W hp (by unfold width; omega) ((capture_iff_pure W d le).mpr ht)
    · exact hd (width d) (by unfold width; omega) (by unfold depth at le; unfold width; omega)
        (captured_own d)
  · intro h B
    refine ⟨B,?_⟩
    intro W hp hb cap
    exact h W hp ((capture_iff_pure W B (by unfold depth; omega)).mp cap)


theorem no_single_exterior_table (V p : Nat) (word : List Bool) (codes : List (List Nat))
    (hp : 0<p) (hc : lockCheck (V+1) p word codes=true) :
    ¬ (∀ R : Nat → Bool, FinSupp R →
      (∀ t, t%2=1 → Rule30GateTrap.win R t ∉ Rule30GateTrap.trap) →
      ∃ s k, k<p ∧ winW (V+1) R (2*s+1) ∈ cls (V+1) codes k) := by
  intro cover
  have fa := family 0 1 0 _ (seed_entry 0)
  obtain ⟨a,i,hi,ha⟩ := cover (seedTower 0) (seed_finite 0) fa.2.2.2
  obtain ⟨b,j,hj,hb⟩ := cover (rh 1891) (Rule30ZeroBoundary.IntegerForm.finSupp_rowOfNat 1891)
    (fun t ht => (exterior_locks_never_enter_trap t ht).2.2.1 _ (rh_prefix 1891 _))
  have sync (n : Nat) : u (seedTower 0) (a+(j+n)) = u (rh 1891) (b+(i+n)) := by
    rw [u_of_lock hc hp _ hi ha, u_of_lock hc hp _ hj hb, show i+(j+n)=j+(i+n) by omega]
  have seven : u (rh 1891) (b+(i+(13+7))) = u (rh 1891) (b+(i+13)) := by
    have q := (u_lock7_family (rh_prefix 1891 _) (b+i)).2
    rw [show b+(i+(13+7))=13+(b+i)+7 by omega,show b+(i+13)=13+(b+i) by omega]
    exact q
  have eq := (sync (13+7)).trans (seven.trans (sync 13).symm)
  have read := fa.1
  simp only [Nat.zero_add] at read
  rw [read,read] at eq
  by_cases h : (1+(a+(j+13)))%2=0
  · simp [h,show (1+(a+(j+(13+7))))%2≠0 by omega] at eq
  · simp [h,show (1+(a+(j+(13+7))))%2=0 by omega] at eq

theorem width_zero : ∀ R, Captured 0 R := by
  intro R
  exact ⟨0,1,[false],[[0]],0,by decide,by decide,by decide,List.mem_cons_self⟩

end Ruliology.CellularAutomata.Rule30EtherLockTower
