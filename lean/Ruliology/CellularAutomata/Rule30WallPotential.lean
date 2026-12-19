module

public import Ruliology.CellularAutomata.Rule30PulseRelay
public import Ruliology.CellularAutomata.Rule30Certificates.WallPotential

/-!
# How fast a black wall fixes successive pairs

For any initial row, n black ticks at site m force k white-black pairs
at sites m+1 through m+2k if 2n ≥ 17k+5. For seven pairs, 62 ticks
are necessary and sufficient, even among finite initial rows.

Use a bounded potential on the current eastern half-line. A tick costs
two units and deleting a locked pair can add at most 17. For a black
run ending in white, each pair supplies two extra ticks, reducing the
loss to 13. Using the moving wall geometry of Rule30PulseRelay and
masked Jen, every such run of length r < P in a periodic tail satisfies
21r < 13P+75 when the initial row has a leftmost black cell.
A white run of length r after s ≥ 9 blacks and ending in black
with s+r < P satisfies 21r < 13(P-s)+49.

These necessary conditions leave Problem 1 open.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WallPotential

open Rule30Jen Rule30Realization Rule30PulseRelay Rule30PulseRelay.EchoGeometry
set_option maxHeartbeats 900000

/-- Right half at time s, indexed from zero. -/
def east (x : Int → Bool) (m : Int) (s : Nat) : Word :=
  fun i => evol x s (m+1+(i:Int))

variable {x y : Int → Bool} {m : Int} {s n : Nat}

theorem eastTick (black : evol x s m = true) :
    east x m (s+1) = tick true (east x m s) := by
  funext i
  cases i with
  | zero =>
    simp only [east, tick, evol, Int.ofNat_zero, Int.add_zero, Int.ofNat_one,
      show m+1-1=m by omega, black]
  | succ i =>
    simp only [east, tick, evol]
    congr 2 <;> omega

theorem eastDrop (x : Int → Bool) (m : Int) (s : Nat) :
    east x (m+2) s = tl (tl (east x m s)) := by
  funext i
  simp only [east, tl]
  congr 1
  omega

theorem keepTick {w : Word} (h : Locked w) : Locked (tick true w) := by
  simp only [Locked, tick, h.1, h.2, rule, Bool.true_or, Bool.false_or]
  exact ⟨rfl,rfl⟩

theorem keep (locked : Locked (east x m s))
    (black : ∀ i, i<n → evol x (s+i) m = true) (i : Nat) (hi : i ≤ n) :
    Locked (east x m (s+i)) := by
  induction i with
  | zero => exact locked
  | succ i ih =>
    rw [← Nat.add_assoc, eastTick (black i (by omega))]
    exact keepTick (ih (by omega))

theorem single {t : Nat} (h : Locked (east x m t)) : WBAt x t m 1 := by
  intro i hi hi'
  have e : i=1 := by omega
  subst i
  simp only [Locked, east, Int.ofNat_zero, Int.ofNat_one, Int.add_zero] at h
  simpa only [Int.ofNat_one, Int.mul_one, show m+2-1=m+1 by omega,
    show m+1+1=m+2 by omega] using h

/-- For q=0 all pairs are simultaneous. For q=2 each pair is
ready at the outgoing white tick of the preceding stage. -/
def Lane (x : Int → Bool) (q : Nat) : Nat → Int → Nat → Prop
  | 0, _, _ => True
  | k+1, m, e => Locked (east x m e) ∧ (q=2 → evol x e m = false) ∧
      Lane x q k (m+2) (e+q)

private theorem nextWall {q : Nat} (step : q=0 ∨ q=2)
    (locked : Locked (east x m s)) (black : ∀ i, i<n → evol x (s+i) m = true)
    (last : q=2 → evol x (s+n) m = false) :
    (∀ i, i<n+q → evol x (s+i) (m+2) = true) ∧
      (q=2 → evol x (s+(n+q)) (m+2) = false) := by
  have prev (i : Nat) (hi : i≤n) : evol x (s+i) (m+2) = true := by
    simpa only [east, Int.ofNat_one, show m+1+1=m+2 by omega] using
      (keep locked black i hi).2
  rcases step with e|e
  · exact ⟨fun i hi => prev i (by omega),fun h => by omega⟩
  · subst q
    obtain ⟨a,b⟩ := wbAt_right_wall 1 (s+n) m (last rfl)
      (single (keep locked black n (by omega)))
    simp only [Int.ofNat_one, Int.mul_one, Nat.mul_one] at a b
    refine ⟨?_,fun _ => by rw [← Nat.add_assoc]; exact b⟩
    intro i hi
    by_cases le : i≤n
    · exact prev _ le
    · rw [show s+i=s+n+(i-n) by omega]
      exact a _ (by omega)

/-- Waiting uses one tick. Removing a pair costs at most 17 score
units, of which the outgoing wall restores 2q. -/
theorem advance {v : Word → Nat} (sc : Scores v) {q : Nat} (step : q=0 ∨ q=2)
    (k n : Nat) (m : Int) (s : Nat)
    (black : ∀ i, i<n → evol x (s+i) m = true)
    (last : q=2 → evol x (s+n) m = false)
    (budget : v (east x m s) + (17-2*q)*k ≤ 2*n+(17-2*q)) :
    Lane x q k m (s+n) := by
  cases k with
  | zero => exact True.intro
  | succ k =>
    rw [Nat.mul_succ] at budget
    by_cases l : Locked (east x m s)
    · obtain ⟨more,stop⟩ := nextWall step l black last
      refine ⟨keep l black n (by omega),last,?_⟩
      rw [Nat.add_assoc]
      refine advance sc step k (n+q) (m+2) s more stop ?_
      rw [eastDrop]
      have h := (sc (east x m s)).2.1 l
      omega
    · have drop := (sc (east x m s)).2.2 l
      have pos : 0<n := by omega
      rw [show s+n=s+1+(n-1) by omega]
      apply advance sc step (k+1) (n-1) m (s+1)
      · intro i hi
        rw [show s+1+i=s+(i+1) by omega]
        exact black _ (by omega)
      · rwa [show s+1+(n-1)=s+n by omega]
      · rw [eastTick (black 0 pos),Nat.add_zero,Nat.mul_succ]
        omega
termination_by 3*k+n
decreasing_by all_goals omega

theorem stationary {k e : Nat} (h : Lane x 0 k m e) : WBAt x e m k := by
  induction k generalizing m with
  | zero => intro i hi he; omega
  | succ k ih =>
    obtain ⟨l,_,p⟩ := h
    intro i hi le
    by_cases eq : i=1
    · subst i
      exact single l _ hi (by omega)
    · have g := ih p (i-1) (by omega) (by omega)
      rwa [show m+2+2*((i-1:Nat):Int)=m+2*(i:Int) by omega] at g

/-- The bound does not require a finite seed or a known eastern boundary. -/
theorem wallTime (x : Int → Bool) (m : Int) (k n s : Nat) (en : 17*k+5 ≤ 2*n)
    (h : ∀ u, u < n → evol x (s+u) m = true) : WBAt x (s+n) m k := by
  obtain ⟨v,sc⟩ := potential
  exact stationary (advance sc (.inl rfl) k n m s h (fun e => by omega)
    (by have := (sc (east x m s)).1;omega))

theorem builds : Builds (fun k => (17*k+6)/2) := by
  intro x m k s h
  exact wallTime x m k ((17*k+6)/2) s (by omega) h


/-- The outgoing white times are centered two sites farther right each time. -/
theorem moving {t k : Nat} (pulse : Pulse x t m n) (en : 13*k+9 ≤ 2*n) :
    Lane x 2 k m t := by
  obtain ⟨v,sc⟩ := potential
  obtain ⟨ht,b,e⟩ := pulse
  have h : evol x (t-n+n) m = false := by rwa [Nat.sub_add_cancel ht]
  have g := advance sc (q:=2) (.inr rfl) k n m (t-n) b (fun _ => h)
    (by have := (sc (east x m (t-n))).1;omega)
  rwa [Nat.sub_add_cancel ht] at g

/-- Apply the one-pair wall geometry successively to two different rows. -/
theorem agreement {k t u w : Nat} (d : DriveEq x y t u m) (b : Box x y t u m w)
    (hx : Lane x 2 k (m+(w:Int)) t) (hy : Lane y 2 k (m+(w:Int)) u) :
    ∀ a, a < w+4*k → evol x (t+a) (m+1) = evol y (u+a) (m+1) := by
  induction k generalizing t u w with
  | zero =>
    intro a ha
    exact cone_agree_gen t u m w d b a _ (by omega) (by omega)
  | succ k ih =>
    obtain ⟨lx,wx,px⟩ := hx
    obtain ⟨ly,wy,py⟩ := hy
    have g := wall_stage d b (wx rfl) (wy rfl) (single lx) (single ly)
    simp only [Nat.mul_one] at g
    rw [show m+(w:Int)+2=m+((w+2:Nat):Int) by omega] at px py
    intro a ha
    by_cases early : a<2
    · exact g a (by omega) _ (by omega) (by omega)
    · have z := ih (t:=t+2) (u:=u+2) (w:=w+2)
        (fun i => by simpa only [Nat.add_assoc] using d (2+i)) (g 2 (by omega))
        px py (a-2) (by omega)
      rwa [show t+2+(a-2)=t+a by omega, show u+2+(a-2)=u+a by omega] at z

/-- Some later copy of any complete cycle must differ from the next copy
at an exposed neighbor cell. This is the finite-left masked Jen theorem. -/
theorem disagreement {lo : Int} (left : x lo = true) (below : ∀ i, i<lo → x i=false)
    {T P t : Nat} (p : 0<P) (per : ∀ n, T≤n → evol x (n+P) m=evol x n m) (ht : T≤t) :
    ∃ a i, T ≤ a ∧ i < P ∧ DriveEq x x a t m ∧ evol x (a+i) m = false ∧
      evol x (a+i+P) (m+1) ≠ evol x (a+i) (m+1) := by
  apply Classical.byContradiction
  intro h
  refine Rule30FiniteMaskedJen.masked_jen left below m (T:=t) p
    (fun i hi => per i (by omega)) ?_
  intro u hu white
  let q := (u-t)/P
  let i := (u-t)%P
  have hi : i<P := Nat.mod_lt _ p
  have eq : t+q*P+i=u := by
    have e : q*P+i=u-t := by rw [Nat.mul_comm];exact Nat.div_add_mod _ _
    omega
  apply Classical.byContradiction
  intro neq
  apply h
  refine ⟨t+q*P,i,by omega,hi,?_,by rwa [eq],by rwa [eq]⟩
  intro j
  rw [show t+q*P+j=t+j+q*P by omega]
  exact periodic_mul (f:=fun n => evol x n m) per q (t+j) (by omega)

theorem periodDrive {T P a : Nat} (per : ∀ n, T≤n → evol x (n+P) m=evol x n m)
    (ha : T≤a) : DriveEq x x (a+P) a m := by
  intro i
  rw [show a+P+i=a+i+P by omega]
  exact per _ (by omega)

/-- Exact integer exclusion. -/
theorem blackExact {lo : Int} (left : x lo = true) (below : ∀ i, i<lo → x i=false)
    {T P r t : Nat} (per : ∀ n, T≤n → evol x (n+P) m=evol x n m)
    (ht : T≤t) (hr : r<P) (run : ∀ i, i<r → evol x (t+i) m=true)
    (white : evol x (t+r) m=false) (k : Nat) (en : 13*k+9 ≤ 2*r)
    (span : P-r ≤ 4*k) : False := by
  obtain ⟨a,i,ha,hi,copy,w,diff⟩ := disagreement left below (by omega : 0<P) per ht
  have pulse {u : Nat} (c : DriveEq x x u t m) : Pulse x (u+r) m r := by
    refine ⟨by omega,?_,by rw [c];exact white⟩
    intro j hj
    rw [Nat.add_sub_cancel,c]
    exact run _ hj
  have l : r≤i := by
    by_cases e : i<r
    · rw [copy,run i e] at w
      contradiction
    · omega
  have d := periodDrive per ha
  have v : DriveEq x x (a+P) t m := fun i => (d i).trans (copy i)
  have dr : DriveEq x x (a+P+r) (a+r) m :=
    fun j => by simpa only [Nat.add_assoc] using d (r+j)
  have g := agreement (w:=0) (k:=k) dr (fun p low high => by omega)
    (by simpa only [Int.ofNat_zero,Int.add_zero] using moving (pulse v) en)
    (by simpa only [Int.ofNat_zero,Int.add_zero] using moving (pulse copy) en)
    (i-r) (by omega)
  apply diff
  rwa [show a+P+r+(i-r)=a+i+P by omega,show a+r+(i-r)=a+i by omega] at g

/-- Every black run of length r<P ending in white in the periodic tail
satisfies 21r < 13P + 75. -/
theorem blackBound {lo : Int} (left : x lo = true) (below : ∀ i, i<lo → x i=false)
    {T P r t : Nat} (per : ∀ n, T≤n → evol x (n+P) m=evol x n m)
    (ht : T≤t) (hr : r<P) (run : ∀ i, i<r → evol x (t+i) m=true)
    (white : evol x (t+r) m=false) : 21*r < 13*P+75 := by
  by_cases lim : 13*P+75 ≤ 21*r
  · exact False.elim (blackExact left below per ht hr run white ((P-r+3)/4)
      (by omega) (by omega))
  · omega


open Rule30PeriodTwoSideways (FinConfig)

/-- The negative half is a finite checkerboard. The positive half lists
the input bits of the example, with the nearest bit least significant. -/
private def slow (p : Int) : Bool :=
  if p ≤ 0 then decide (-60 ≤ p ∧ p%2=0)
  else decide (p≤75) && (0x21569b43c0abfdd0bc5 : Nat).testBit (p-1).toNat

private theorem slowWall (t : Nat) (p : Int) (lo : -60+(t:Int)≤p) (hi : p≤0) :
    evol slow t p = decide (p%2=0) := by
  induction t generalizing p with
  | zero =>
    have e : -60≤p := by omega
    simp only [evol, slow, ite_eq_left hi, e, true_and]
  | succ t ih =>
    rw [evol, ih (p-1) (by omega) (by omega), ih p (by omega) hi]
    by_cases even : p%2=0
    · rw [decide_eq_true even, decide_eq_false (by omega : ¬(p-1)%2=0)]
      rfl
    · rw [decide_eq_false even, decide_eq_true (by omega : (p-1)%2=0),
          ih (p+1) (by omega) (by omega), decide_eq_true (by omega : (p+1)%2=0)]
      rfl

/-- A bit-parallel implementation of a black-driven half-line.
Only the first 75-t bits are used at tick t. -/
private def iter : Nat → Nat
  | 0 => 0x21569b43c0abfdd0bc5
  | t+1 =>
    let z := iter t
    ((z <<< 1) ||| 1) ^^^ (z ||| (z >>> 1))

private theorem iterBit (t i : Nat) (hi : t+i<75) (ht : t≤61) :
    (iter t).testBit i = evol slow t (1+(i:Int)) := by
  induction t generalizing i with
  | zero =>
    rw [evol,slow,ite_eq_right (by omega),decide_eq_true (by omega),
      show (1+(i:Int)-1).toNat=i by omega]
    rfl
  | succ t ih =>
    rw [iter,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_or,Nat.testBit_shiftRight,
      show 1+i=i+1 by omega, ih i (by omega) (by omega), ih (i+1) (by omega) (by omega),
      evol, show 1+((i+1:Nat):Int)=1+(i:Int)+1 by omega]
    unfold rule
    congr 1
    rw [Nat.testBit_shiftLeft]
    cases i with
    | zero =>
      rw [slowWall _ _ (by omega) (by omega)]
      rfl
    | succ i =>
      rw [decide_eq_true (by omega : i+1≥1),Nat.add_sub_cancel,
        ih i (by omega) (by omega), show 1+((i+1:Nat):Int)-1=1+(i:Int) by omega,
        Nat.testBit_succ 1]
      simp

private theorem lastBit : (iter 61).testBit 12 = true := by decide +kernel

private theorem failsAt {x : Int → Bool} {t : Nat}
    (q : evol x t (1+((12:Nat):Int)) = true) : ¬WBAt x t 0 7 := by
  intro h
  have w := (h 7 (by decide) (by decide)).1
  rw [show (0:Int)+2*((7:Nat):Int)-1=1+((12:Nat):Int) by decide] at w
  rw [w] at q
  contradiction

/-- A finite seed keeps site 0 black through tick 60, yet at tick 61
the seventh pair starts with a black cell. -/
theorem lowerSeven : ∃ x, FinConfig x ∧ (∀ i, i<61 → evol x i 0=true) ∧
    ¬WBAt x 61 0 7 := by
  have b (i : Nat) (hi : i<61) : evol slow i 0=true := slowWall i 0 (by omega) (by omega)
  refine ⟨slow,⟨75,?_⟩,b,?_⟩
  · intro p hp
    unfold slow
    split
    · exact decide_eq_false (by omega)
    · rw [decide_eq_false (by omega : ¬p≤75)]
      rfl
  · apply failsAt
    exact (iterBit 61 12 (by decide) (by decide)).symm.trans lastBit

/-- Every valid bound needs at least 62 black ticks for seven pairs, the
value of (17k+6)/2 at k = 7. In particular the additive 5 in 17k + 5 ≤ 2n
cannot be reduced to 3. -/
theorem sharpSeven {H : Nat → Nat} (b : Builds H) : 62 ≤ H 7 := by
  obtain ⟨x,_,run,bad⟩ := lowerSeven
  by_cases enough : 62 ≤ H 7
  · exact enough
  · have h := b x 0 7 (61-H 7) (fun i hi => run _ (by omega))
    rw [show 61-H 7+H 7=61 by omega] at h
    exact False.elim (bad h)

/-- A white run after at least nine blacks induces a black run one site east. -/
private theorem whitePulse {u r : Nat} (hs : 9≤s) (pos : 0<r)
    (black : ∀ i, i<s → evol x (u+i) m=true)
    (white : ∀ i, i<r → evol x (u+s+i) m=false)
    (last : evol x (u+s+r) m=true) :
    evol x (u+s) (m+1)=false ∧
      Pulse x (u+s+r+1) (m+1) r := by
  have st := Rule30FiniteBlackRuns.nine_black x (u+(s-9)) m (fun j hj => by
    rw [Nat.add_assoc]
    exact black _ (by omega))
  rw [show u+(s-9)+9=u+s by omega] at st
  have first : evol x (u+s+1) (m+1) = true := by
    have w : evol x (u+s) m=false := white 0 pos
    rw [evol,show m+1-1=m by omega,show m+1+1=m+2 by omega,w,st.1,st.2]
    rfl
  have span := Rule30FiniteBlackRuns.black_stays x m (u+s+1) (r-1) (fun i hi => by
    rw [Nat.add_assoc]
    exact white _ (by omega)) first
  have final := span (r-1) (by omega)
  rw [show u+s+1+(r-1)=u+s+r by omega] at final
  refine ⟨st.1,by omega,?_,?_⟩
  · intro i hi
    rw [show u+s+r+1-r+i=u+s+1+i by omega]
    exact span i (by omega)
  · rw [evol, show m+1-1=m by omega, last, final]
    rfl

/-- Companion bound for a white run following at least nine blacks. -/
theorem whiteBound {lo : Int} (left : x lo = true) (below : ∀ i, i<lo → x i=false)
    {T P r t : Nat} (per : ∀ n, T≤n → evol x (n+P) m=evol x n m)
    (ht : T≤t) (hs : 9≤s) (fit : s+r<P)
    (blk : ∀ a, a<s → evol x (t+a) m=true)
    (wht : ∀ a, a<r → evol x (t+s+a) m=false) (last : evol x (t+s+r) m=true) :
    21*r < 13*(P-s)+49 := by
  by_cases ok : 21*r < 13*(P-s)+49
  · exact ok
  exfalso
  have pos : 0<r := by omega
  let k := (P-s-r+1)/4
  have en : 13*k+9 ≤ 2*r := by dsimp [k];omega
  obtain ⟨a,i,ha,hi,copy,w,diff⟩ := disagreement left below (by omega : 0<P) per ht
  have pulse {u : Nat} (c : DriveEq x x u t m) :
      evol x (u+s) (m+1)=false ∧ Pulse x (u+s+r+1) (m+1) r := by
    apply whitePulse hs pos
    · intro j hj
      rw [c]
      exact blk j hj
    · intro j hj
      rw [Nat.add_assoc,c,← Nat.add_assoc]
      exact wht j hj
    · rw [Nat.add_assoc,c,← Nat.add_assoc]
      exact last
  have d := periodDrive per ha
  obtain ⟨u,b⟩ := pulse copy
  obtain ⟨v,c⟩ := pulse (u:=a+P) (fun i => (d i).trans (copy i))
  have l : s≤i := by
    by_cases e : i<s
    · rw [copy,blk i e] at w
      contradiction
    · omega
  apply diff
  rw [show a+i+P=a+P+i by omega]
  by_cases start : i=s
  · rw [start,u,v]
  by_cases early : i≤s+r
  · have e := b.2.1 (i-s-1) (by omega)
    have f := c.2.1 (i-s-1) (by omega)
    rw [show a+s+r+1-r+(i-s-1)=a+i by omega] at e
    rw [show a+P+s+r+1-r+(i-s-1)=a+P+i by omega] at f
    exact f.trans e.symm
  have dr : DriveEq x x (a+P+s+r+1) (a+s+r+1) m :=
    fun j => by simpa only [Nat.add_assoc] using d (s+r+1+j)
  have box : Box x x (a+P+s+r+1) (a+s+r+1) m 1 := by
    intro p low high
    rw [show p=m+1 by omega]
    exact c.2.2.trans b.2.2.symm
  have g := agreement (k:=k) dr box (moving c en) (moving b en)
    (i-s-r-1) (by dsimp [k];omega)
  rwa [show a+P+s+r+1+(i-s-r-1)=a+P+i by omega,
      show a+s+r+1+(i-s-r-1)=a+i by omega] at g

end Ruliology.CellularAutomata.Rule30WallPotential
