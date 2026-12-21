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

section
variable {p q B : Nat}

/-- Waiting uses one tick. Removing a pair costs at most p score
units, of which the outgoing wall restores q times d. -/
theorem progress {v : Word → Nat} (sc : Bounded p q B v) {d : Nat} (rate : q*d ≤ p) (step : d=0 ∨ d=2)
    (k n : Nat) (m : Int) (s : Nat)
    (black : ∀ i, i<n → evol x (s+i) m = true)
    (last : d=2 → evol x (s+n) m = false)
    (budget : v (east x m s) + (p-q*d)*k < q*n+(p-q*d)+q) :
    Lane x d k m (s+n) := by
  cases k with
  | zero => exact True.intro
  | succ k =>
    rw [Nat.mul_succ] at budget
    by_cases l : Locked (east x m s)
    · obtain ⟨more,stop⟩ := nextWall step l black last
      refine ⟨keep l black n (by omega),last,?_⟩
      rw [Nat.add_assoc]
      refine progress sc rate step k (n+d) (m+2) s more stop ?_
      rw [eastDrop, Nat.mul_add]
      have h := (sc (east x m s)).2.1 l
      omega
    · have drop := (sc (east x m s)).2.2 l
      have pos : 0<n := by
        by_cases z : n=0
        · subst n
          rw [Nat.mul_zero] at budget
          omega
        · omega
      rw [show s+n=s+1+(n-1) by omega]
      apply progress sc rate step (k+1) (n-1) m (s+1)
      · intro i hi
        rw [show s+1+i=s+(i+1) by omega]
        exact black _ (by omega)
      · rwa [show s+1+(n-1)=s+n by omega]
      · rw [eastTick (black 0 pos),Nat.add_zero,Nat.mul_succ]
        have eq : q*n=q*(n-1)+q := by
          rw [← Nat.mul_succ, show (n-1).succ=n by omega]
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

/-- A single uniform bound for all initial rows, starting sites and start times. -/
theorem uniform {v : Word → Nat} (sc : Bounded p q B v) {H : Nat → Nat}
    (en : ∀ k, B + p*k < q*H k + p + q) : Builds H := by
  intro x m k s h
  apply stationary
  refine progress sc (d:=0) (by simp) (.inl rfl) k (H k) m s h (fun e => by omega) ?_
  simp only [Nat.mul_zero, Nat.sub_zero]
  have := (sc (east x m s)).1
  specialize en k
  omega

theorem pulseLane {v : Word → Nat} (sc : Bounded p q B v) (rate : q*2 ≤ p) {t k : Nat} (pulse : Pulse x t m n) (en : B+(p-q*2)*k < q*n+(p-q*2)+q) :
    Lane x 2 k m t := by
  obtain ⟨ht,b,e⟩ := pulse
  have h : evol x (t-n+n) m = false := by rwa [Nat.sub_add_cancel ht]
  have g := progress sc (d:=2) rate (.inr rfl) k n m (t-n) b (fun _ => h)
    (by have := (sc (east x m (t-n))).1; omega)
  rwa [Nat.sub_add_cancel ht] at g


end

/-- Waiting uses one tick. Removing a pair costs at most 17 score
units, of which the outgoing wall restores 2q. -/
theorem advance {v : Word → Nat} (sc : Scores v) {q : Nat} (step : q=0 ∨ q=2)
    (k n : Nat) (m : Int) (s : Nat)
    (black : ∀ i, i<n → evol x (s+i) m = true)
    (last : q=2 → evol x (s+n) m = false)
    (budget : v (east x m s) + (17-2*q)*k ≤ 2*n+(17-2*q)) :
    Lane x q k m (s+n) := by
  exact progress (p:=17) (q:=2) (B:=22) sc (by rcases step with h|h <;> omega)
    step k n m s black last (by omega)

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

section
variable {p q B : Nat}
/-- Exact integer exclusion. -/
theorem exclude {v : Word → Nat} (sc : Bounded p q B v) (rate : q*2 ≤ p) {lo : Int} (left : x lo = true) (below : ∀ i, i<lo → x i=false)
    {T P r t : Nat} (per : ∀ n, T≤n → evol x (n+P) m=evol x n m)
    (ht : T≤t) (hr : r<P) (run : ∀ i, i<r → evol x (t+i) m=true)
    (white : evol x (t+r) m=false) (k : Nat) (en : B+(p-q*2)*k < q*r+(p-q*2)+q)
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
    (by simpa only [Int.ofNat_zero,Int.add_zero] using pulseLane sc rate (pulse v) en)
    (by simpa only [Int.ofNat_zero,Int.add_zero] using pulseLane sc rate (pulse copy) en)
    (i-r) (by omega)
  apply diff
  rwa [show a+P+r+(i-r)=a+i+P by omega,show a+r+(i-r)=a+i by omega] at g

end

/-- Exact integer exclusion. -/
theorem blackExact {lo : Int} (left : x lo = true) (below : ∀ i, i<lo → x i=false)
    {T P r t : Nat} (per : ∀ n, T≤n → evol x (n+P) m=evol x n m)
    (ht : T≤t) (hr : r<P) (run : ∀ i, i<r → evol x (t+i) m=true)
    (white : evol x (t+r) m=false) (k : Nat) (en : 13*k+9 ≤ 2*r)
    (span : P-r ≤ 4*k) : False := by
  obtain ⟨v,sc⟩ := potential
  exact exclude (p:=17) (q:=2) (B:=22) sc (by decide) left below per ht hr run white k
    (by omega) span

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

/-- The bit at position i on the positive side starts at bit i-1 of z. -/
def seed (z radius : Nat) (p : Int) : Bool :=
  if p ≤ 0 then decide (-(radius : Int) ≤ p ∧ p % 2 = 0)
  else decide (p ≤ radius) && z.testBit (p-1).toNat

theorem finite (z radius : Nat) : FinConfig (seed z radius) := by
  refine ⟨radius, ?_⟩
  intro p hp
  unfold seed
  split
  · exact decide_eq_false (by omega)
  · rw [decide_eq_false (by omega : ¬p ≤ radius)]
    rfl

theorem wall (z radius t : Nat) (p : Int)
    (lo : -(radius : Int) + (t : Int) ≤ p) (hi : p ≤ 0) :
    evol (seed z radius) t p = decide (p % 2 = 0) := by
  induction t generalizing p with
  | zero =>
    have e : -(radius : Int) ≤ p := by omega
    simp only [evol, seed, ite_eq_left hi, e, true_and]
  | succ t ih =>
    rw [evol, ih (p-1) (by omega) (by omega), ih p (by omega) hi]
    by_cases even : p % 2 = 0
    · rw [decide_eq_true even, decide_eq_false (by omega : ¬(p-1)%2=0)]
      rfl
    · rw [decide_eq_false even, decide_eq_true (by omega : (p-1)%2=0),
          ih (p+1) (by omega) (by omega), decide_eq_true (by omega : (p+1)%2=0)]
      rfl

/-- One simultaneous update of the east with the boundary input set to black. -/
def advanceBits (z : Nat) : Nat → Nat
  | 0 => z
  | t+1 =>
    let w := advanceBits z t
    ((w <<< 1) ||| 1) ^^^ (w ||| (w >>> 1))

/-- No wraparound or boundary approximation on the retained cone. -/
theorem advanceBits_correct (z radius t i : Nat) (hi : t+i < radius) :
    (advanceBits z t).testBit i = evol (seed z radius) t (1+(i:Int)) := by
  induction t generalizing i with
  | zero =>
    rw [evol, seed, ite_eq_right (by omega), decide_eq_true (by omega),
      show (1+(i:Int)-1).toNat = i by omega]
    rfl
  | succ t ih =>
    rw [advanceBits, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftRight,
      show 1+i = i+1 by omega, ih i (by omega), ih (i+1) (by omega),
      evol, show 1+((i+1:Nat):Int) = 1+(i:Int)+1 by omega]
    unfold rule
    congr 1
    rw [Nat.testBit_shiftLeft]
    cases i with
    | zero =>
      rw [wall _ _ _ _ (by omega) (by omega)]
      rfl
    | succ i =>
      rw [decide_eq_true (by omega : i+1≥1), Nat.add_sub_cancel,
        ih i (by omega), show 1+((i+1:Nat):Int)-1 = 1+(i:Int) by omega,
        Nat.testBit_succ 1]
      simp

/-- A single wrong first bit refutes the claim for k+1 pairs on a finite row. -/
theorem delayed (z t k : Nat) (bad : (advanceBits z t).testBit (2*k) = true) :
    ∃ x, FinConfig x ∧ (∀ i, i < t → evol x i 0 = true) ∧ ¬WBAt x t 0 (k+1) := by
  let radius := t + 2*k + 1
  refine ⟨seed z radius, finite _ _, ?_, ?_⟩
  · intro i hi
    exact wall z radius i 0 (by dsimp [radius]; omega) (by omega)
  · intro h
    have white := (h (k+1) (by omega) (by omega)).1
    rw [advanceBits_correct z radius _ _ (by dsimp [radius]; omega)] at bad
    rw [show (0:Int)+2*((k+1:Nat):Int)-1=1+((2*k:Nat):Int) by omega, bad] at white
    contradiction

/-- Delay at a single time also rules out every shorter uniform bound,
by using a suffix of the same black run. -/
theorem needs {H : Nat → Nat} (build : Builds H) {t k : Nat}
    (exampleAt : ∃ x, FinConfig x ∧ (∀ i, i<t → evol x i 0=true) ∧ ¬WBAt x t 0 k) :
    t+1 ≤ H k := by
  obtain ⟨x,_,run,bad⟩ := exampleAt
  by_cases enough : t+1 ≤ H k
  · exact enough
  · have h := build x 0 k (t-H k) (fun i hi => run _ (by omega))
    rw [show t-H k+H k=t by omega] at h
    exact False.elim (bad h)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem lowerThirty : ∃ x, FinConfig x ∧ (∀ i, i < 252 → evol x i 0 = true) ∧
    ¬WBAt x 252 0 30 :=
  delayed 0x8e8b82926ebb01a5735d98b57bfa9efa0c79f2fddd06ed6e64e6b0b790e66cf3
    252 29 (by decide +kernel)

theorem needsThirty {H : Nat → Nat} (build : Builds H) : 253 ≤ H 30 :=
  needs build lowerThirty


/-- A finite seed keeps site 0 black through tick 60, yet at tick 61
the seventh pair starts with a black cell. -/
theorem lowerSeven : ∃ x, FinConfig x ∧ (∀ i, i<61 → evol x i 0=true) ∧
    ¬WBAt x 61 0 7 :=
  delayed 0x21569b43c0abfdd0bc5 61 6 (by decide +kernel)

/-- Every valid bound needs at least 62 black ticks for seven pairs, the
value of (17k+6)/2 at k = 7. In particular the additive 5 in 17k + 5 ≤ 2n
cannot be reduced to 3. -/
theorem sharpSeven {H : Nat → Nat} (b : Builds H) : 62 ≤ H 7 :=
  needs b lowerSeven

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


/-! ## Ten exact times and the 108/13 bound

HORIZONTERM, MinimalSelfBuilder and Codex. The 17/2 results above remain
available. At 30 pairs the new guarantee and a finite delay meet at 253.
-/
namespace Refined

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/-- A simultaneous build bound for every k. -/
theorem builds : Builds (fun k => (108*k+61)/13) := by
  obtain ⟨v,sc⟩ := potential
  exact uniform sc (fun k => by omega)

/-- A uniform time exists, and a finite row remains unsettled one tick earlier. -/
def Sharp (k n : Nat) : Prop :=
  (∃ H, Builds H ∧ H k = n) ∧
  (∃ x, FinConfig x ∧ (∀ i, i<n-1 → evol x i 0=true) ∧ ¬WBAt x (n-1) 0 k)

theorem Sharp.minimal {k n : Nat} (s : Sharp k n) {H : Nat → Nat} (build : Builds H) :
    n ≤ H k := by
  have := needs build s.2
  omega

theorem exactThirty : Sharp 30 253 :=
  ⟨⟨_, builds, rfl⟩, lowerThirty⟩

theorem exactFourteen : Sharp 14 121 :=
  ⟨⟨_, builds, rfl⟩,
   delayed 0x66c4d397d0570fe7a1392fb51f6ceda5 120 13 (by decide +kernel)⟩

/-- At this rational slope, 61 is the least additive numerator. -/
theorem sharpConstant (c : Nat) (h : Builds (fun k => (108*k+c)/13)) : 61 ≤ c := by
  have e : 121 ≤ (108*14+c)/13 := exactFourteen.minimal h
  omega

/-- Additional equalities from the same uniform theorem and independent finite seeds. -/
theorem exactTimes :
    Sharp 7 62 ∧ Sharp 10 87 ∧ Sharp 12 104 ∧ Sharp 13 112 ∧
    Sharp 14 121 ∧ Sharp 16 137 ∧ Sharp 17 145 ∧ Sharp 18 154 ∧
    Sharp 20 170 ∧ Sharp 30 253 :=
  ⟨⟨⟨_, builds, rfl⟩, lowerSeven⟩,
   ⟨⟨_, builds, rfl⟩, delayed 0xb1310245 86 9 (by decide +kernel)⟩,
   ⟨⟨_, builds, rfl⟩, delayed 0x24d97a045 103 11 (by decide +kernel)⟩,
   ⟨⟨_, builds, rfl⟩, delayed 0x66c4d397d0570fe7a1392fb51f6ceda5 111 12 (by decide +kernel)⟩,
   exactFourteen,
   ⟨⟨_, builds, rfl⟩, delayed 0x46aa78a45 136 15 (by decide +kernel)⟩,
   ⟨⟨_, builds, rfl⟩,
    delayed 0xcce87feaae4ad3d0d0783c9b77ee8a1b0f0c7bff901374dd4b598634794c9e93 144 16
      (by decide +kernel)⟩,
   ⟨⟨_, builds, rfl⟩,
    delayed 0x5b675efd57a9256d4297cc51cbb7cd4a5c8f42aed9fde978e2f6ed0868a06045 153 17
      (by decide +kernel)⟩,
   ⟨⟨_, builds, rfl⟩,
    delayed 0x3fea3d027fc69a53c063f1fdcf80234e8b1e10a32142041fd2b6646cd9ab5145 169 19
      (by decide +kernel)⟩,
   exactThirty⟩

/-- After r black ticks ending in white, the first eastern cell agrees for 4k
ticks whenever the two wall drives agree from the white tick onwards. -/
theorem echo {x y : Int → Bool} {t u r k : Nat} {m : Int}
    (hx : Pulse x t m r) (hy : Pulse y u m r) (d : DriveEq x y t u m)
    (en : 82*k+75 ≤ 13*r) :
    ∀ i, i<4*k → evol x (t+i) (m+1) = evol y (u+i) (m+1) := by
  obtain ⟨v,sc⟩ := potential
  have l := pulseLane sc (by decide) (k:=k) hx (by omega)
  have g := pulseLane sc (by decide) (k:=k) hy (by omega)
  simpa only [Nat.zero_add] using Rule30WallPotential.agreement (w:=0) (k:=k)
    d (fun p low high => by omega)
    (by simpa only [Int.ofNat_zero,Int.add_zero] using l)
    (by simpa only [Int.ofNat_zero,Int.add_zero] using g)

/-- Exact integer obstruction from the moving-wall certificate. -/
theorem blackExact {x : Int → Bool} {m lo : Int} (left : x lo = true)
    (below : ∀ i, i<lo → x i=false)
    {T P r t : Nat} (per : ∀ n, T≤n → evol x (n+P) m=evol x n m)
    (ht : T≤t) (hr : r<P) (run : ∀ i, i<r → evol x (t+i) m=true)
    (white : evol x (t+r) m=false) : 13*r < 82*((P-r+3)/4)+75 := by
  obtain ⟨v,sc⟩ := potential
  by_cases lim : 82*((P-r+3)/4)+75 ≤ 13*r
  · exact False.elim (exclude sc (by decide) left below per ht hr run white ((P-r+3)/4)
      (by omega) (by omega))
  · omega

/-- A period-P tail on a finite-left row restricts each run of r<P blacks. -/
theorem blackBound {x : Int → Bool} {m lo : Int} (left : x lo = true)
    (below : ∀ i, i<lo → x i=false)
    {T P r t : Nat} (per : ∀ n, T≤n → evol x (n+P) m=evol x n m)
    (ht : T≤t) (hr : r<P) (run : ∀ i, i<r → evol x (t+i) m=true)
    (white : evol x (t+r) m=false) : 67*r < 41*P+272 := by
  have := blackExact left below per ht hr run white
  omega


end Refined

end Ruliology.CellularAutomata.Rule30WallPotential
