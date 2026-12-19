module

public import Ruliology.CellularAutomata.Rule30WallPotential
public import Ruliology.CellularAutomata.Rule30Certificates.WallRate

/-!
# A rate strictly below 17/2 for a black wall

At any site of any row, floor(59k/7) + 3 consecutive black ticks suffice to
fix the next k white-black pairs. This is exact at k = 7 and k = 14.
In particular H(k)/k cannot converge to 17/2.

The proof uses a single bounded score on the infinite eastern input.
A wait costs 7 units, while removal of a fixed pair adds at most 59.
In the moving case each pair supplies two more black ticks. The same
induction thus reduces the effective cost from 59 to 45. By the geometry
of Rule30PulseRelay, the limiting upper bound on the black-run
fraction in a period drops to 45/73.

The time induction, exact example and period exclusions adapt
Rule30WallPotential. All estimates concern arbitrary starting rows
or rows with a leftmost black cell. Problem 1 remains open.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WallRate
open Rule30Jen Rule30Realization Rule30PulseRelay Rule30PulseRelay.EchoGeometry
open Rule30WallPotential

set_option maxHeartbeats 1100000
variable {x : Int → Bool} {m : Int} {s n : Nat}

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

/-- Removing a pair costs A units and gives q extra ticks worth B each.
The net cost D satisfies D + Bq = A. If the remaining score is below B,
the leading pair is already locked, which accounts for the strict inequality. -/
theorem advance {A B C D : Nat} {v : Word → Nat} (sc : Scaled A B C v)
    {q : Nat} (step : q=0 ∨ q=2) (cost : D + B*q = A)
    (k n : Nat) (m : Int) (s : Nat)
    (black : ∀ i, i<n → evol x (s+i) m = true)
    (last : q=2 → evol x (s+n) m = false)
    (budget : v (east x m s) + D*k < B*n+D+B) :
    Lane x q k m (s+n) := by
  cases k with
  | zero => exact True.intro
  | succ k =>
    rw [Nat.mul_succ] at budget
    by_cases l : Locked (east x m s)
    · obtain ⟨more,stop⟩ := nextWall step l black last
      refine ⟨keep l black n (by omega),last,?_⟩
      rw [Nat.add_assoc]
      refine advance sc step cost k (n+q) (m+2) s more stop ?_
      rw [eastDrop,Nat.mul_add]
      have h := (sc (east x m s)).2.1 l
      omega
    · have drop := (sc (east x m s)).2.2 l
      have pos : 0<n := by
        cases n with
        | zero => rw [Nat.mul_zero] at budget;omega
        | succ => omega
      rw [show s+n=s+1+(n-1) by omega]
      apply advance sc step cost (k+1) (n-1) m (s+1)
      · intro i hi
        rw [show s+1+i=s+(i+1) by omega]
        exact black _ (by omega)
      · rwa [show s+1+(n-1)=s+n by omega]
      · rw [eastTick (black 0 pos),Nat.add_zero,Nat.mul_succ]
        have decomp : B*n = B*(n-1)+B := by
          rw [← Nat.mul_succ,show (n-1).succ=n by omega]
        omega
termination_by 3*k+n
decreasing_by all_goals omega

/-- The bound does not require a finite seed or a known eastern boundary. -/
theorem wallTime (x : Int → Bool) (m : Int) (k n s : Nat) (en : 59*k+15 ≤ 7*n)
    (h : ∀ u, u < n → evol x (s+u) m = true) : WBAt x (s+n) m k := by
  obtain ⟨v,sc⟩ := rateCertificate
  exact stationary (advance sc (D:=59) (.inl rfl) rfl k n m s h (fun e => by omega)
    (by have := (sc (east x m s)).1;omega))

/-- Uniform bound at every positive length. -/
def delay (k : Nat) := 59*k/7+3

theorem builds : Builds delay := by
  intro x m k s h
  exact wallTime x m k (delay k) s (by unfold delay;omega) h

/-- Every rational rate strictly above 59/7 holds from an explicit index. -/
theorem rate {a b k : Nat} (margin : 59*b < 7*a) (late : 21*b < k) :
    b * delay k < a*k := by
  have h0 : 7*delay k ≤ 59*k+21 := by unfold delay;omega
  have h1 := Nat.mul_le_mul_left b h0
  have h2 := Nat.mul_le_mul_right k (show 59*b+1 ≤ 7*a by omega)
  rw [Nat.mul_add,← Nat.mul_assoc b 59,Nat.mul_comm b 59,
    Nat.mul_comm b 21,← Nat.mul_assoc b 7,Nat.mul_comm b 7,
    Nat.mul_assoc 7] at h1
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 7] at h2
  omega

theorem strictRate (k : Nat) (large : 42<k) : 2*delay k < 17*k := by
  unfold delay
  omega

/-- This also settles rounding at the earlier slope. The constant
4 suffices. The instance at seven pairs rules out 3. -/
theorem rounded (x : Int → Bool) (m : Int) (k n s : Nat) (en : 17*k+4 ≤ 2*n)
    (h : ∀ u, u < n → evol x (s+u) m = true) : WBAt x (s+n) m k := by
  by_cases zero : k=0
  · intro i hi hi'
    omega
  exact wallTime x m k n s (by omega) h

/-- The outgoing white times are centered two sites farther right each time. -/
theorem moving {t k : Nat} (pulse : Pulse x t m n) (en : 45*k+29 ≤ 7*n) :
    Lane x 2 k m t := by
  obtain ⟨v,sc⟩ := rateCertificate
  obtain ⟨ht,b,e⟩ := pulse
  have h : evol x (t-n+n) m = false := by rwa [Nat.sub_add_cancel ht]
  have g := advance sc (D:=45) (q:=2) (.inr rfl) rfl k n m (t-n) b (fun _ => h)
    (by have := (sc (east x m (t-n))).1;omega)
  rwa [Nat.sub_add_cancel ht] at g

/-- Exact integer exclusion. -/
theorem blackExact {lo : Int} (left : x lo = true) (below : ∀ i, i<lo → x i=false)
    {T P r t : Nat} (per : ∀ n, T≤n → evol x (n+P) m=evol x n m)
    (ht : T≤t) (hr : r<P) (run : ∀ i, i<r → evol x (t+i) m=true)
    (white : evol x (t+r) m=false) (k : Nat) (en : 45*k+29 ≤ 7*r)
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
satisfies 73r < 45P + 251. -/
theorem blackBound {lo : Int} (left : x lo = true) (below : ∀ i, i<lo → x i=false)
    {T P r t : Nat} (per : ∀ n, T≤n → evol x (n+P) m=evol x n m)
    (ht : T≤t) (hr : r<P) (run : ∀ i, i<r → evol x (t+i) m=true)
    (white : evol x (t+r) m=false) : 73*r < 45*P+251 := by
  by_cases lim : 45*P+251 ≤ 73*r
  · exact False.elim (blackExact left below per ht hr run white ((P-r+3)/4)
      (by omega) (by omega))
  · omega

open Rule30PeriodTwoSideways (FinConfig)

/-- The negative half is a finite checkerboard. The positive half lists
the input bits of the example, with the nearest bit least significant. -/
private def slow (p : Int) : Bool :=
  if p ≤ 0 then decide (-119 ≤ p ∧ p%2=0)
  else decide (p≤148) && (0x80716247e69064f683c592652ce631f6ceda5 : Nat).testBit (p-1).toNat

private theorem slowWall (t : Nat) (p : Int) (lo : -119+(t:Int)≤p) (hi : p≤0) :
    evol slow t p = decide (p%2=0) := by
  induction t generalizing p with
  | zero =>
    have e : -119≤p := by omega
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
Only the first 148-t bits are used at tick t. -/
private def iter : Nat → Nat
  | 0 => 0x80716247e69064f683c592652ce631f6ceda5
  | t+1 =>
    let z := iter t
    ((z <<< 1) ||| 1) ^^^ (z ||| (z >>> 1))

private theorem iterBit (t i : Nat) (hi : t+i<148) (ht : t≤120) :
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

private theorem lastBit : (iter 120).testBit 26 = true := by decide +kernel

private theorem failsAt {x : Int → Bool} {t : Nat}
    (q : evol x t (1+((26:Nat):Int)) = true) : ¬WBAt x t 0 14 := by
  intro h
  have w := (h 14 (by decide) (by decide)).1
  rw [show (0:Int)+2*((14:Nat):Int)-1=1+((26:Nat):Int) by decide] at w
  rw [w] at q
  contradiction

/-- A finite seed keeps site 0 black through tick 119, yet at tick 120
the fourteenth pair starts with a black cell. -/
theorem lowerFourteen : ∃ x, FinConfig x ∧ (∀ i, i<120 → evol x i 0=true) ∧
    ¬WBAt x 120 0 14 := by
  have b (i : Nat) (hi : i<120) : evol slow i 0=true := slowWall i 0 (by omega) (by omega)
  refine ⟨slow,⟨148,?_⟩,b,?_⟩
  · intro p hp
    unfold slow
    split
    · exact decide_eq_false (by omega)
    · rw [decide_eq_false (by omega : ¬p≤148)]
      rfl
  · apply failsAt
    exact (iterBit 120 26 (by decide) (by decide)).symm.trans lastBit

theorem sharpFourteen {H : Nat → Nat} (b : Builds H) : 121 ≤ H 14 := by
  obtain ⟨x,_,run,bad⟩ := lowerFourteen
  by_cases enough : 121 ≤ H 14
  · exact enough
  · have h := b x 0 14 (120-H 14) (fun i hi => run _ (by omega))
    rw [show 120-H 14+H 14=120 by omega] at h
    exact False.elim (bad h)

/-- Both constraints already hold among finite rows. -/
theorem sharp {H : Nat → Nat} (b : Builds H) :
    delay 7 ≤ H 7 ∧ delay 14 ≤ H 14 :=
  ⟨sharpSeven b,sharpFourteen b⟩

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
    73*r < 45*(P-s)+161 := by
  by_cases ok : 73*r < 45*(P-s)+161
  · exact ok
  exfalso
  have pos : 0<r := by omega
  let k := (P-s-r+1)/4
  have en : 45*k+29 ≤ 7*r := by dsimp [k];omega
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

end Ruliology.CellularAutomata.Rule30WallRate
