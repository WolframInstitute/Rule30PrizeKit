module

public import Ruliology.CellularAutomata.Rule30PulseRelay
public import Ruliology.CellularAutomata.Rule30FastImage
public import Ruliology.CellularAutomata.Rule30FiniteStrips

@[expose] public section

/-!
# A five-pair relay for black runs

A width-18 strip driven by 44 black cells starts with five white-black pairs,
even with arbitrary input at its eastern edge. We check the strip images with
Rule30FastImage and feed the resulting bound into Rule30PulseRelay. Five
separate one-pair stages lose 35 ticks. The five-pair stage loses 34.

For any column of any row with a leftmost black cell, a run of r blacks
ending in white with r < P excludes an eventual period P if 17P+83 ≤ 27r.
The analogous exclusion for a white run of length r after s ≥ 9 blacks
holds when 17(P-s)+49 ≤ 27r and s+r < P. These improve the asymptotic
coefficient from 7/11 to 17/27. For short periods keep the earlier bounds.

The backwards scan of Rule30SparseWhitePeriods now works for any column
with a leftmost initial black cell. Two short strip checks bound the period
by 23 for two whites and 48 for three. They initialize the recurrence for
all larger white counts. Four whites now give 139 instead of 274.
-/

namespace Ruliology.CellularAutomata.Rule30FivePairRelay
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30StripCertificates Rule30FastImage Rule30PulseRelay

/-- Reachable K-bit windows after t black inputs with a free exterior. -/
def go (K : Nat) : Nat → Nat
  | 0 => fullSet K
  | t+1 => fimage K true (go K t)

/-- All windows in go K t begin with j white-black pairs. -/
def locks (K t : Nat) : Nat → Bool
  | 0 => true
  | i+1 => (go K t &&& bm (2*i) K == 0) &&
    (go K t &&& bm (2*i+1) K == go K t) && locks K t i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
theorem lock5 : locks 18 44 5 = true := by decide +kernel

theorem reaches (x : Int → Bool) (m : Int) (K t s : Nat)
    (h : ∀ u, u < t → evol x (s+u) m = true) :
    ∃ r, Rule30FiniteStrips.Enc x K (s+t) m r ∧ (go K t).testBit r = true := by
  induction t with
  | zero =>
    have hh := Rule30FiniteStrips.enc_encRow (x:=x) K s m
    exact ⟨_, hh, by rw [go, testBit_fullSet, decide_eq_true hh.1]⟩
  | succ t ih =>
    obtain ⟨r,hr,hm⟩ := ih (fun u hu => h u (by omega))
    have z := Rule30FiniteStrips.enc_step hr
    rw [h t (by omega)] at z
    exact ⟨_,z,fimage_mem hr.1 hm _⟩

theorem decode {K t r j : Nat} (ok : locks K t j = true)
    (hr : r < 2^K) (mem : (go K t).testBit r = true) :
    ∀ i < j, r.testBit (2*i) = false ∧ r.testBit (2*i+1) = true := by
  induction j with
  | zero => intro i hi; omega
  | succ j ih =>
    simp only [locks, Bool.and_eq_true, beq_iff_eq] at ok
    intro i hi
    by_cases eq : i = j
    · subst i
      have a := congrArg (fun x : Nat => x.testBit r) ok.1.1
      have b := congrArg (fun x : Nat => x.testBit r) ok.1.2
      simp only [Nat.testBit_and, testBit_bm, decide_eq_true hr, mem,
        Bool.true_and, Nat.zero_testBit] at a b
      exact ⟨a,b⟩
    · exact ih ok.2 i (by omega)

theorem force {K t j : Nat} (ok : locks K t j = true) (room : 2*j ≤ K)
    (x : Int → Bool) (m : Int) (s : Nat)
    (h : ∀ u, u < t → evol x (s+u) m = true) :
    EchoGeometry.WBAt x (s+t) m j := by
  obtain ⟨r,hr,hm⟩ := reaches x m K t s h
  intro i i1 ij
  have e := decode ok hr.1 hm (i-1) (by omega)
  rw [hr.2 _ (by omega),hr.2 _ (by omega)] at e
  rw [show m + 2*(i:Int)-1 = m+1+((2*(i-1) : Nat) : Int) by omega,
      show m + 2*(i:Int) = m+1+((2*(i-1)+1 : Nat) : Int) by omega]
  exact e

theorem fivePairs (x : Int → Bool) (m : Int) (s : Nat)
    (black : ∀ u, u < 44 → evol x (s+u) m = true) :
    EchoGeometry.WBAt x (s+44) m 5 :=
  force lock5 (by decide) x m s black

def cost (k : Nat) := if k = 5 then 44 else 9*k

theorem builds : Builds cost := by
  intro x m k s h
  by_cases e : k = 5
  · subst k
    exact fivePairs x m s h
  · simp only [cost, ite_eq_right e] at h ⊢
    exact nineBuilds x m k s h

/-- Reserve the last two to six pairs for the single-pair bound. -/
def need (j : Nat) := 7*j+2-(j-2)/5

theorem relayNeed (j n : Nat) (enough : need j ≤ n) : Relays cost n j := by
  unfold need at enough
  by_cases small : j ≤ 6
  · exact seven rfl j n (by omega)
  · have c : cost 5 = 44 := rfl
    have rest := relayNeed (j-5) (n-cost 5+2*5) (by unfold need; omega)
    have full := Relays.step (n:=n) (k:=5) (by decide) (by omega) rest
    rwa [show 5+(j-5)=j by omega] at full
termination_by j

theorem schedule (j n : Nat) (enough : 34*j+16 ≤ 5*n) : Relays cost n j :=
  relayNeed j n (by unfold need; omega)

/-- No eventual period P admits a black run r ending in white with
27r ≥ 17P+83, for any starting row with a leftmost black cell. -/
theorem blackBound {x : Int → Bool} {lo : Int} (m : Int)
    (left : x lo = true) (below : ∀ i, i<lo → x i=false)
    (T P r t : Nat) (per : ∀ n, T≤n → evol x (n+P) m=evol x n m)
    (ht : T≤t) (hr : r<P) (run : ∀ a, a<r → evol x (t+a) m=true)
    (white : evol x (t+r) m=false) (bound : 17*P+83 ≤ 27*r) : False := by
  let j := (P-r+3)/4
  exact black_period cost builds m left below T P r t per ht hr run white j
    (schedule j r (by dsimp [j]; omega)) (by dsimp [j]; omega)

/-- White-run counterpart after a black run of length at least nine. -/
theorem whiteBound {x : Int → Bool} {lo : Int} (m : Int)
    (left : x lo = true) (below : ∀ i, i<lo → x i=false)
    (T P s r t : Nat) (per : ∀ n, T≤n → evol x (n+P) m=evol x n m)
    (ht : T≤t) (hs : 9≤s) (fit : s+r<P)
    (blk : ∀ a, a<s → evol x (t+a) m=true)
    (wht : ∀ a, a<r → evol x (t+s+a) m=false) (last : evol x (t+s+r) m=true)
    (bound : 17*(P-s)+49 ≤ 27*r) : False := by
  let j := (P-s-r+1)/4
  exact white_period cost builds m left below T P s r t per ht hs fit blk wht last
    (by omega) j (schedule j r (by dsimp [j]; omega)) (by dsimp [j]; omega)

/-- Bound the entire period in terms of its white count. -/
def span : Nat → Nat
  | 0 => 0
  | k+1 => if k = 1 then 23 else if k = 2 then 48 else span k + need (span k / 4 + 1)

/-- Number of white dates in [s,s+n). -/
def count (f : Nat → Bool) (s : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (!f s).toNat + count f (s+1) n

/-- All represented strips have the same nearest cell. -/
def agree (w a : Nat) : Bool := (a &&& bm 0 w == 0) || (a &&& bm 0 w == a)

/-- Test each length-n input word with at most k white ticks separately. -/
def test (w : Nat) : Nat → Nat → Nat → Bool
 | 0, _, A => agree w A
 | n+1, k, A => test w n k (fimage w true A) &&
   (k == 0 || test w n (k-1) (fimage w false A))

private def Covered (x : Int → Bool) (m : Int) (w t A : Nat) :=
  ∃ r, Rule30FiniteStrips.Enc x w t m r ∧ A.testBit r = true

private theorem allRows (x : Int → Bool) (m : Int) (w t : Nat) :
    Covered x m w t (fullSet w) := by
  have h := Rule30FiniteStrips.enc_encRow (x:=x) w t m
  exact ⟨_, h, by rw [testBit_fullSet, decide_eq_true h.1]⟩

private theorem push {x : Int → Bool} {m : Int} {w t A : Nat} {b : Bool}
    (row : Covered x m w t A) (driver : evol x t m = b) :
    Covered x m w (t+1) (fimage w b A) := by
  obtain ⟨r,e,h⟩ := row
  have a := Rule30FiniteStrips.enc_step e
  rw [driver] at a
  exact ⟨_,a,fimage_mem e.1 h _⟩

private theorem read {x : Int → Bool} {m : Int} {w t A : Nat} (hw : 0 < w)
    (row : Covered x m w t A) (h : agree w A = true) :
    evol x t (m+1) = !(A &&& bm 0 w == 0) := by
  obtain ⟨r,e,mem⟩ := row
  have a := e.2 0 hw
  simp only [Int.natCast_zero, Int.add_zero] at a
  rw [← a]
  by_cases z : A &&& bm 0 w = 0
  · have b := congrArg (fun q : Nat => q.testBit r) z
    simp only [Nat.testBit_and, testBit_bm, decide_eq_true e.1, mem,
      Bool.true_and, Nat.zero_testBit] at b
    simp [z,b]
  · have nz : A &&& bm 0 w = A := by simpa [agree,z] using h
    have b := congrArg (fun q : Nat => q.testBit r) nz
    simp only [Nat.testBit_and, testBit_bm, decide_eq_true e.1, mem, Bool.true_and] at b
    simp [z,b]

private theorem testSound {x : Int → Bool} {m : Int} {w : Nat} (hw : 0<w)
    {n k A t P : Nat} (ok : test w n k A = true)
    (a : Covered x m w t A) (b : Covered x m w (t+P) A)
    (same : ∀ i, t≤i → evol x (i+P) m = evol x i m)
    (few : count (fun i => evol x i m) t n ≤ k) :
    evol x (t+n+P) (m+1) = evol x (t+n) (m+1) := by
  induction n generalizing k A t with
  | zero => exact (read hw b ok).trans (read hw a ok).symm
  | succ n ih =>
    rw [count] at few
    rw [test, Bool.and_eq_true] at ok
    rw [show t+(n+1)=t+1+n by omega]
    have h := push b (same t (Nat.le_refl _))
    rw [show t+P+1=t+1+P by omega] at h
    cases c : evol x t m with
    | true =>
      rw [c] at h few
      exact ih ok.1 (push a c) h (fun i hi => same i (by omega)) (by simpa using few)
    | false =>
      rw [c] at h few
      simp at few
      have extra : k ≠ 0 := by omega
      have accept : test w n (k-1) (fimage w false A) = true := by
        simpa [extra] using ok.2
      exact ih accept (push a c) h (fun i hi => same i (by omega)) (by omega)

private theorem splitCount (f : Nat → Bool) (s l r : Nat) :
    count f s (l+r) = count f s l + count f (s+l) r := by
  induction l generalizing s with
  | zero => simp [count]
  | succ l ih =>
    rw [Nat.succ_add, count, ih, count, show s+1+l=s+(l+1) by omega, Nat.add_assoc]

private theorem blackOfZero {f : Nat → Bool} {s n : Nat}
    (h : count f s n = 0) : ∀ i, i<n → f (s+i) = true := by
  induction n generalizing s with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [count] at h
    intro i hi
    cases c : f s with
    | false => simp [c] at h
    | true =>
      cases i with
      | zero => exact c
      | succ i =>
        rw [show s+(i+1)=s+1+i by omega]
        exact ih (s:=s+1) (by omega) i (by omega)

/- A 23-tick history with at most one white tick determines the neighbor. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 60000000 in
theorem two : test 9 23 1 (fullSet 9) = true := by decide +kernel

/- For 48 ticks with at most two whites, only the case with 25 leading
black ticks remains after applying the preceding test to the suffix. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 60000000 in
theorem three : test 11 23 2 (go 11 25) = true := by decide +kernel

private theorem countEnd (f : Nat → Bool) (s n : Nat) :
    count f s (n+1) = count f s n + (!f (s+n)).toNat := by
  induction n generalizing s with
  | zero => simp [count]
  | succ n ih =>
    rw [count, ih, count, show s+1+n=s+(n+1) by omega, Nat.add_assoc]

private theorem countMove {f : Nat → Bool} {T P : Nat}
    (per : ∀ a, T ≤ a → f (a+P) = f a) (s : Nat) (late : T ≤ s) :
    count f s P = count f T P := by
  induction late with
  | refl => rfl
  | step late ih =>
    rename_i s
    have e := countEnd f s P
    rw [per s late, count] at e
    exact (Nat.add_left_cancel (e.trans (Nat.add_comm _ _))).trans ih

private theorem firstWhite (f : Nat → Bool) (s n : Nat)
    (last : f (s+n) = false) :
    ∃ r d, n = r+d ∧ f (s+r) = false ∧ (∀ a, a < r → f (s+a) = true) ∧
      count f s (n+1) = count f (s+r+1) d + 1 := by
  induction n generalizing s with
  | zero =>
    refine ⟨0,0,rfl,last,fun a ha => by omega,?_⟩
    change f s = false at last
    simp [count, last]
  | succ n ih =>
    cases hit : f s with
    | false =>
      refine ⟨0,n+1,by omega,hit,fun a ha => by omega,?_⟩
      simp [count, hit, Nat.add_comm]
    | true =>
      rw [show s+(n+1)=s+1+n by omega] at last
      obtain ⟨r,d,e,white,black,w⟩ := ih (s+1) last
      refine ⟨r+1,d,by omega,by rwa [show s+(r+1)=s+1+r by omega],?_,?_⟩
      · intro a ha
        cases a with
        | zero => exact hit
        | succ a => rw [show s+(a+1)=s+1+a by omega]; exact black a (by omega)
      · rw [count, w, show s+(r+1)=s+1+r by omega, hit]
        simp

private theorem segment {f : Nat → Bool} {T v : Nat} (white : f v = false)
    (bound : ∀ s r d, T ≤ s → s+r+d=v → f (s+r) = false →
      (∀ a, a<r → f (s+a)=true) → r < need (d/4+1))
    (twoB : ∀ a, T ≤ a → a+23=v → count f a 23 ≤ 1 → False)
    (threeB : ∀ a, T ≤ a → a+48=v → count f a 48 ≤ 2 → False)
    (n s : Nat) (late : T ≤ s) (finish : s+n=v+1) :
    n ≤ span (count f s n) := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    obtain ⟨r,d,e,hit,black,cnt⟩ := firstWhite f s n (by rwa [show s+n=v by omega])
    have b := bound s r d late (by omega) hit black
    have small := segment white bound twoB threeB d (s+r+1) (by omega) (by omega)
    have endCount := countEnd f s n
    rw [show s+n=v by omega, white, cnt] at endCount
    change _ = count f s n + 1 at endCount
    rw [cnt, span]
    split
    · rename_i h
      by_cases short : n<23
      · omega
      · have eq := splitCount f s (n-23) 23
        rw [show n-23+23=n by omega] at eq
        exact False.elim (twoB (s+(n-23)) (by omega) (by omega) (by omega))
    · split
      · rename_i h
        by_cases short : n<48
        · omega
        · have eq := splitCount f s (n-48) 48
          rw [show n-48+48=n by omega] at eq
          exact False.elim (threeB (s+(n-48)) (by omega) (by omega) (by omega))
      · unfold need at b ⊢
        omega
termination_by n

/-- Any column in any configuration with a leftmost black cell. -/
theorem periodSpan {x : Int → Bool} {lo : Int} (m : Int)
    (left : x lo=true) (below : ∀ i, i<lo → x i=false)
    (T P : Nat) (pos : 0<P) (per : ∀ n, T≤n → evol x (n+P) m=evol x n m) :
    P ≤ span (count (fun n => evol x n m) T P) := by
  let f := fun n => evol x n m
  apply Classical.byContradiction
  intro bad
  apply Rule30FiniteMaskedJen.masked_jen left below m (T:=T+P) pos
    (fun n hn => per n (by omega))
  intro v late white
  apply Classical.byContradiction
  intro mismatch
  have bd (s r d : Nat) (hs : T ≤ s) (he : s+r+d=v) (hw : f (s+r) = false)
      (hb : ∀ a, a<r → f (s+a)=true) : r < need (d/4+1) := by
    apply Classical.byContradiction
    intro fail
    apply mismatch
    have drive : DriveEq x x (s+r+P) (s+r) m := by
      intro a
      rw [show s+r+P+a=s+r+a+P by omega, per _ (by omega)]
    have p : Pulse x (s+r) m r :=
      ⟨by omega, by rw [Nat.add_sub_cancel]; exact hb, hw⟩
    have q : Pulse x (s+r+P) m r := by
      refine ⟨by omega,?_,(per _ (by omega)).trans hw⟩
      intro a ha
      rw [show s+r+P-r+a=s+a+P by omega, per _ (by omega)]
      exact hb a ha
    have same := relay_agreement builds (relayNeed (d/4+1) r (by omega))
      (s+r+P) (s+r) m 0 drive (by intro i h h'; omega)
      (by simpa using q) (by simpa using p) d (by omega)
    rwa [show s+r+P+d=v+P by omega, he] at same
  have twoB (a : Nat) (ha : T ≤ a) (hv : a+23=v) (few : count f a 23 ≤ 1) : False := by
    apply mismatch
    rw [← hv]
    exact testSound (by decide) two (allRows x m 9 a) (allRows x m 9 (a+P))
      (fun i hi => per i (by omega)) few
  have threeB (a : Nat) (ha : T ≤ a) (hv : a+48=v) (few : count f a 48 ≤ 2) : False := by
    have eq := splitCount f a 25 23
    change count f a 48 = _ at eq
    by_cases last : count f (a+25) 23 ≤ 1
    · exact twoB (a+25) (by omega) (by omega) last
    have first := blackOfZero (f:=f) (s:=a) (n:=25) (by omega)
    have one : Covered x m 11 (a+25) (go 11 25) := reaches x m 11 25 a first
    have other : Covered x m 11 (a+25+P) (go 11 25) := by
      rw [show a+25+P=a+P+25 by omega]
      apply reaches
      intro u hu
      rw [show a+P+u=a+u+P by omega, per _ (by omega)]
      exact first u hu
    apply mismatch
    rw [show v=a+25+23 by omega]
    exact testSound (by decide) three one other (fun i hi => per i (by omega))
      (show count f (a+25) 23 ≤ 2 by omega)
  have e := segment (f:=f) white bd twoB threeB P (v+1-P) (by omega) (by omega)
  rw [countMove (f:=f) per _ (by omega)] at e
  exact bad e

theorem shortSpans : span 2 = 23 ∧ span 3 = 48 ∧ span 4 = 139 := by decide

end Ruliology.CellularAutomata.Rule30FivePairRelay
