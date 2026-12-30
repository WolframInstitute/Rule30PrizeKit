module

public import Ruliology.CellularAutomata.Rule30PulseRelay
public import Ruliology.CellularAutomata.Rule30BorderCertificates
public import Ruliology.CellularAutomata.Rule30WallPotential
public import Ruliology.CellularAutomata.Rule30StratifiedStripCertificates
public import Ruliology.CellularAutomata.Rule30WordRotation

/-!
# Eastern agreement after a white interval

In any configuration with a leftmost black cell, no column can eventually repeat
0110000, s further zeros and an arbitrary word u when s ≥ gap u.length.
Equivalently, after rotation, gap f + 4 leading zeros suffice for any f letters
followed by 011. At f = 27 this gives 58 in place of the 311 required by
Rule30SuffixFamilies.no_padding_suffix011_leftFinite. No optimality claim.

The seven input ticks force the eastern neighbor black. Looking one tick
earlier saves a white tick at every length. Either the black pulse began
early, or the first white-black pair locks within five further ticks.
Each occurrence can take a different branch. In both cases the existing
moving-wall estimates extend agreement to s + 4j + 2 ticks. Once this
reaches a period, masked Jen rules out the word.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30IgnitionRelay
open Rule30Jen Rule30Realization Rule30PulseRelay
open Rule30BorderCertificates (ignitionShieldWord)
open Rule30StratifiedStripCertificates (constBit0_exists fApplyWord encAt_encRowAt
  encAt_fApplyWord testBit_fullSet)
open Rule30StripCertificates (fullSet)
open Rule30FiniteStrips (EventuallyWord)

private theorem first (f : Nat → Bool) (n : Nat) :
    (∀ i, i < n → f i = false) ∨
      ∃ k, k < n ∧ f k = true ∧ ∀ i, i < k → f i = false := by
  induction n with
  | zero => left; intro i h; omega
  | succ n ih =>
    rcases ih with h | ⟨k,hk,fk,h⟩
    · cases hn : f n with
      | true => exact .inr ⟨n,by omega,hn,h⟩
      | false =>
        left
        intro i hi
        by_cases he : i = n
        · rwa [he]
        · exact h i (by omega)
    · exact .inr ⟨k,by omega,fk,h⟩

private theorem high {x : Int → Bool} {m : Int} {a n : Nat} (h : evol x a (m+1) = true)
    (hw : ∀ i, i < n → evol x (a+i) m = false) :
    ∀ i, i ≤ n → evol x (a+i) (m+1) = true :=
  Rule30FiniteBlackRuns.black_stays x m a n hw h

private theorem pulseAt {x : Int → Bool} {m : Int} {a k : Nat} (h : evol x a (m+1) = true)
    (hw : ∀ i, i < k → evol x (a+i) m = false) (hb : evol x (a+k) m = true) :
    Pulse x (a+k+1) (m+1) (k+1) := by
  have stays := high h hw
  refine ⟨by omega, ?_, ?_⟩
  · intro i hi
    rw [show a+k+1-(k+1) = a by omega]
    exact stays i (by omega)
  · rw [evol, show m+1-1=m by omega]
    rw [hb, stays k (by omega)]
    rfl

open Rule30PulseRelay.EchoGeometry (wbAt_right_wall)
open Rule30WallPotential (Lane Locked east)

/-- A sufficient number of black ticks for j successive pairs. -/
def cost (j : Nat) : Nat :=
  min (7*j+2) (min ((13*j+9)/2) ((82*j+87)/13))

private theorem sevenLane {x : Int → Bool} {m : Int} {t n j : Nat}
    (pulse : Pulse x t m n) (h : 7*j+2 ≤ n) : Lane x 2 j m t := by
  induction j generalizing m t n with
  | zero => exact True.intro
  | succ j ih =>
    obtain ⟨band,next⟩ := relay nineBuilds pulse (k:=1) (by decide) (by omega)
    simp only [Int.ofNat_one, Int.mul_one, Nat.mul_one] at next
    refine ⟨?_, fun _ => pulse.2.2, ih next (by omega)⟩
    simpa only [Locked, east, Int.ofNat_zero, Int.add_zero, Int.ofNat_one,
      Int.mul_one, show m+2-1=m+1 by omega, show m+1+1=m+2 by omega] using
      band 1 (by decide) (by decide)

private theorem lane_of_cost {x : Int → Bool} {m : Int} {t n j : Nat}
    (pulse : Pulse x t m n) (h : cost j ≤ n) : Lane x 2 j m t := by
  unfold cost at h
  by_cases a : 7*j+2 ≤ n
  · exact sevenLane pulse a
  by_cases b : 13*j+8 ≤ 2*n
  · obtain ⟨v,sc⟩ := Rule30WallPotential.potential
    unfold Rule30WallPotential.Scores at sc
    exact Rule30WallPotential.pulseLane sc (by decide) pulse (by omega)
  · obtain ⟨v,sc⟩ := Rule30WallPotential.Refined.potential
    exact Rule30WallPotential.pulseLane sc (by decide) pulse (by omega)

/-- At the start of the white interval the neighbor is already black.
Either the pulse began earlier, or its first pair locks within five ticks. -/
def Ready (x : Int → Bool) (a : Nat) (m : Int) : Prop :=
  evol x a (m+1) = true ∧
  ((0 < a ∧ evol x (a-1) (m+1) = true) ∨ Locked (east x (m+1) (a+5)))

private theorem earlyLane {x : Int → Bool} {m : Int} {a k j : Nat}
    (h : Ready x a m) (pulse : Pulse x (a+k+1) (m+1) (k+1))
    (hk : 5 ≤ k) (en : cost j ≤ k+2) : Lane x 2 j (m+1) (a+k+1) := by
  have black := pulse.2.1
  rw [show a+k+1-(k+1)=a by omega] at black
  rcases h.2 with ⟨pos,prev⟩ | lock
  · apply lane_of_cost (n:=k+2) _ en
    refine ⟨by omega, ?_, pulse.2.2⟩
    rintro (_|i) hi
    · rwa [show a+k+1-(k+2)+0=a-1 by omega]
    · rw [show a+k+1-(k+2)+(i+1)=a+i by omega]
      exact black i (by omega)
  · cases j with
    | zero => exact True.intro
    | succ j =>
      -- The first pair stays locked up to the outgoing white tick.
      -- Its black cell then carries the wall two more ticks, giving k-2 in all.
      have band := Rule30WallPotential.keep lock (n:=k-4)
        (fun u hu => by rw [Nat.add_assoc]; exact black _ (by omega))
      have last := band (k-4) (by omega)
      rw [show a+5+(k-4)=a+k+1 by omega] at last
      obtain ⟨tail,stop⟩ := wbAt_right_wall 1 _ _ pulse.2.2 (Rule30WallPotential.single last)
      simp only [Nat.mul_one, Int.ofNat_one, Int.mul_one] at tail stop
      refine ⟨last, fun _ => pulse.2.2, lane_of_cost (n:=k-2) ⟨by omega, ?_, stop⟩ ?_⟩
      · intro i hi
        by_cases before : i ≤ k-4
        · rw [show a+k+1+2-(k-2)+i=a+5+i by omega]
          simpa only [Int.ofNat_one, Int.mul_one] using
            (Rule30WallPotential.single (band i before) 1 (by decide) (by decide)).2
        · rw [show a+k+1+2-(k-2)+i=a+k+1+(i-(k-4)) by omega]
          exact tail _ (by omega)
      · unfold cost at en ⊢
        omega

/-- Two arbitrary configurations, the same drive at m from the chosen dates.
    A black neighbor suffices at the ordinary cost. At one tick less,
    each configuration can meet either branch of Ready independently. -/
theorem transfer {x y : Int → Bool} {m : Int} {a b s j : Nat}
    (drive : DriveEq x y a b m)
    (hx : evol x a (m+1) = true) (hy : evol y b (m+1) = true)
    (white : ∀ i, i < s → evol x (a+i) m = false)
    (budget : cost j ≤ s+1 ∨ (5 ≤ s ∧ cost j ≤ s+2 ∧ Ready x a m ∧ Ready y b m))
    (n : Nat) (hn : n < s+4*j+2) :
    evol x (a+n) (m+1) = evol y (b+n) (m+1) := by
  rcases first (fun i => evol x (a+i) m) n with all | ⟨k,hk,hb,hw⟩
  · have right : ∀ i, i < n → evol y (b+i) m = false :=
      fun i hi => (drive i).symm.trans (all i hi)
    exact (high hx all n (by omega)).trans (high hy right n (by omega)).symm
  · have sk : s ≤ k := by
      apply Classical.byContradiction
      intro bad
      exact Bool.noConfusion ((white k (by omega)).symm.trans hb)
    have px := pulseAt hx hw hb
    have py := pulseAt hy (k:=k) (fun i hi => (drive i).symm.trans (hw i hi))
      ((drive k).symm.trans hb)
    have next : DriveEq x y (a+k+1) (b+k+1) m := by
      intro i
      simpa only [Nat.add_assoc] using drive (k+1+i)
    have box : Box x y (a+k+1) (b+k+1) m 1 := by
      intro p lo hi
      have hp : p=m+1 := by omega
      subst p
      exact px.2.2.trans py.2.2.symm
    have lanes : Lane x 2 j (m+1) (a+k+1) ∧ Lane y 2 j (m+1) (b+k+1) := by
      rcases budget with h | ⟨hs,en,rx,ry⟩
      · exact ⟨lane_of_cost px (by omega), lane_of_cost py (by omega)⟩
      · exact ⟨earlyLane rx px (by omega) (by omega), earlyLane ry py (by omega) (by omega)⟩
    have step := Rule30WallPotential.agreement next box lanes.1 lanes.2 (n-(k+1)) (by omega)
    simpa only [show a+k+1+(n-(k+1))=a+n by omega,
      show b+k+1+(n-(k+1))=b+n by omega] using step

/-- Sufficient extra zeros beyond the trigger, for every filler length. -/
def gap (f : Nat) : Nat := cost ((f+8)/4) - 2

/-- Compared with starting a fresh pulse just after the trigger,
one fewer white tick suffices for every filler length. -/
theorem gap_succ (f : Nat) :
    let j := (f+8)/4
    gap f + 1 = min (7*j+1) (min ((13*j+7)/2) ((82*j+74)/13)) := by
  simp only [gap, cost]
  omega

theorem gap_27 : gap 27 = 54 := by decide

private theorem forced {x : Int → Bool} {m : Int} {t : Nat} (w : List Bool)
    (h : ∀ i, i < w.length → evol x (t+i) m = w.getD i false)
    (hc : Rule30StratifiedStripCertificates.constBit0 8 (fApplyWord 8 w (fullSet 8)) = true)
    (h1 : (fApplyWord 8 w (fullSet 8)).testBit 1 = true) :
    evol x (t+w.length) (m+1) = true := by
  have he := encAt_encRowAt x 8 t m
  obtain ⟨r,hr,br⟩ := encAt_fApplyWord w t _ (fullSet 8) he
    ((testBit_fullSet _ _).trans (decide_eq_true he.1)) h
  obtain ⟨b,hb⟩ := constBit0_exists 8 _ hc
  have one : true = b := hb 1 (by decide) h1
  simpa only [Int.ofNat_zero, Int.add_zero] using
    (hr.2 0 (by decide)).symm.trans ((hb r hr.1 br).trans one.symm)

/-- Seven ticks in any column force its eastern neighbor black.
    The width-eight image starts with all 256 strips and permits both
    exterior bits at every update. Strip 1 witnesses the common low bit. -/
theorem ignition {x : Int → Bool} {m : Int} {t : Nat}
    (h : ∀ i, i < 7 → evol x (t+i) m = (ignitionShieldWord 0).getD i false) :
    evol x (t+7) (m+1) = true := by
  have len : (ignitionShieldWord 0).length = 7 := rfl
  have z := forced (x:=x) (m:=m) (t:=t) (ignitionShieldWord 0)
    (fun i hi => h i (len ▸ hi)) (by decide +kernel) (by decide +kernel)
  rwa [len] at z

open Rule30StratifiedStripCertificates (evenMask testBit_bm fIterN encAt_fIterN)

/-- If the eastern neighbor is still white on the last tick of the
trigger, the next pair is already white-black five ticks after it. -/
private theorem earlyPair {x : Int → Bool} {m : Int} {t : Nat}
    (h : ∀ i, i < 7 → evol x (t+i) m = (ignitionShieldWord 0).getD i false)
    (w : ∀ i, i < 5 → evol x (t+7+i) m = false)
    (low : evol x (t+6) (m+1) = false) : Locked (east x (m+1) (t+7+5)) := by
  let u := [false,true,true,false,false,false]
  let S := fApplyWord 6 u (fullSet 6) &&& evenMask 6
  have he := encAt_encRowAt x 6 t m
  obtain ⟨r,hr,br⟩ := encAt_fApplyWord u t _ (fullSet 6) he
    ((testBit_fullSet _ _).trans (decide_eq_true he.1)) (by
      intro i hi
      rw [h i (by change i < 6 at hi; omega)]
      change i < 6 at hi
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 => rfl
      | _+6 => omega)
  have len : u.length = 6 := rfl
  rw [len] at hr
  have zero : r.testBit 0 = false := by
    exact (hr.2 0 (by decide)).trans (by rw [Int.ofNat_zero, Int.add_zero]; exact low)
  have mem : S.testBit r = true := by
    simp only [S, Nat.testBit_and, evenMask, Nat.testBit_xor, testBit_bm, testBit_fullSet,
      decide_eq_true hr.1, br, zero]
    rfl
  obtain ⟨q,hq,bq⟩ := encAt_fIterN false 6 (t+6) r S hr mem (by
    rintro (_|i) hi
    · exact h 6 (by decide)
    · rw [show t+6+(i+1)=t+7+i by omega]
      exact w i (by omega))
  have check : ∀ z : Fin 64, (fIterN 6 false 6 S).testBit z.val = true →
      z.val.testBit 1 = false ∧ z.val.testBit 2 = true := by decide +kernel
  obtain ⟨one,two⟩ := check ⟨q,hq.1⟩ bq
  unfold Locked east
  rw [show t+7+5=t+6+6 by omega, Int.ofNat_zero, Int.add_zero, Int.ofNat_one,
    show m+1+1+1=m+1+(↑(2:Nat):Int) by omega]
  exact ⟨(hq.2 1 (by decide)).symm.trans one, (hq.2 2 (by decide)).symm.trans two⟩

theorem ready_after_trigger {x : Int → Bool} {m : Int} {t : Nat}
    (h : ∀ i, i < 7 → evol x (t+i) m = (ignitionShieldWord 0).getD i false)
    (w : ∀ i, i < 5 → evol x (t+7+i) m = false) : Ready x (t+7) m := by
  refine ⟨ignition h, ?_⟩
  cases e : evol x (t+6) (m+1) with
  | true => exact .inl ⟨by omega,e⟩
  | false => exact .inr (earlyPair h w e)

/-- A single occurrence in the periodic tail suffices. The proposed period need
    not be minimal, and the rest of the drive is unrestricted. -/
theorem excludeClock {x : Int → Bool} {lo m : Int} {T p a s j : Nat}
    (left : x lo = true) (below : ∀ i, i < lo → x i = false)
    (hp : 0 < p) (per : ∀ t, T ≤ t → evol x (t+p) m = evol x t m) (ha : T ≤ a)
    (trigger : ∀ i, i < 7 → evol x (a+i) m = (ignitionShieldWord 0).getD i false)
    (white : ∀ i, i < s → evol x (a+7+i) m = false)
    (hs : 5 ≤ s) (budget : cost j ≤ s+2) (span : p ≤ s+4*j+2) : False := by
  obtain ⟨b,i,hb,hi,copy,_,diff⟩ :=
    Rule30WallPotential.disagreement left below (m:=m) (T:=a+7) (t:=a+7)
      hp (fun n hn => per n (by omega)) (by omega)
  -- A drive matching from the end of the trigger also matches the trigger:
  -- move its seven earlier readings forward by whole periods first.
  have lit {k : Nat} (hk : a+7 ≤ k) (d : DriveEq x x k (a+7) m) :
      Ready x k m := by
    have start : ∀ r, r < 7 → evol x (k-7+r) m = (ignitionShieldWord 0).getD r false := by
      intro r hr
      have mul := periodic_mul (f:=fun t => evol x t m) per 7
      refine (mul (k-7+r) (by omega)).symm.trans ?_
      rw [show k-7+r+7*p = k+(r+7*p-7) by omega, d,
        show a+7+(r+7*p-7) = a+r+7*p by omega]
      exact (mul (a+r) (by omega)).trans (trigger r hr)
    simpa only [Nat.sub_add_cancel (by omega : 7 ≤ k)] using
      ready_after_trigger start (by
        intro i hi
        rw [Nat.sub_add_cancel (by omega : 7 ≤ k), d]
        exact white i (by omega))
  have drive := Rule30WallPotential.periodDrive per (a:=b) (by omega)
  have later : DriveEq x x (b+p) (a+7) m := fun n => (drive n).trans (copy n)
  have rx := lit (by omega) later
  have ry := lit hb copy
  have eq := transfer (s:=s) (j:=j) drive rx.1 ry.1
    (fun n hn => (later n).trans (white n hn)) (.inr ⟨hs,budget,rx,ry⟩) i (by omega)
  apply diff
  rwa [show b+p+i=b+i+p by omega] at eq

/-- For arbitrary free length, at every column of every configuration with
    a leftmost black cell, irrespective of the onset of the repeating word. -/
theorem no_eventual_word {x : Int → Bool} {lo : Int}
    (left : x lo = true) (below : ∀ i, i < lo → x i = false)
    (m : Int) (u : List Bool) (s : Nat) (hs : gap u.length ≤ s) :
    ¬ EventuallyWord x m (ignitionShieldWord 0 ++ List.replicate s false ++ u) := by
  rintro ⟨a,h⟩
  let w := ignitionShieldWord 0 ++ List.replicate s false ++ u
  have h7 : (ignitionShieldWord 0).length = 7 := rfl
  have len : w.length = 7+s+u.length := by
    simp only [w, List.length_append, List.length_replicate, h7]
  have read (i : Nat) (hi : i < w.length) : evol x (a+i) m = w.getD i false := by
    rw [h _ (by omega), Nat.add_sub_cancel_left, Nat.mod_eq_of_lt hi]
  have per (t : Nat) (ht : a ≤ t) : evol x (t+w.length) m = evol x t m := by
    rw [h _ (by omega), h t ht,
      show t+w.length-a = t-a+w.length by omega, Nat.add_mod_right]
  simp only [gap, cost] at hs
  refine excludeClock left below (a:=a) (s:=s) (j:=(u.length+8)/4)
    (by omega) per (Nat.le_refl _) ?_ ?_ (by omega) (by unfold cost; omega) (by omega)
  · intro i hi
    rw [read i (by omega)]
    simp only [w, List.getD_eq_getElem?_getD, List.getElem?_append_left
      (show i < (ignitionShieldWord 0 ++ List.replicate s false).length by
        rw [List.length_append, h7]; omega), List.getElem?_append_left (show i <
        (ignitionShieldWord 0).length by omega)]
  · intro i hi
    rw [Nat.add_assoc, read (7+i) (by omega)]
    unfold w
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left
      (by rw [List.length_append, List.length_replicate, h7]; omega),
      List.getElem?_append_right (by omega), h7, List.getElem?_replicate_of_lt (by omega)]
    rfl

/-- Rotated form for direct comparison with the suffix 011 bound.
    Here r counts all leading zeros, including the four from the trigger. -/
theorem no_padding_suffix011 {x : Int → Bool} {lo : Int}
    (left : x lo = true) (below : ∀ i, i < lo → x i = false)
    (m : Int) (u : List Bool) (r : Nat) (hr : gap u.length + 4 ≤ r) :
    ¬ EventuallyWord x m (List.replicate r false ++ (u ++ [false,true,true])) := by
  intro h
  rw [← List.append_assoc] at h
  have rot := Rule30WordRotation.eventuallyWord_swap
    (by simp only [List.length_append, List.length_replicate]; omega) h
  have pad : List.replicate r false =
      [false,false,false,false] ++ List.replicate (r-4) false := by
    conv => lhs; arg 1; rw [show r = (r-4)+4 by omega]
    rfl
  rw [pad, ← List.append_assoc, ← List.append_assoc] at rot
  exact no_eventual_word left below m u (r-4) (by omega) rot

/-- The single-cell center as a special case. -/
theorem no_word (u : List Bool) (s : Nat) (hs : gap u.length ≤ s) :
    ¬ EventuallyWord seed 0 (ignitionShieldWord 0 ++ List.replicate s false ++ u) :=
  no_eventual_word (lo:=0) (by rfl) (fun i hi => by simp [seed, show i ≠ 0 by omega]) 0 u s hs

end Ruliology.CellularAutomata.Rule30IgnitionRelay
