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
followed by 011. At f = 27 this gives 59 in place of the 311 required by
Rule30SuffixFamilies.no_padding_suffix011_leftFinite. No optimality claim.

The seven input ticks force the eastern neighbor black. It stays black while
the drive is white. The next black input ends the pulse one tick later, giving a
common box of width one. The existing pulse relay and moving-wall estimates
extend agreement to s + 4j + 2 ticks. Once this reaches a period, masked Jen
rules out the word. The transfer itself does not assume a periodic drive.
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

/-- A propagation budget valid for all pairs of configurations. -/
def Budget (s j : Nat) : Prop :=
  ∀ {x y : Int → Bool} {m : Int} {t u r : Nat}, s+1 ≤ r → DriveEq x y t u m →
    Box x y t u m 1 → Pulse x t (m+1) r → Pulse y u (m+1) r →
    ∀ i, i < 1+4*j → evol x (t+i) (m+1) = evol y (u+i) (m+1)

theorem sevenBudget {s j : Nat} (h : 7*j+1 ≤ s) : Budget s j := by
  intro x y m t u r hr d b hx hy i hi
  exact relay_agreement nineBuilds (seven rfl j r (by omega)) t u m 1 d b hx hy i hi

/-- Two arbitrary configurations, the same drive at m from the chosen dates.
    No period or preexisting strip agreement beyond site m+1 is required. -/
theorem transfer {x y : Int → Bool} {m : Int} {a b s j : Nat}
    (drive : DriveEq x y a b m)
    (hx : evol x a (m+1) = true) (hy : evol y b (m+1) = true)
    (white : ∀ i, i < s → evol x (a+i) m = false)
    (budget : Budget s j) (n : Nat) (hn : n < s+4*j+2) :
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
    have step := budget (by omega : s+1 ≤ k+1) next box px py (n-(k+1)) (by omega)
    simpa only [show a+k+1+(n-(k+1))=a+n by omega,
      show b+k+1+(n-(k+1))=b+n by omega] using step

/-- At small j the first table can win, at large j the second table wins. -/
theorem tableBudget {s j : Nat} (h : 13*j+6 ≤ 2*s ∨ 82*j+62 ≤ 13*s) :
    Budget s j := by
  intro x y m t u r hr d b px py i hi
  rcases h with h | h
  · obtain ⟨v,sc⟩ := Rule30WallPotential.potential
    unfold Rule30WallPotential.Scores at sc
    exact Rule30WallPotential.agreement d b
      (Rule30WallPotential.pulseLane sc (by decide) (k:=j) px (by omega))
      (Rule30WallPotential.pulseLane sc (by decide) (k:=j) py (by omega)) i hi
  · obtain ⟨v,sc⟩ := Rule30WallPotential.Refined.potential
    exact Rule30WallPotential.agreement d b
      (Rule30WallPotential.pulseLane sc (by decide) (k:=j) px (by omega))
      (Rule30WallPotential.pulseLane sc (by decide) (k:=j) py (by omega)) i hi

theorem bestBudget {s j : Nat}
    (h : 7*j+1 ≤ s ∨ 13*j+6 ≤ 2*s ∨ 82*j+62 ≤ 13*s) : Budget s j := by
  rcases h with g | g
  · exact sevenBudget g
  · exact tableBudget g

/-- A sufficient padding, taking the better of three public relay estimates. -/
def gap (f : Nat) : Nat :=
  let j := (f+8)/4
  min (7*j+1) (min ((13*j+7)/2) ((82*j+74)/13))

theorem gap_27 : gap 27 = 55 := by decide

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

/-- A single occurrence in the periodic tail suffices. The proposed period need
    not be minimal, and the rest of the drive is unrestricted. -/
theorem excludeClock {x : Int → Bool} {lo m : Int} {T p a s j : Nat}
    (left : x lo = true) (below : ∀ i, i < lo → x i = false)
    (hp : 0 < p) (per : ∀ t, T ≤ t → evol x (t+p) m = evol x t m) (ha : T ≤ a)
    (trigger : ∀ i, i < 7 → evol x (a+i) m = (ignitionShieldWord 0).getD i false)
    (white : ∀ i, i < s → evol x (a+7+i) m = false)
    (budget : Budget s j) (span : p ≤ s+4*j+2) : False := by
  obtain ⟨b,i,hb,hi,copy,_,diff⟩ :=
    Rule30WallPotential.disagreement left below (m:=m) (T:=a+7) (t:=a+7)
      hp (fun n hn => per n (by omega)) (by omega)
  -- A drive matching from the end of the trigger also matches the trigger:
  -- move its seven earlier readings forward by whole periods first.
  have lit {k : Nat} (hk : a+7 ≤ k) (d : DriveEq x x k (a+7) m) :
      evol x k (m+1) = true := by
    have start : ∀ r, r < 7 → evol x (k-7+r) m = (ignitionShieldWord 0).getD r false := by
      intro r hr
      have mul := periodic_mul (f:=fun t => evol x t m) per 7
      refine (mul (k-7+r) (by omega)).symm.trans ?_
      rw [show k-7+r+7*p = k+(r+7*p-7) by omega, d,
        show a+7+(r+7*p-7) = a+r+7*p by omega]
      exact (mul (a+r) (by omega)).trans (trigger r hr)
    simpa only [Nat.sub_add_cancel (by omega : 7 ≤ k)] using ignition start
  have drive := Rule30WallPotential.periodDrive per (a:=b) (by omega)
  have later : DriveEq x x (b+p) (a+7) m := fun n => (drive n).trans (copy n)
  have eq := transfer drive (lit (by omega) later) (lit hb copy)
    (s:=s) (fun n hn => (later n).trans (white n hn)) budget i (by omega)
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
  simp only [gap] at hs
  refine excludeClock left below (a:=a) (s:=s) (j:=(u.length+8)/4)
    (by omega) per (Nat.le_refl _) ?_ ?_ (bestBudget (by omega)) (by omega)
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
