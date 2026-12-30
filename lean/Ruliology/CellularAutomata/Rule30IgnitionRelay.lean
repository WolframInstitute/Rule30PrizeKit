module

public import Ruliology.CellularAutomata.Rule30PulseRelay
public import Ruliology.CellularAutomata.Rule30BorderCertificates
public import Ruliology.CellularAutomata.Rule30MaskedJen
public import Ruliology.CellularAutomata.Rule30WallPotential
public import Ruliology.CellularAutomata.Rule30StratifiedStripCertificates
public import Ruliology.CellularAutomata.Rule30WordRotation

/-!
# A shorter white gap after the two-black ignition

For the single-cell center, exclude an eventual period consisting of 0110000,
s further zeros and any f letters, as soon as s reaches gap f. This gives
55 extra whites for f = 27. The comparison is to the center part of
Rule30LinearShieldMixtures.linear_ignition_white_arbitrary_block_transfer_and_exclusion.

Rule30BorderCertificates supplies the black reading at site +1 after the prefix.
It persists through the white ticks. The first later black center ends a pulse
at +1 one tick later, giving equality on a box of width one. Apply the public
Rule30PulseRelay or Rule30WallPotential estimates starting there, and use
Rule30MaskedJen once agreement covers the period.

For seven free letters, a second visit lowers the sufficient gap from 22 to 19.
Use the existing parametric strip checker at width ten, with all sets computed
from the rule. This case applies in every column with a leftmost black cell in
the initial row. No optimality claim.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30IgnitionRelay
open Rule30Jen Rule30Prize Rule30Realization Rule30PulseRelay
open Rule30BorderCertificates (ignitionShieldWord two_black_ignition_infinite_shield)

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

private theorem high {x : Int → Bool} {a n : Nat} (h : evol x a 1 = true)
    (hw : ∀ i, i < n → evol x (a+i) 0 = false) :
    ∀ i, i ≤ n → evol x (a+i) 1 = true :=
  Rule30FiniteBlackRuns.black_stays x 0 a n hw h

private theorem pulseAt {x : Int → Bool} {a k : Nat} (h : evol x a 1 = true)
    (hw : ∀ i, i < k → evol x (a+i) 0 = false) (hb : evol x (a+k) 0 = true) :
    Pulse x (a+k+1) 1 (k+1) := by
  have stays := high h hw
  refine ⟨by omega, ?_, ?_⟩
  · intro i hi
    rw [show a+k+1-(k+1) = a by omega]
    exact stays i (by omega)
  · change Rule30Jen.rule (evol x (a+k) 0) (evol x (a+k) 1) (evol x (a+k) 2) = false
    rw [hb, stays k (by omega)]
    rfl

/-- A propagation budget valid for all pairs of configurations. -/
def Budget (s j : Nat) : Prop :=
  ∀ {x y : Int → Bool} {t u r : Nat}, s+1 ≤ r → DriveEq x y t u 0 →
    Box x y t u 0 1 → Pulse x t 1 r → Pulse y u 1 r →
    ∀ i, i < 1+4*j → evol x (t+i) 1 = evol y (u+i) 1

theorem sevenBudget {s j : Nat} (h : 7*j+1 ≤ s) : Budget s j := by
  intro x y t u r hr d b hx hy i hi
  exact relay_agreement nineBuilds (seven rfl j r (by omega)) t u 0 1 d b hx hy i hi

/-- Two arbitrary configurations, the same center drive from the chosen dates.
    No period or preexisting strip agreement beyond site +1 is required. -/
theorem transfer {x y : Int → Bool} {a b s j : Nat}
    (drive : DriveEq x y a b 0)
    (hx : evol x a 1 = true) (hy : evol y b 1 = true)
    (white : ∀ i, i < s → evol x (a+i) 0 = false)
    (budget : Budget s j) (n : Nat) (hn : n < s+4*j+2) :
    evol x (a+n) 1 = evol y (b+n) 1 := by
  rcases first (fun i => evol x (a+i) 0) n with all | ⟨k,hk,hb,hw⟩
  · have right : ∀ i, i < n → evol y (b+i) 0 = false :=
      fun i hi => (drive i).symm.trans (all i hi)
    exact (high hx all n (by omega)).trans (high hy right n (by omega)).symm
  · have sk : s ≤ k := by
      apply Classical.byContradiction
      intro bad
      exact Bool.noConfusion ((white k (by omega)).symm.trans hb)
    have px := pulseAt hx hw hb
    have py := pulseAt hy (k:=k) (fun i hi => (drive i).symm.trans (hw i hi))
      ((drive k).symm.trans hb)
    have next : DriveEq x y (a+k+1) (b+k+1) 0 := by
      intro i
      simpa only [Nat.add_assoc] using drive (k+1+i)
    have box : Box x y (a+k+1) (b+k+1) 0 1 := by
      intro p lo hi
      have hp : p=1 := by omega
      subst p
      exact px.2.2.trans py.2.2.symm
    have step := budget (by omega : s+1 ≤ k+1) next box px py (n-(k+1)) (by omega)
    simpa only [show a+k+1+(n-(k+1))=a+n by omega,
      show b+k+1+(n-(k+1))=b+n by omega] using step

/-- An occurrence of 0110000 followed by s further zeros in the true center. -/
def Entry (a s : Nat) : Prop :=
  (∀ i, i < 7 → cell (a+i) 0 = (ignitionShieldWord 0).getD i false) ∧
  (∀ i, i < s → cell (a+7+i) 0 = false)

private theorem lit {a s : Nat} (h : Entry a s) : evol seed (a+7) 1 = true := by
  rw [evol_seed]
  exact congrArg (fun xs => xs.headD false)
    (two_black_ignition_infinite_shield 0 a 0 h.1)

/-- Any lag p allowed by the actual center locks a full interval at +1.
    The period may exceed the interval. The rest of the center is unrestricted. -/
theorem whiteClock {T p a s j : Nat}
    (per : ∀ t, T ≤ t → cell (t+p) 0 = cell t 0) (late : T ≤ a)
    (h : Entry a s) (budget : Budget s j)
    (n : Nat) (hn : n < s+4*j+2) :
    cell (a+7+n+p) 1 = cell (a+7+n) 1 := by
  have later : Entry (a+p) s := by
    constructor
    · intro i hi
      rw [show a+p+i=a+i+p by omega, per (a+i) (by omega)]
      exact h.1 i hi
    · intro i hi
      rw [show a+p+7+i=a+7+i+p by omega, per (a+7+i) (by omega)]
      exact h.2 i hi
  have d : DriveEq seed seed (a+7) (a+p+7) 0 := by
    intro i
    rw [evol_seed, evol_seed, show a+p+7+i=a+7+i+p by omega, per _ (by omega)]
  have z := transfer d (lit h) (lit later)
    (s:=s) (fun i hi => (evol_seed _ _).trans (h.2 i hi)) budget n hn
  rw [evol_seed,evol_seed,show a+p+7+n=a+7+n+p by omega] at z
  exact z.symm

theorem shifted {T p a s : Nat}
    (per : ∀ r, T ≤ r → cell (r+p) 0 = cell r 0)
    (ha : T ≤ a) (h : Entry a s) (q : Nat) : Entry (a+q*p) s := by
  induction q with
  | zero => simpa
  | succ q ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    constructor
    · intro i hi
      rw [show a+q*p+p+i=a+q*p+i+p by omega, per _ (by omega)]
      exact ih.1 i hi
    · intro i hi
      rw [show a+q*p+p+7+i=a+q*p+7+i+p by omega, per _ (by omega)]
      exact ih.2 i hi


/-- A single interval suffices if it reaches every position. -/
theorem excluded {T p a s j : Nat} (hp : 0 < p)
    (per : ∀ r, T ≤ r → cell (r+p) 0 = cell r 0)
    (ha : T ≤ a) (h : Entry a s) (budget : Budget s j)
    (span : p ≤ s+4*j+2) : False := by
  apply Rule30MaskedJen.masked_jen_center hp per (a+7)
  intro t ht _
  let q := (t-(a+7))/p
  have euclid : (t-(a+7))%p + q*p = t-(a+7) := by
    dsimp [q]
    rw [Nat.mul_comm]
    exact Nat.mod_add_div _ _
  have rem := Nat.mod_lt (t-(a+7)) hp
  have z := whiteClock per (a:=a+q*p) (by omega) (shifted per ha h q)
    budget ((t-(a+7))%p) (by omega)
  rwa [show a+q*p+7+(t-(a+7))%p=t by omega] at z

/-- At small j the first table can win, at large j the second table wins. -/
theorem tableBudget {s j : Nat} (h : 13*j+6 ≤ 2*s ∨ 82*j+62 ≤ 13*s) :
    Budget s j := by
  intro x y t u r hr d b px py i hi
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

theorem excludeClock {T p a s j : Nat} (hp : 0 < p)
    (per : ∀ r, T ≤ r → cell (r+p) 0 = cell r 0)
    (ha : T ≤ a) (h : Entry a s)
    (enough : 7*j+1 ≤ s ∨ 13*j+6 ≤ 2*s ∨ 82*j+62 ≤ 13*s)
    (span : p ≤ s+4*j+2) : False :=
  excluded hp per ha h (bestBudget enough) span

/-- A sufficient padding, taking the better of three public relay estimates. -/
def gap (f : Nat) : Nat :=
  let j := (f+8)/4
  min (7*j+1) (min ((13*j+7)/2) ((82*j+74)/13))

/-- The letters after the white stretch are completely unrestricted. -/
theorem no_filler_period {T a s f : Nat} (hs : gap f ≤ s) (ha : T ≤ a) (h : Entry a s) :
    ¬ ∀ r, T ≤ r → center (r+(7+s+f)) = center r := by
  intro per
  simp only [gap] at hs
  exact excludeClock (p:=7+s+f) (j:=(f+8)/4) (by omega) per ha h (by omega) (by omega)

theorem gap_27 : gap 27 = 55 := by decide

theorem excluded89 {T a : Nat} (ha : T ≤ a) (h : Entry a 55) :
    ¬ ∀ r, T ≤ r → center (r+89) = center r := by
  have target := no_filler_period (f:=27) (by decide) ha h
  simpa only [show 7+55+27=89 by decide] using target

/-- The identical trigger and arbitrary list of filler bits as in the public single-block
    comparison. The result is the center exclusion only. -/
theorem no_word (u : List Bool) (s : Nat) (hs : gap u.length ≤ s)
    (T a : Nat) (ha : T ≤ a)
    (hw : ∀ i, i < 7+s+u.length → center (a+i) =
      ((ignitionShieldWord 0 ++ List.replicate s false) ++ u).getD i false) :
    ¬ ∀ t, T ≤ t → center (t+(7+s+u.length)) = center t := by
  have h7 : (ignitionShieldWord 0).length = 7 := rfl
  apply no_filler_period hs ha
  constructor
  · intro i hi
    change center _ = _
    rw [hw i (by omega),List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp only [List.length_append, List.length_replicate,h7]; omega),
      List.getElem?_append_left (by omega)]
  · intro i hi
    change center _ = _
    rw [Nat.add_assoc,hw (7+i) (by omega),List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp only [List.length_append, List.length_replicate,h7]; omega),
      List.getElem?_append_right (by omega),h7,List.getElem?_replicate_of_lt (by omega)]
    rfl

open Rule30StratifiedStripCertificates
open Rule30StripCertificates (fullSet)

/- For seven free letters, use the same filler on two visits. Rotate the
   period to lead with the s zeros. After one trigger, V contains the strips
   at the next filler. When V does not yet decide the white readings, one
   more trip suffices for the smaller set obtained with two more zeros.
   The check includes entry, closure for all longer gaps and return. -/
private def sevenCert (u : List Bool) : FParamCert :=
  let trigger := ignitionShieldWord 0
  let w := u ++ trigger
  let W := fApplyWord 10 trigger (fullSet 10)
  let V := fIterN 10 false 19 W
  let direct := checkWordConst 10 w V
  ⟨false, 19, w, 10, if direct then [fullSet 10] else [fullSet 10, V],
    if direct then V else fIterN 10 false 2 V⟩

-- Split by three leading letters to limit peak memory during kernel replay.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem byPrefix (a b c : Bool) :
    (allLists 4).all (fun u => (sevenCert (a :: b :: c :: u)).check) = true := by
  cases a <;> cases b <;> cases c <;> decide +kernel

private theorem allSeven (u : List Bool) (hu : u.length = 7) :
    (sevenCert u).check = true := by
  match u with
  | a :: b :: c :: v =>
    have hv : v.length = 4 := by simpa using hu
    exact List.all_eq_true.mp (byPrefix a b c) v (hv ▸ mem_allLists v)
  | [] | [_] | [_, _] => simp at hu

/-- At seven free letters the two-visit calculation lowers the sufficient
    gap from 22 to 19, for any column of a configuration with a leftmost black cell. -/
theorem seven_leftmost {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int)
    (u : List Bool) (hu : u.length = 7) (s : Nat) (hs : 19 ≤ s) :
    ¬ Rule30FiniteStrips.EventuallyWord x i
      (ignitionShieldWord 0 ++ List.replicate s false ++ u) := by
  have cert := allSeven u hu
  intro h
  rw [List.append_assoc] at h
  have pos : 0 < (ignitionShieldWord 0 ++ (List.replicate s false ++ u)).length := by
    simp only [List.length_append, List.length_replicate]
    omega
  have hrot := Rule30WordRotation.eventuallyWord_swap pos h
  rw [List.append_assoc] at hrot
  exact not_eventually_fParam_leftmost hlo hzero i (sevenCert u) cert s hs hrot

/-- Combine the unrestricted-length transfer with the sharper seven-letter case. -/
theorem no_eventual_word (u : List Bool) (s : Nat)
    (hs : (if u.length = 7 then 19 else gap u.length) ≤ s) :
    ¬ Rule30FiniteStrips.EventuallyWord seed 0
      (ignitionShieldWord 0 ++ List.replicate s false ++ u) := by
  split at hs
  · rename_i hu
    exact seven_leftmost (lo := 0) (by rfl)
      (fun p hp => by simp [seed, show p ≠ 0 by omega]) 0 u hu s hs
  · rintro ⟨a,ha⟩
    have len : (ignitionShieldWord 0 ++ List.replicate s false ++ u).length =
        7+s+u.length := by
      rw [List.length_append, List.length_append, List.length_replicate]
      rfl
    apply no_word u s hs a a (by omega)
    · intro i hi
      change cell (a+i) 0 = _
      rw [← evol_seed, ha _ (by omega), len, Nat.add_sub_cancel_left,
        Nat.mod_eq_of_lt hi]
    · intro t ht
      change cell (t+(7+s+u.length)) 0 = cell t 0
      rw [← evol_seed, ← evol_seed, ha _ (by omega), ha t ht, len,
        show t+(7+s+u.length)-a = t-a+(7+s+u.length) by omega, Nat.add_mod_right]

#print axioms first
#print axioms high
#print axioms pulseAt
#print axioms Budget
#print axioms sevenBudget
#print axioms transfer
#print axioms Entry
#print axioms lit
#print axioms whiteClock
#print axioms shifted
#print axioms excluded
#print axioms tableBudget
#print axioms bestBudget
#print axioms excludeClock
#print axioms gap
#print axioms no_filler_period
#print axioms gap_27
#print axioms excluded89
#print axioms no_word
#print axioms sevenCert
#print axioms byPrefix
#print axioms allSeven
#print axioms seven_leftmost
#print axioms no_eventual_word
end Ruliology.CellularAutomata.Rule30IgnitionRelay
