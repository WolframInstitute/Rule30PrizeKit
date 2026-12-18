module

public import Ruliology.CellularAutomata.Rule30WesternPhaseReturns

/-!
# Two center phases with the same infinite strict west

The clock 001010101 admits phases 0 and 4 above one fixed western
half. The two eastern prefixes have widths 127 and 52. Every pair of
continuations works. The windows are in separate full-line histories.

The short strip is a wall of 233 states in 18 phases. Its response is
011110111. Prepending 74 cells of a spatially 135-periodic orbit and a
copy of the clock gives the long strip with response 101110111.
The short response from phase 4 equals the long response from phase 0.
At site −1 the center and OR readings of the two translated films
therefore coincide. The prefix theorem for western references recovers
every remaining western cell.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WesternPhaseAmbiguity

open Rule30Realization Rule30WesternReferences
open Rule30CoincidentForks (IsR30)
open Rule30PeriodThreeCoupledEntry (evol_left evol_add)
open Rule30FiniteClockCertificate (pat)
open Rule30FiniteStrips (Enc enc_step encRow enc_encRow)
open Rule30StripCertificates (stripStep allBelow allBelow_spec)

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

/-- The clock 001010101, with time zero in the low bit. -/
def clock (t : Nat) : Bool := pat 9 0x154 t

private def response (framed : Bool) (t : Nat) : Bool :=
  pat 9 (if framed then 0x1dd else 0x1de) t

private def width (framed : Bool) : Nat := if framed then 127 else 52
private def offset (framed : Bool) : Nat := if framed then 0 else 4

/- The low 47 bits of the wall are fixed in each phase. Bit v of
   ends selects the five-bit ending v. The extra 75 sites of frame
   occupy the low bits of the longer strip, nearest the center. -/

private def core : Nat → Nat
  | 0 => 0x55b541a97d5c
  | 1 => 0x549562af0546
  | 2 => 0x57f536a18d6b
  | 3 => 0x5015d2b2d528
  | 4 => 0x58345e9e55ec
  | 5 => 0x4c56c2e3d427
  | 6 => 0x76d266345679
  | 7 => 0x125fbb56d38e
  | 8 => 0x3fc089525cd3
  | 9 => 0x61df5fc75c
  | 10 => 0x40b241406946
  | 11 => 0x619fe360af6b
  | 12 => 0x32e03531a128
  | 13 => 0x1e3055dab3ec
  | 14 => 0x6358d44a9c27
  | 15 => 0x354d56fae679
  | 16 => 0x5575520a3b8e
  | 17 => 0x55155f1b48d3
  | _ => 0

private def ends : Nat → Nat
  | 0 => 0xe7d7e5d6
  | 1 => 0xe7d5e555
  | 2 => 0xe6d7e457
  | 3 => 0xc6d7c457
  | 4 => 0xc6c7c447
  | 5 => 0x46474447
  | 6 => 0x46464446
  | 7 => 0x44444444
  | 8 => 0x88880888
  | 9 => 0x22220222
  | 10 => 0xa828a028
  | 11 => 0x10111111
  | 12 => 0xa282a082
  | 13 => 0xa2a822a
  | 14 => 0xa82aa22a
  | 15 => 0x54155115
  | 16 => 0xd1c958c9
  | 17 => 0x17972597
  | _ => 0

private def frame : Nat → Nat
  | 0 => 0x1b60e280837f7c49907
  | 1 => 0x293136c1c50106fef89
  | 2 => 0x6fdbd2626d838a020df
  | 3 => 0x20485fb7a4c4db07140
  | 4 => 0x70fcc090bf6f4989b60
  | 5 => 0x190761f981217ede931
  | 6 => 0x6f89320ec3f30242fdb
  | 7 => 0x20dfdf12641d87e6048
  | 8 => 0x714041bfbe24c83b0fc
  | _ => 0

private def word (f : Bool) (i v : Nat) : Nat :=
  let w := core i ||| (v <<< 47)
  if f then frame (i % 9) ||| (w <<< 75) else w

private def edge (f : Bool) (i v : Nat) (z : Bool) : Bool :=
  let r := stripStep (width f) (clock i) z (word f i v)
  let u := r >>> (width f - 5)
  let j := (i+1) % 18
  decide (u < 32 ∧ (ends j).testBit u = true ∧ r = word f j u)

private def checkAt (f : Bool) (i v : Nat) : Bool :=
  if (ends i).testBit v then
    decide (xor (clock (i+1)) (clock i || (word f i v).testBit 0) = response f i ∧
      (response f i || clock i) = response f i ∧
      edge f i v false = true ∧ edge f i v true = true)
  else true

private def check (f : Bool) : Bool :=
  allBelow (fun i => allBelow (checkAt f i) 32) 18

private theorem wall_ok : check false = true := by decide +kernel
private theorem frame_ok : check true = true := by decide +kernel

private theorem local_ok (f : Bool) {i v : Nat} (hi : i < 18) (hv : v < 32)
    (h : (ends i).testBit v = true) :
    xor (clock (i+1)) (clock i || (word f i v).testBit 0) = response f i ∧
    (response f i || clock i) = response f i ∧
    ∀ z : Bool, ∃ u : Nat, u < 32 ∧ (ends ((i+1)%18)).testBit u = true ∧
      stripStep (width f) (clock i) z (word f i v) = word f ((i+1)%18) u := by
  have ok : check f = true := by
    cases f
    · exact wall_ok
    · exact frame_ok
  unfold check at ok
  have row : allBelow (checkAt f i) 32 = true := allBelow_spec ok i hi
  have hit : checkAt f i v = true := allBelow_spec row v hv
  unfold checkAt at hit
  rw [ite_eq_left h] at hit
  obtain ⟨ha, hb, h0, h1⟩ := of_decide_eq_true hit
  refine ⟨ha, hb, ?_⟩
  intro z
  have he : edge f i v z = true := by
    cases z
    · exact h0
    · exact h1
  unfold edge at he
  refine ⟨(stripStep (width f) (clock i) z (word f i v)) >>> (width f - 5), ?_⟩
  exact of_decide_eq_true he

private def phase (f : Bool) (t : Nat) : Nat := (offset f + t) % 18
private def tag (f : Bool) : Nat := if f then 1 else 0

/-- Low bit first, this is the 127-site eastern prefix for phase zero. -/
def eastA : Nat := 0x6adaa0d4beae1b60e280837f7c49907

/-- Low bit first, this is the 52-site eastern prefix for phase four. -/
def eastB : Nat := 0x58345e9e55ec

private def initial (f : Bool) : Nat := if f then eastA else eastB

private theorem initial_ok (f : Bool) :
    tag f < 32 ∧ (ends (phase f 0)).testBit (tag f) = true ∧
    initial f < 2 ^ width f ∧ initial f = word f (phase f 0) (tag f) := by
  cases f <;> decide +kernel

private theorem phase_step (f : Bool) (t : Nat) :
    phase f (t+1) = (phase f t + 1) % 18 := by
  simp only [phase, Nat.mod_add_mod, Nat.add_assoc]

private theorem clock_phase (f : Bool) (t : Nat) :
    clock (offset f + t) = clock (phase f t) := by
  unfold clock pat phase
  rw [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 18)]

private theorem clock_next (f : Bool) (t : Nat) :
    clock (offset f + (t+1)) = clock (phase f t + 1) := by
  rw [clock_phase f (t+1), phase_step]
  unfold clock pat
  rw [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 18)]

private theorem alignment (f : Bool) (t : Nat) :
    response f (phase f t) = response true t := by
  have tab : allBelow (fun j => decide (response f (phase f j) = response true j)) 9 = true := by
    cases f <;> decide +kernel
  have hit : decide (response f (phase f (t%9)) = response true (t%9)) = true :=
    allBelow_spec tab (t%9) (Nat.mod_lt _ (by decide))
  have eq : response f (phase f (t%9)) = response true (t%9) := of_decide_eq_true hit
  have red (n : Nat) : n % 18 % 9 = n % 9 :=
    Nat.mod_mod_of_dvd n (by decide : 9 ∣ 18)
  simpa only [response, phase, pat, red, Nat.add_mod_mod, Nat.mod_mod] using eq

/-! ## Propagation in full-line histories -/

private theorem trapped (f : Bool) {x : Int → Bool}
    (hc : ∀ t, evol x t 0 = clock (offset f + t))
    (start : Enc x (width f) 0 0 (initial f)) (t : Nat) :
    ∃ v, v < 32 ∧ (ends (phase f t)).testBit v = true ∧
      Enc x (width f) t 0 (word f (phase f t) v) := by
  induction t with
  | zero =>
    rw [(initial_ok f).2.2.2] at start
    exact ⟨tag f, (initial_ok f).1, (initial_ok f).2.1, start⟩
  | succ t ih =>
    obtain ⟨v,hv,hm,he⟩ := ih
    have ok := local_ok f (i := phase f t) (Nat.mod_lt _ (by decide)) hv hm
    obtain ⟨u,hu,hn,hs⟩ := ok.2.2 (evol x t (0+1+(width f : Int)))
    have he' := enc_step he
    rw [hc t, clock_phase f t, hs] at he'
    rw [phase_step f t]
    exact ⟨u,hu,hn,he'⟩

private theorem readings (f : Bool) {x : Int → Bool}
    (hc : ∀ t, evol x t 0 = clock (offset f + t))
    (start : Enc x (width f) 0 0 (initial f)) (t : Nat) :
    evol x t (-1) = response true t ∧ (evol x t (-1) || evol x t 0) = response true t := by
  obtain ⟨v,hv,hm,he⟩ := trapped f hc start t
  have ok := local_ok f (i := phase f t) (Nat.mod_lt _ (by decide)) hv hm
  have low : (word f (phase f t) v).testBit 0 = evol x t 1 :=
    he.2 0 (by cases f <;> decide)
  have h : evol x t (-1) = response f (phase f t) := by
    have left := evol_left x t 0
    change evol x t (-1) = xor (evol x (t+1) 0) (evol x t 0 || evol x t 1) at left
    rw [left, hc (t+1), hc t, clock_next f t, clock_phase f t, ← low]
    exact ok.1
  rw [h, hc t, clock_phase f t, ok.2.1]
  exact ⟨alignment f t, alignment f t⟩

private def translated (x : Int → Bool) : Film := fun t i => evol x t (i-1)

private theorem translated_rule (x : Int → Bool) : IsR30 (translated x) := by
  intro t i
  unfold translated
  rw [evol, show i+1-1 = i-1+1 by omega]

/-- At the western neighbor the two OR inputs agree even though the
original centers can differ. The translated films then agree to every
depth by the western prefix theorem. -/
private theorem common {x y : Int → Bool}
    (hx : ∀ t, evol x t (-1) = response true t ∧
      (evol x t (-1) || evol x t 0) = response true t)
    (hy : ∀ t, evol y t (-1) = response true t ∧
      (evol y t (-1) || evol y t 0) = response true t) : ∀ p : Int, p < 0 → x p = y p := by
  intro p hp
  by_cases h : p = -1
  · subst p
    exact (hx 0).1.trans (hy 0).1.symm
  let k := (-p-2).toNat
  have c : Visibility.Agree (translated x) (translated y) (k+1) :=
    fun t _ => (hx t).1.trans (hy t).1.symm
  have g : Recurrent.Prefix (Visibility.gate (translated x))
      (Visibility.gate (translated y)) (k+1) :=
    fun t _ => (hx t).2.trans (hy t).2.symm
  have e := (Visibility.prefix_iff (translated_rule x) (translated_rule y) c).mpr g
    k (Nat.lt_succ_self k)
  change x (-(k:Int)-1-1) = y (-(k:Int)-1-1) at e
  rw [show -(k:Int)-1-1 = p by unfold k; omega] at e
  exact e

/-- Plant the low K bits of r at sites 1 through K. All cells farther
east are taken from the arbitrary continuation R. -/
def plant (K r : Nat) (R : Int → Bool) (p : Int) : Bool :=
  if p ≤ (K : Int) then r.testBit (p-1).toNat else R p

private theorem build (f : Bool) (R : Int → Bool) :
    ∃ x : Int → Bool, (∀ p, 1 ≤ p → x p = plant (width f) (initial f) R p) ∧
      (∀ t, evol x t 0 = clock (offset f + t)) ∧
      ∀ t, evol x t (-1) = response true t ∧
        (evol x t (-1) || evol x t 0) = response true t := by
  obtain ⟨x,hr,hc,_⟩ := column_realizable_unique (plant (width f) (initial f) R)
    (fun t => clock (offset f + t))
  refine ⟨x,hr,hc,readings f hc ?_⟩
  refine ⟨(initial_ok f).2.2.1, ?_⟩
  intro k hk
  change (initial f).testBit k = x (0+1+(k:Int))
  rw [hr (0+1+(k:Int)) (by omega), plant, ite_eq_left (show 0+1+(k:Int) ≤ (width f : Int) by omega),
    show ((0+1+(k:Int))-1).toNat = k by omega]

/-- One strict western half works for every pair of eastern continuations.
The center clocks start four phases apart, with the longer eastern
prefix on the phase-zero side. -/
theorem arbitrary_tails :
    ∃ w : Int → Bool, ∀ R S : Int → Bool, ∃ x y : Int → Bool,
      (∀ p, 1 ≤ p → x p = plant 127 eastA R p) ∧
      (∀ p, 1 ≤ p → y p = plant 52 eastB S p) ∧
      (∀ t, evol x t 0 = clock t) ∧
      (∀ t, evol y t 0 = clock (4+t)) ∧
      (∀ p, p < 0 → x p = w p) ∧ (∀ p, p < 0 → y p = w p) := by
  obtain ⟨w,_,_,hw⟩ := build true (fun _ => false)
  refine ⟨w, ?_⟩
  intro R S
  obtain ⟨x,hr,hc,hx⟩ := build true R
  obtain ⟨y,hs,hd,hy⟩ := build false S
  refine ⟨x,y,hr,hs,?_,hd,common hx hw,common hy hw⟩
  intro t
  change ∀ j, evol x j 0 = clock (0+j) at hc
  rw [hc t, Nat.zero_add]

/-- The infinite strict west does not determine the phase of 001010101.
The two histories already have different center bits at time zero. -/
theorem western_phase_ambiguity :
    ∃ x y : Int → Bool, (∀ t, evol x t 0 = clock t) ∧
      (∀ t, evol y t 0 = clock (4+t)) ∧
      (∀ p, p < 0 → x p = y p) ∧ x 0 ≠ y 0 := by
  obtain ⟨w,hw⟩ := arbitrary_tails
  obtain ⟨x,y,_,_,hx,hy,hxw,hyw⟩ := hw (fun _ => false) (fun _ => false)
  refine ⟨x,y,hx,hy,fun p hp => (hxw p hp).trans (hyw p hp).symm,?_⟩
  change evol x 0 0 ≠ evol y 0 0
  rw [hx 0, hy 0]
  decide +kernel

/- A phase-zero wall with ending 8 and four white cells beyond it.
   At date four its first 52 cells are exactly the phase-four prefix. -/
private def second : Int → Bool :=
  conf (plant 52 0x455b541a97d5c (fun _ => false)) clock

private theorem four : encRow (evol second 4) 0 0 52 = eastB := by decide +kernel

/-- No nontrivial divisor of nine is forced by equal western prefixes
for two independent windows. The witnesses have actual start dates
zero and four, with both histories following the clock from date zero. -/
theorem no_two_window_divisor (d g : Nat) (hg : 1 < g) (hd : g ∣ 9) :
    ¬ (∀ (F G : Film) (s t : Nat), IsR30 F → IsR30 G → s < t →
      (∀ j ≤ d, F (s+j) 0 = clock (s+j)) →
      (∀ j ≤ d, G (t+j) 0 = clock (t+j)) →
      Recurrent.Prefix (Visibility.west (shift F s)) (Visibility.west (shift G t)) d →
      g ∣ t-s) := by
  intro h
  obtain ⟨x,_,hx,ha⟩ := build true (fun _ => false)
  change ∀ t, evol x t 0 = clock (0+t) at hx
  have cx : ∀ t, evol x t 0 = clock t := by
    intro t
    rw [hx t, Nat.zero_add]
  have hc : ∀ t, evol second t 0 = clock t :=
    (realize (plant 52 0x455b541a97d5c (fun _ => false)) clock).2
  have hy : ∀ j, evol (evol second 4) j 0 = clock (offset false + j) :=
    fun j => (evol_add second 4 j 0).trans (hc (4+j))
  have he := enc_encRow (x := evol second 4) 52 0 0
  rw [four] at he
  have hw := common ha (readings false (x := evol second 4) hy he)
  have fx : IsR30 (evol x) := by intro t p; rfl
  have fy : IsR30 (evol second) := by intro t p; rfl
  have h4 : g ∣ 4 := h (evol x) (evol second) 0 4 fx fy (by decide)
    (fun j _ => cx (0+j))
    (fun j _ => hc (4+j))
    (fun j _ => hw (-(j:Int)-1) (by omega))
  have h8 : g ∣ 8 := Nat.dvd_add h4 h4
  have h1 : g ∣ 1 := Nat.dvd_sub hd h8
  have := Nat.le_of_dvd (by decide : 0 < 1) h1
  omega

end Ruliology.CellularAutomata.Rule30WesternPhaseAmbiguity
