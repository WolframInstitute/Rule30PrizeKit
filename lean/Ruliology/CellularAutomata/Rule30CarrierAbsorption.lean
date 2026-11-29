module

public import Ruliology.CellularAutomata.Rule30Ether
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Exact synchronization delays for periodically driven Rule 30 carriers

Under a prescribed center clock that is black exactly at times `t ≡ 3 (mod 4)`,
the eastern OR-mask `center t || r_t 0` (with `r 0` at site `+1`) has exact
ANY-period onset `200m+54` on every regular basin layer `B^m D` with arbitrary
continuation (`regular_exact`, `regular_literal`), and exact onset `200k+54` on
every positive vacuum layer `B^k 0^307 · z` (`vacuum_exact`, `vacuum_literal`).
The vacuum family also gives the exact support-width form of the delay
(`quantitative_delay`) and shows that eventual mask periodicity is compatible
with arbitrarily large onset (`periodic_limit_with_unbounded_delays`).

This strengthens the kit's partial absorption results in `Rule30EtherSingleCell`
(`singleCell_absorption`, `absorption_high`) by supplying exact unbounded
settling times for an explicit carrier family. Full Absorption / Lock remain open.

The module's evolution is the kit's driven half: `evol_eq_drv` identifies it with
`Rule30Ether.drv (wordAt w0001)` from column `1`, and `observed_eq_drv` makes the mask
`wordAt w0001 t || drv (wordAt w0001) x t 1`, so the onset theorems are statements about
column `1` of that driven half.
-/
@[expose] public section

namespace Ruliology.CellularAutomata.Rule30CarrierAbsorption

/-- Local stand-in for Mathlib `Nat.bit` (core Lean has the bitwise API, not `bit`). It lives in this
module's namespace so that it cannot clash with Mathlib's `Nat.bit` when both are imported. -/
def Nat.bit (b : Bool) (n : Nat) : Nat := bif b then 2 * n + 1 else 2 * n

@[simp] theorem Nat.testBit_bit_zero (b : Bool) (n : Nat) :
    (Nat.bit b n).testBit 0 = b := by
  cases b <;> simp [Nat.bit, Nat.testBit_zero, Nat.add_mod]

@[simp] theorem Nat.testBit_bit_succ (b : Bool) (n i : Nat) :
    (Nat.bit b n).testBit (i + 1) = n.testBit i := by
  cases b with
  | false =>
      have : (2 * n) / 2 = n := by omega
      simp [Nat.bit, Nat.testBit_succ, this]
  | true =>
      have : (2 * n + 1) / 2 = n := by omega
      simp [Nat.bit, Nat.testBit_succ, this]

end Ruliology.CellularAutomata.Rule30CarrierAbsorption

/- Dependency slice of CampaignOrdinaryEther80.lean -/
section
namespace Ruliology.CellularAutomata.Rule30CarrierAbsorption.OrdinaryEther80

abbrev Row := Nat → Bool

def columns : List Nat := [136, 14, 139, 200, 111, 53, 209, 28, 215, 101, 68, 7, 197, 100, 183, 154, 232, 14, 235, 178, 34, 131, 226, 50, 219, 77, 116, 7, 245, 89, 17, 193, 113, 25, 237, 166, 58, 131, 250, 172, 136, 224, 184, 140, 246, 83, 29, 193, 125, 86, 68, 112, 92, 70, 123, 169, 142, 224, 190, 43, 34, 56, 46, 35, 189, 212, 71, 112, 95, 149, 17, 28, 23, 145, 222, 106, 163, 56, 175, 202]

def ether (t j : Nat) : Bool := (columns.getD (j%80) 0).testBit (t%8)

def clock (t : Nat) : Bool := ether t 0

def step (c : Bool) (x : Row) : Row
  | 0 => xor c (x 0 || x 1)
  | j+1 => xor (x j) (x (j+1) || x (j+2))

def evol (c : Nat → Bool) : Nat → Row → Row
  | 0, x => x
  | t+1, x => step (c t) (evol c t x)

private theorem finite_ether_certificate :
    ∀ t : Fin 8, ∀ j : Fin 80,
      ether (t.val+1) (j.val+1) = xor (ether t.val j.val)
        (ether t.val (j.val+1) || ether t.val (j.val+2)) := by decide

/-- A literal spatial80/time8 Rule30 ether. -/
theorem ether_rule (t j : Nat) :
    ether (t+1) (j+1) = xor (ether t j)
      (ether t (j+1) || ether t (j+2)) := by
  have h := finite_ether_certificate ⟨t%8, by omega⟩ ⟨j%80, by omega⟩
  simpa only [ether, Nat.add_mod, Nat.mod_mod] using h

theorem ether_eight_period (t j : Nat) : ether (t+8) j = ether t j := by
  simp [ether]

private theorem center_certificate :
    ∀ t : Fin 8, ether t.val 0 = decide (t.val%4 = 3) := by decide

/-- The prescribed center driver is exactly0001. -/
theorem clock_0001 (t : Nat) : clock t = decide (t%4 = 3) := by
  have h := center_certificate ⟨t%8, by omega⟩
  have e : (t%8)%4 = t%4 := by omega
  simpa only [clock, ether, Nat.mod_mod, e] using h

private theorem reference_evol (t j : Nat) :
    evol clock t (fun j => ether 0 (j+1)) j = ether t (j+1) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    cases j with
    | zero =>
      simp only [evol, step, ih, clock]
      exact (ether_rule t 0).symm
    | succ j =>
      simp only [evol, step, ih]
      exact (ether_rule t (j+1)).symm

private theorem prefix_locality (c : Nat → Bool) (x y : Row) (L : Nat)
    (agree : ∀ j, j<L → x j = y j) :
    ∀ t j, j+t<L → evol c t x j = evol c t y j := by
  intro t
  induction t with
  | zero => intro j hj; exact agree j (by omega)
  | succ t ih =>
    intro j hj
    cases j with
    | zero =>
      simp only [evol, step]
      rw [ih 0 (by omega),ih 1 (by omega)]
    | succ j =>
      simp only [evol, step]
      rw [ih j (by omega),ih (j+1) (by omega),ih (j+2) (by omega)]

def truncation (L : Nat) : Row := fun j =>
  if j<L then ether 0 (j+1) else false

/-- Every finite ether prefix shadows the infinite ether for its complete
backward cone, despite the vacuum beyond the cutoff. -/
theorem finite_shadow (L t j : Nat) (h : j+t<L) :
    evol clock t (truncation L) j = ether t (j+1) := by
  have e := prefix_locality clock (truncation L) (fun j => ether 0 (j+1)) L
    (by intro k hk; simp [truncation,hk]) t j h
  exact e.trans (reference_evol t j)

end Ruliology.CellularAutomata.Rule30CarrierAbsorption.OrdinaryEther80
end

/- Dependency slice of CampaignQuarterCommon.lean -/
section
namespace Ruliology.CellularAutomata.Rule30CarrierAbsorption.QuarterVerification

def dstep {w : Nat} (x : BitVec w) : BitVec w :=
  x ^^^ ((x >>> 1) ||| (x >>> 2))

def evolve {w : Nat} (x : BitVec w) : Nat → BitVec w
  | 0 => x
  | t+1 => dstep (evolve x t)

theorem step_bit {w : Nat} (x : BitVec w) (i : Nat) :
    (dstep x).getLsbD i =
      ((evolve x 0).getLsbD i ^^
       ((evolve x 0).getLsbD (i+1) || (evolve x 0).getLsbD (i+2))) := by
  simp [dstep, evolve, Nat.add_comm]

theorem evolve_bit {w : Nat} (x : BitVec w) (t i : Nat) :
    (evolve x (t+1)).getLsbD i =
      ((evolve x t).getLsbD i ^^
       ((evolve x t).getLsbD (i+1) || (evolve x t).getLsbD (i+2))) :=
  step_bit _ _

theorem causal {w bound : Nat} {x y : BitVec w}
    (h : ∀ i, i < bound → x.getLsbD i = y.getLsbD i) :
    ∀ t i, i+2*t < bound → (evolve x t).getLsbD i = (evolve y t).getLsbD i := by
  intro t
  induction t with
  | zero => exact h
  | succ t ih =>
    intro i hi
    rw [evolve_bit, evolve_bit, ih i (by omega), ih (i+1) (by omega), ih (i+2) (by omega)]

def seed {m w : Nat} (known split : Nat) (tail : BitVec m) : BitVec w :=
  BitVec.ofNat w known ||| (tail.setWidth w <<< split)

theorem seed_agree {m w : Nat} (known split : Nat) (tail : BitVec m)
    (i : Nat) (h : i < split) :
    (seed (w := w) known split tail).getLsbD i =
      (seed (w := w) known split (0 : BitVec m)).getLsbD i := by
  have hi : ¬ split ≤ i := by omega
  simp [seed, hi]

theorem xor_mask_congr {w k : Nat} (a b expected : BitVec w)
    (h : ∀ i, i < k → a.getLsbD i = b.getLsbD i) :
    ((a ^^^ expected) &&& BitVec.ofNat w (2^k-1)) =
    ((b ^^^ expected) &&& BitVec.ofNat w (2^k-1)) := by
  apply BitVec.eq_of_getLsbD_eq_iff.2
  intro i hi
  by_cases hk : i < k
  · simp [h i hk]
  · rw [BitVec.getLsbD_and, BitVec.getLsbD_and]
    have hm : (BitVec.ofNat w (2^k-1)).getLsbD i = false := by
      simp [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, hk]
    simp [hm]

end Ruliology.CellularAutomata.Rule30CarrierAbsorption.QuarterVerification
end

/- Dependency slice of CarrierAbstract.lean -/
section
namespace Ruliology.CellularAutomata.Rule30CarrierAbsorption.CarrierAbstract
open QuarterVerification (dstep evolve)

def Between {w : Nat} (x l u : BitVec w) : Prop :=
  ∀ i, (l.getLsbD i = true → x.getLsbD i = true) ∧
       (u.getLsbD i = false → x.getLsbD i = false)

def advance {w : Nat} (s : BitVec w × BitVec w) : BitVec w × BitVec w :=
  let l := s.1
  let u := s.2
  let a := (l >>> 1) ||| (l >>> 2)
  let b := (u >>> 1) ||| (u >>> 2)
  ((l &&& ~~~b) ||| (~~~u &&& a), (u &&& ~~~a) ||| (~~~l &&& b))

private theorem gate (x y z l m n u v w : Bool)
    (hx : (l=true → x=true) ∧ (u=false → x=false))
    (hy : (m=true → y=true) ∧ (v=false → y=false))
    (hz : (n=true → z=true) ∧ (w=false → z=false)) :
    (((l && !(v || w)) || (!u && (m || n))) = true → (x ^^ (y || z)) = true) ∧
    (((u && !(m || n)) || (!l && (v || w))) = false → (x ^^ (y || z)) = false) := by
  revert hx hy hz
  decide +revert

theorem advance_sound {w : Nat} {x l u : BitVec w} (h : Between x l u) :
    Between (dstep x) (advance (l,u)).1 (advance (l,u)).2 := by
  intro i
  by_cases hi : i<w
  · simp only [advance, dstep, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
    exact gate _ _ _ _ _ _ _ _ _ (h i) (h _) (h _)
  · simp [BitVec.getLsbD_of_ge _ i (by omega : w ≤ i)]

def run {w : Nat} (s : BitVec w × BitVec w) : Nat → BitVec w × BitVec w
  | 0 => s
  | t+1 => advance (run s t)

theorem run_sound {w : Nat} {x l u : BitVec w} (h : Between x l u) (t : Nat) :
    Between (evolve x t) (run (l,u) t).1 (run (l,u) t).2 := by
  induction t with
  | zero => exact h
  | succ t ih => exact advance_sound ih

def lowMask (w c : Nat) : BitVec w := BitVec.ofNat w (2^c-1)

def Agrees {w : Nat} (x v : BitVec w) (c : Nat) := ∀ i, i<c → x.getLsbD i=v.getLsbD i

theorem lowMask_bit {w c i : Nat} (hi : i<w) :
    (lowMask w c).getLsbD i = decide (i<c) := by
  simp only [lowMask, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and]

theorem initial_bounds {w c : Nat} {x v : BitVec w} (h : Agrees x v c) :
    Between x (v &&& lowMask w c) (v ||| ~~~(lowMask w c)) := by
  intro i
  by_cases hi : i<w
  · simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true, Bool.true_and, lowMask_bit hi]
    by_cases hc : i<c
    · simp [hc, h i hc]
    · simp [hc]
  · simp [BitVec.getLsbD_of_ge _ i (by omega : w ≤ i)]

def leaf {w n : Nat} (v : BitVec w) (c : Nat) (out : BitVec n) : Bool :=
  let endState := run (v &&& lowMask w c, v ||| ~~~(lowMask w c)) 25
  endState.1.extractLsb' 15 n == out && endState.2.extractLsb' 15 n == out

theorem leaf_sound {w n c : Nat} {v x : BitVec w} {out : BitVec n}
    (initial : Agrees x v c) (ok : leaf v c out = true) :
    (evolve x 25).extractLsb' 15 n = out := by
  let s := run (v &&& lowMask w c, v ||| ~~~(lowMask w c)) 25
  have h : Between (evolve x 25) s.1 s.2 := run_sound (initial_bounds initial) 25
  have checks : s.1.extractLsb' 15 n = out ∧ s.2.extractLsb' 15 n = out := by
    simpa only [s, leaf, Bool.and_eq_true, beq_iff_eq] using ok
  apply BitVec.eq_of_getLsbD_eq_iff.2
  intro i hi
  have lo := congrArg (fun a : BitVec n => a.getLsbD i) checks.1
  have up := congrArg (fun a : BitVec n => a.getLsbD i) checks.2
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and] at *
  cases bit : out.getLsbD i
  · exact (h _).2 (up.trans bit)
  · exact (h _).1 (lo.trans bit)

def fill {w : Nat} (v : BitVec w) (c : Nat) (b : Bool) : BitVec w :=
  let single := BitVec.ofNat w (2^c)
  if b then v ||| single else v &&& ~~~single

theorem fill_agrees {w c : Nat} {x v : BitVec w} (h : Agrees x v c) :
    Agrees x (fill v c (x.getLsbD c)) (c+1) := by
  intro i hi
  by_cases hw : i<w
  · have hb : (BitVec.ofNat w (2^c)).getLsbD i = decide (i=c) := by
      simp only [BitVec.getLsbD_ofNat, Nat.testBit_two_pow, hw, decide_true, Bool.true_and, show (c = i) ↔ (i = c) from eq_comm]
    cases bit : x.getLsbD c <;> simp only [fill, Bool.false_eq_true,
      ite_false, ite_true, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or,
      hb, hw, decide_true, Bool.true_and]
    all_goals by_cases ic : i=c
    all_goals first | subst i; simp [bit] | simp [ic, h i (by omega)]
  · simp [BitVec.getLsbD_of_ge _ i (by omega : w ≤ i)]

def search {w n : Nat} (out : BitVec n) : Nat → Nat → BitVec w → Bool
  | 0, c, v => leaf v c out
  | fuel+1, c, v => leaf v c out ||
      (search out fuel (c+1) (fill v c false) && search out fuel (c+1) (fill v c true))

theorem search_sound {w n : Nat} (fuel c : Nat) (v x : BitVec w) (out : BitVec n)
    (initial : Agrees x v c) (ok : search out fuel c v = true) :
    (evolve x 25).extractLsb' 15 n = out := by
  induction fuel generalizing c v with
  | zero => exact leaf_sound initial ok
  | succ fuel ih =>
    simp only [search, Bool.or_eq_true, Bool.and_eq_true] at ok
    rcases ok with ok | ⟨l,r⟩
    · exact leaf_sound initial ok
    · have next := fill_agrees initial
      cases bit : x.getLsbD c <;> rw [bit] at next
      · exact ih _ _ next l
      · exact ih _ _ next r

end Ruliology.CellularAutomata.Rule30CarrierAbsorption.CarrierAbstract
end

/- Dependency slice of CompactPhase0.lean -/
section
namespace Ruliology.CellularAutomata.Rule30CarrierAbsorption.QuarterVerification
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def initial0 (tail : BitVec 15) : BitVec 129 :=
  (6070469437154461503726746715846665 : BitVec 129) ||| (tail.setWidth 129 <<< 114)

def trace0 (tail : BitVec 15) : Bool :=
  let x0 := initial0 tail
  let x1 := dstep x0
  let x2 := dstep x1
  let x3 := dstep x2
  let x4 := dstep x3
  let x5 := dstep x4
  let x6 := dstep x5
  let x7 := dstep x6
  let x8 := dstep x7
  let x9 := dstep x8
  let x10 := dstep x9
  let x11 := dstep x10
  let x12 := dstep x11
  let x13 := dstep x12
  let x14 := dstep x13
  let x15 := dstep x14
  let x16 := dstep x15
  let x17 := dstep x16
  let x18 := dstep x17
  let x19 := dstep x18
  let x20 := dstep x19
  let x21 := dstep x20
  let x22 := dstep x21
  let x23 := dstep x22
  let x24 := dstep x23
  let x25 := dstep x24
  (((x0 ^^^ (368016415958616221077213383241673766921 : BitVec 129)) &&& (1099511627775 : BitVec 129)) == 0) &&
  (((x1 ^^^ (291945240590393827179083507828821607951 : BitVec 129)) &&& (549755813887 : BitVec 129)) == 0) &&
  (((x2 ^^^ (388609433155148692092064900235987744136 : BitVec 129)) &&& (274877906943 : BitVec 129)) == 0) &&
  (((x3 ^^^ (339475196623882564006007330701126306414 : BitVec 129)) &&& (137438953471 : BitVec 129)) == 0) &&
  (((x4 ^^^ (511253923752651658289719872944736398801 : BitVec 129)) &&& (68719476735 : BitVec 129)) == 0) &&
  (((x5 ^^^ (128852444297147960145967610363834634797 : BitVec 129)) &&& (34359738367 : BitVec 129)) == 0) &&
  (((x6 ^^^ (457981960780470484992776555513826672562 : BitVec 129)) &&& (17179869183 : BitVec 129)) == 0) &&
  (((x7 ^^^ (221872392301422060910710206479244443727 : BitVec 129)) &&& (8589934591 : BitVec 129)) == 0) &&
  (((x8 ^^^ (293867723197519836652420418039963594872 : BitVec 129)) &&& (4294967295 : BitVec 129)) == 0) &&
  (((x9 ^^^ (386616529873681829029522342433756261446 : BitVec 129)) &&& (2147483647 : BitVec 129)) == 0) &&
  (((x10 ^^^ (674107371465429731267811001018401182581 : BitVec 129)) &&& (1073741823 : BitVec 129)) == 0) &&
  (((x11 ^^^ (6642986969951704757263694376672652938 : BitVec 129)) &&& (536870911 : BitVec 129)) == 0) &&
  (((x12 ^^^ (350254820535306754240991668047140655469 : BitVec 129)) &&& (268435455 : BitVec 129)) == 0) &&
  (((x13 ^^^ (261032017034379245308466369792931265938 : BitVec 129)) &&& (134217727 : BitVec 129)) == 0) &&
  (((x14 ^^^ (413849670727622633432183222106882703999 : BitVec 129)) &&& (67108863 : BitVec 129)) == 0) &&
  (((x15 ^^^ (309247584054527912439115699729099490240 : BitVec 129)) &&& (33554431 : BitVec 129)) == 0) &&
  (((x16 ^^^ (370673303621946924529181880015904399920 : BitVec 129)) &&& (16777215 : BitVec 129)) == 0) &&
  (((x17 ^^^ (628905834830299361655243504102454500268 : BitVec 129)) &&& (8388607 : BitVec 129)) == 0) &&
  (((x18 ^^^ (53143895759613638058109555013381223507 : BitVec 129)) &&& (4194303 : BitVec 129)) == 0) &&
  (((x19 ^^^ (79779628914946326220936484922979552110 : BitVec 129)) &&& (2097151 : BitVec 129)) == 0) &&
  (((x20 ^^^ (46561934749403181687483313752840858769 : BitVec 129)) &&& (1048575 : BitVec 129)) == 0) &&
  (((x21 ^^^ (588538430453473359750468917400915940349 : BitVec 129)) &&& (524287 : BitVec 129)) == 0) &&
  (((x22 ^^^ (432286470910592518732677953242186653186 : BitVec 129)) &&& (262143 : BitVec 129)) == 0) &&
  (((x23 ^^^ (243127493608067688526458180673089507715 : BitVec 129)) &&& (131071 : BitVec 129)) == 0) &&
  (((x24 ^^^ (267293541749256404754703528774881041762 : BitVec 129)) &&& (65535 : BitVec 129)) == 0) &&
  (((x25 ^^^ (425151166076909104464876440107049788059 : BitVec 129)) &&& (32767 : BitVec 129)) == 0) &&
  (x25.extractLsb' 15 64 == (2968378855019621686 : BitVec 64))


private theorem ref0_phase0 : evolve (initial0 (0 : BitVec 15)) 0 = (6070469437154461503726746715846665 : BitVec 129) := by
  rfl
private theorem shield0_phase0 (tail : BitVec 15) :
    ((evolve (initial0 tail) 0 ^^^ (368016415958616221077213383241673766921 : BitVec 129)) &&& 1099511627775) = 0 := by
  have h : ∀ i, i < 40 → (evolve (initial0 tail) 0).getLsbD i = (evolve (initial0 (0 : BitVec 15)) 0).getLsbD i := fun i hi => causal (seed_agree (w := 129) 6070469437154461503726746715846665 114 tail) 0 i (by omega)
  calc
    _ = ((evolve (initial0 (0 : BitVec 15)) 0 ^^^ (368016415958616221077213383241673766921 : BitVec 129)) &&& 1099511627775) :=
      xor_mask_congr (k := 40) _ _ _ h
    _ = 0 := by rw [ref0_phase0]; rfl
private theorem ref1_phase0 : evolve (initial0 (0 : BitVec 15)) 1 = (10156027540901436863498647566566927 : BitVec 129) := by
  rw [evolve, ref0_phase0]
  rfl
private theorem shield1_phase0 (tail : BitVec 15) :
    ((evolve (initial0 tail) 1 ^^^ (291945240590393827179083507828821607951 : BitVec 129)) &&& 549755813887) = 0 := by
  have h : ∀ i, i < 39 → (evolve (initial0 tail) 1).getLsbD i = (evolve (initial0 (0 : BitVec 15)) 1).getLsbD i := fun i hi => causal (seed_agree (w := 129) 6070469437154461503726746715846665 114 tail) 1 i (by omega)
  calc
    _ = ((evolve (initial0 (0 : BitVec 15)) 1 ^^^ (291945240590393827179083507828821607951 : BitVec 129)) &&& 549755813887) :=
      xor_mask_congr (k := 39) _ _ _ h
    _ = 0 := by rw [ref1_phase0]; rfl
private theorem ref2_phase0 : evolve (initial0 (0 : BitVec 15)) 2 = (5430999288037575507298796587677064 : BitVec 129) := by
  rw [evolve, ref1_phase0]
  rfl
private theorem shield2_phase0 (tail : BitVec 15) :
    ((evolve (initial0 tail) 2 ^^^ (388609433155148692092064900235987744136 : BitVec 129)) &&& 274877906943) = 0 := by
  have h : ∀ i, i < 38 → (evolve (initial0 tail) 2).getLsbD i = (evolve (initial0 (0 : BitVec 15)) 2).getLsbD i := fun i hi => causal (seed_agree (w := 129) 6070469437154461503726746715846665 114 tail) 2 i (by omega)
  calc
    _ = ((evolve (initial0 (0 : BitVec 15)) 2 ^^^ (388609433155148692092064900235987744136 : BitVec 129)) &&& 274877906943) :=
      xor_mask_congr (k := 38) _ _ _ h
    _ = 0 := by rw [ref2_phase0]; rfl
private theorem ref3_phase0 : evolve (initial0 (0 : BitVec 15)) 3 = (9334317957858679706155844440590958 : BitVec 129) := by
  rw [evolve, ref2_phase0]
  rfl
private theorem shield3_phase0 (tail : BitVec 15) :
    ((evolve (initial0 tail) 3 ^^^ (339475196623882564006007330701126306414 : BitVec 129)) &&& 137438953471) = 0 := by
  have h : ∀ i, i < 37 → (evolve (initial0 tail) 3).getLsbD i = (evolve (initial0 (0 : BitVec 15)) 3).getLsbD i := fun i hi => causal (seed_agree (w := 129) 6070469437154461503726746715846665 114 tail) 3 i (by omega)
  calc
    _ = ((evolve (initial0 (0 : BitVec 15)) 3 ^^^ (339475196623882564006007330701126306414 : BitVec 129)) &&& 137438953471) :=
      xor_mask_congr (k := 37) _ _ _ h
    _ = 0 := by rw [ref3_phase0]; rfl
private theorem ref4_phase0 : evolve (initial0 (0 : BitVec 15)) 4 = (6392156626380528681848122138258897 : BitVec 129) := by
  rw [evolve, ref3_phase0]
  rfl
private theorem shield4_phase0 (tail : BitVec 15) :
    ((evolve (initial0 tail) 4 ^^^ (511253923752651658289719872944736398801 : BitVec 129)) &&& 68719476735) = 0 := by
  have h : ∀ i, i < 36 → (evolve (initial0 tail) 4).getLsbD i = (evolve (initial0 (0 : BitVec 15)) 4).getLsbD i := fun i hi => causal (seed_agree (w := 129) 6070469437154461503726746715846665 114 tail) 4 i (by omega)
  calc
    _ = ((evolve (initial0 (0 : BitVec 15)) 4 ^^^ (511253923752651658289719872944736398801 : BitVec 129)) &&& 68719476735) :=
      xor_mask_congr (k := 36) _ _ _ h
    _ = 0 := by rw [ref4_phase0]; rfl
private theorem ref5_phase0 : evolve (initial0 (0 : BitVec 15)) 5 = (9836207016679740194478739437752877 : BitVec 129) := by
  rw [evolve, ref4_phase0]
  rfl
private theorem shield5_phase0 (tail : BitVec 15) :
    ((evolve (initial0 tail) 5 ^^^ (128852444297147960145967610363834634797 : BitVec 129)) &&& 34359738367) = 0 := by
  have h : ∀ i, i < 35 → (evolve (initial0 tail) 5).getLsbD i = (evolve (initial0 (0 : BitVec 15)) 5).getLsbD i := fun i hi => causal (seed_agree (w := 129) 6070469437154461503726746715846665 114 tail) 5 i (by omega)
  calc
    _ = ((evolve (initial0 (0 : BitVec 15)) 5 ^^^ (128852444297147960145967610363834634797 : BitVec 129)) &&& 34359738367) :=
      xor_mask_congr (k := 35) _ _ _ h
    _ = 0 := by rw [ref5_phase0]; rfl
private theorem ref6_phase0 : evolve (initial0 (0 : BitVec 15)) 6 = (5831973516405918370521376673136562 : BitVec 129) := by
  rw [evolve, ref5_phase0]
  rfl
private theorem shield6_phase0 (tail : BitVec 15) :
    ((evolve (initial0 tail) 6 ^^^ (457981960780470484992776555513826672562 : BitVec 129)) &&& 17179869183) = 0 := by
  have h : ∀ i, i < 34 → (evolve (initial0 tail) 6).getLsbD i = (evolve (initial0 (0 : BitVec 15)) 6).getLsbD i := fun i hi => causal (seed_agree (w := 129) 6070469437154461503726746715846665 114 tail) 6 i (by omega)
  calc
    _ = ((evolve (initial0 (0 : BitVec 15)) 6 ^^^ (457981960780470484992776555513826672562 : BitVec 129)) &&& 17179869183) :=
      xor_mask_congr (k := 34) _ _ _ h
    _ = 0 := by rw [ref6_phase0]; rfl
private theorem ref7_phase0 : evolve (initial0 (0 : BitVec 15)) 7 = (9419843892682077371324803185885263 : BitVec 129) := by
  rw [evolve, ref6_phase0]
  rfl
private theorem shield7_phase0 (tail : BitVec 15) :
    ((evolve (initial0 tail) 7 ^^^ (221872392301422060910710206479244443727 : BitVec 129)) &&& 8589934591) = 0 := by
  have h : ∀ i, i < 33 → (evolve (initial0 tail) 7).getLsbD i = (evolve (initial0 (0 : BitVec 15)) 7).getLsbD i := fun i hi => causal (seed_agree (w := 129) 6070469437154461503726746715846665 114 tail) 7 i (by omega)
  calc
    _ = ((evolve (initial0 (0 : BitVec 15)) 7 ^^^ (221872392301422060910710206479244443727 : BitVec 129)) &&& 8589934591) :=
      xor_mask_congr (k := 33) _ _ _ h
    _ = 0 := by rw [ref7_phase0]; rfl
private theorem ref8_phase0 : evolve (initial0 (0 : BitVec 15)) 8 = (6091140030685370493684911664410744 : BitVec 129) := by
  rw [evolve, ref7_phase0]
  rfl
private theorem shield8_phase0 (tail : BitVec 15) :
    ((evolve (initial0 tail) 8 ^^^ (293867723197519836652420418039963594872 : BitVec 129)) &&& 4294967295) = 0 := by
  have h : ∀ i, i < 32 → (evolve (initial0 tail) 8).getLsbD i = (evolve (initial0 (0 : BitVec 15)) 8).getLsbD i := fun i hi => causal (seed_agree (w := 129) 6070469437154461503726746715846665 114 tail) 8 i (by omega)
  calc
    _ = ((evolve (initial0 (0 : BitVec 15)) 8 ^^^ (293867723197519836652420418039963594872 : BitVec 129)) &&& 4294967295) :=
      xor_mask_congr (k := 32) _ _ _ h
    _ = 0 := by rw [ref8_phase0]; rfl
private theorem ref9_phase0 : evolve (initial0 (0 : BitVec 15)) 9 = (10129518979428395449283599989976134 : BitVec 129) := by
  rw [evolve, ref8_phase0]
  rfl
private theorem shield9_phase0 (tail : BitVec 15) :
    ((evolve (initial0 tail) 9 ^^^ (386616529873681829029522342433756261446 : BitVec 129)) &&& 2147483647) = 0 := by
  have h : ∀ i, i < 31 → (evolve (initial0 tail) 9).getLsbD i = (evolve (initial0 (0 : BitVec 15)) 9).getLsbD i := fun i hi => causal (seed_agree (w := 129) 6070469437154461503726746715846665 114 tail) 9 i (by omega)
  calc
    _ = ((evolve (initial0 (0 : BitVec 15)) 9 ^^^ (386616529873681829029522342433756261446 : BitVec 129)) &&& 2147483647) :=
      xor_mask_congr (k := 31) _ _ _ h
    _ = 0 := by rw [ref9_phase0]; rfl
private theorem ref10_phase0 : evolve (initial0 (0 : BitVec 15)) 10 = (5487967037757817968155814612194165 : BitVec 129) := by
  rw [evolve, ref9_phase0]
  rfl
private theorem shield10_phase0 (tail : BitVec 15) :
    ((evolve (initial0 tail) 10 ^^^ (674107371465429731267811001018401182581 : BitVec 129)) &&& 1073741823) = 0 := by
  have h : ∀ i, i < 30 → (evolve (initial0 tail) 10).getLsbD i = (evolve (initial0 (0 : BitVec 15)) 10).getLsbD i := fun i hi => causal (seed_agree (w := 129) 6070469437154461503726746715846665 114 tail) 10 i (by omega)
  calc
    _ = ((evolve (initial0 (0 : BitVec 15)) 10 ^^^ (674107371465429731267811001018401182581 : BitVec 129)) &&& 1073741823) :=
      xor_mask_congr (k := 30) _ _ _ h
    _ = 0 := by rw [ref10_phase0]; rfl
private theorem ref11_phase0 : evolve (initial0 (0 : BitVec 15)) 11 = (9279051713201103206848605123735178 : BitVec 129) := by
  rw [evolve, ref10_phase0]
  rfl
private theorem shield11_phase0 (tail : BitVec 15) :
    ((evolve (initial0 tail) 11 ^^^ (6642986969951704757263694376672652938 : BitVec 129)) &&& 536870911) = 0 := by
  have h : ∀ i, i < 29 → (evolve (initial0 tail) 11).getLsbD i = (evolve (initial0 (0 : BitVec 15)) 11).getLsbD i := fun i hi => causal (seed_agree (w := 129) 6070469437154461503726746715846665 114 tail) 11 i (by omega)
  calc
    _ = ((evolve (initial0 (0 : BitVec 15)) 11 ^^^ (6642986969951704757263694376672652938 : BitVec 129)) &&& 536870911) :=
      xor_mask_congr (k := 29) _ _ _ h
    _ = 0 := by rw [ref11_phase0]; rfl
private theorem ref12_phase0 : evolve (initial0 (0 : BitVec 15)) 12 = (6480356128652784840856937022919021 : BitVec 129) := by
  rw [evolve, ref11_phase0]
  rfl
private theorem shield12_phase0 (tail : BitVec 15) :
    ((evolve (initial0 tail) 12 ^^^ (350254820535306754240991668047140655469 : BitVec 129)) &&& 268435455) = 0 := by
  have h : ∀ i, i < 28 → (evolve (initial0 tail) 12).getLsbD i = (evolve (initial0 (0 : BitVec 15)) 12).getLsbD i := fun i hi => causal (seed_agree (w := 129) 6070469437154461503726746715846665 114 tail) 12 i (by omega)
  calc
    _ = ((evolve (initial0 (0 : BitVec 15)) 12 ^^^ (350254820535306754240991668047140655469 : BitVec 129)) &&& 268435455) :=
      xor_mask_congr (k := 28) _ _ _ h
    _ = 0 := by rw [ref12_phase0]; rfl
private theorem ref13_phase0 : evolve (initial0 (0 : BitVec 15)) 13 = (9743278887011131401478326566780306 : BitVec 129) := by
  rw [evolve, ref12_phase0]
  rfl
private theorem shield13_phase0 (tail : BitVec 15) :
    ((evolve (initial0 tail) 13 ^^^ (261032017034379245308466369792931265938 : BitVec 129)) &&& 134217727) = 0 := by
  have h : ∀ i, i < 27 → (evolve (initial0 tail) 13).getLsbD i = (evolve (initial0 (0 : BitVec 15)) 13).getLsbD i := fun i hi => causal (seed_agree (w := 129) 6070469437154461503726746715846665 114 tail) 13 i (by omega)
  calc
    _ = ((evolve (initial0 (0 : BitVec 15)) 13 ^^^ (261032017034379245308466369792931265938 : BitVec 129)) &&& 134217727) :=
      xor_mask_congr (k := 27) _ _ _ h
    _ = 0 := by rw [ref13_phase0]; rfl
private theorem ref14_phase0 : evolve (initial0 (0 : BitVec 15)) 14 = (5686167473194357376442246673334911 : BitVec 129) := by
  rw [evolve, ref13_phase0]
  rfl
private theorem shield14_phase0 (tail : BitVec 15) :
    ((evolve (initial0 tail) 14 ^^^ (413849670727622633432183222106882703999 : BitVec 129)) &&& 67108863) = 0 := by
  have h : ∀ i, i < 26 → (evolve (initial0 tail) 14).getLsbD i = (evolve (initial0 (0 : BitVec 15)) 14).getLsbD i := fun i hi => causal (seed_agree (w := 129) 6070469437154461503726746715846665 114 tail) 14 i (by omega)
  calc
    _ = ((evolve (initial0 (0 : BitVec 15)) 14 ^^^ (413849670727622633432183222106882703999 : BitVec 129)) &&& 67108863) :=
      xor_mask_congr (k := 26) _ _ _ h
    _ = 0 := by rw [ref14_phase0]; rfl
private theorem ref15_phase0 : evolve (initial0 (0 : BitVec 15)) 15 = (9540924434937458617428045133349824 : BitVec 129) := by
  rw [evolve, ref14_phase0]
  rfl
private theorem shield15_phase0 (tail : BitVec 15) :
    ((evolve (initial0 tail) 15 ^^^ (309247584054527912439115699729099490240 : BitVec 129)) &&& 33554431) = 0 := by
  have h : ∀ i, i < 25 → (evolve (initial0 tail) 15).getLsbD i = (evolve (initial0 (0 : BitVec 15)) 15).getLsbD i := fun i hi => causal (seed_agree (w := 129) 6070469437154461503726746715846665 114 tail) 15 i (by omega)
  calc
    _ = ((evolve (initial0 (0 : BitVec 15)) 15 ^^^ (309247584054527912439115699729099490240 : BitVec 129)) &&& 33554431) :=
      xor_mask_congr (k := 25) _ _ _ h
    _ = 0 := by rw [ref15_phase0]; rfl
private theorem ref16_phase0 : evolve (initial0 (0 : BitVec 15)) 16 = (6041354869786489566463560446206512 : BitVec 129) := by
  rw [evolve, ref15_phase0]
  rfl
private theorem shield16_phase0 (tail : BitVec 15) :
    ((evolve (initial0 tail) 16 ^^^ (370673303621946924529181880015904399920 : BitVec 129)) &&& 16777215) = 0 := by
  have h : ∀ i, i < 24 → (evolve (initial0 tail) 16).getLsbD i = (evolve (initial0 (0 : BitVec 15)) 16).getLsbD i := fun i hi => causal (seed_agree (w := 129) 6070469437154461503726746715846665 114 tail) 16 i (by omega)
  calc
    _ = ((evolve (initial0 (0 : BitVec 15)) 16 ^^^ (370673303621946924529181880015904399920 : BitVec 129)) &&& 16777215) :=
      xor_mask_congr (k := 24) _ _ _ h
    _ = 0 := by rw [ref16_phase0]; rfl
private theorem ref17_phase0 : evolve (initial0 (0 : BitVec 15)) 17 = (10204899870786573302099547433114540 : BitVec 129) := by
  rw [evolve, ref16_phase0]
  rfl
private theorem shield17_phase0 (tail : BitVec 15) :
    ((evolve (initial0 tail) 17 ^^^ (628905834830299361655243504102454500268 : BitVec 129)) &&& 8388607) = 0 := by
  have h : ∀ i, i < 23 → (evolve (initial0 tail) 17).getLsbD i = (evolve (initial0 (0 : BitVec 15)) 17).getLsbD i := fun i hi => causal (seed_agree (w := 129) 6070469437154461503726746715846665 114 tail) 17 i (by omega)
  calc
    _ = ((evolve (initial0 (0 : BitVec 15)) 17 ^^^ (628905834830299361655243504102454500268 : BitVec 129)) &&& 8388607) :=
      xor_mask_congr (k := 23) _ _ _ h
    _ = 0 := by rw [ref17_phase0]; rfl
private theorem ref18_phase0 : evolve (initial0 (0 : BitVec 15)) 18 = (5374367240054827448431402104353875 : BitVec 129) := by
  rw [evolve, ref17_phase0]
  rfl
private theorem shield18_phase0 (tail : BitVec 15) :
    ((evolve (initial0 tail) 18 ^^^ (53143895759613638058109555013381223507 : BitVec 129)) &&& 4194303) = 0 := by
  have h : ∀ i, i < 22 → (evolve (initial0 tail) 18).getLsbD i = (evolve (initial0 (0 : BitVec 15)) 18).getLsbD i := fun i hi => causal (seed_agree (w := 129) 6070469437154461503726746715846665 114 tail) 18 i (by omega)
  calc
    _ = ((evolve (initial0 (0 : BitVec 15)) 18 ^^^ (53143895759613638058109555013381223507 : BitVec 129)) &&& 4194303) :=
      xor_mask_congr (k := 22) _ _ _ h
    _ = 0 := by rw [ref18_phase0]; rfl
private theorem ref19_phase0 : evolve (initial0 (0 : BitVec 15)) 19 = (9381053592801816834743285930298222 : BitVec 129) := by
  rw [evolve, ref18_phase0]
  rfl
private theorem shield19_phase0 (tail : BitVec 15) :
    ((evolve (initial0 tail) 19 ^^^ (79779628914946326220936484922979552110 : BitVec 129)) &&& 2097151) = 0 := by
  have h : ∀ i, i < 21 → (evolve (initial0 tail) 19).getLsbD i = (evolve (initial0 (0 : BitVec 15)) 19).getLsbD i := fun i hi => causal (seed_agree (w := 129) 6070469437154461503726746715846665 114 tail) 19 i (by omega)
  calc
    _ = ((evolve (initial0 (0 : BitVec 15)) 19 ^^^ (79779628914946326220936484922979552110 : BitVec 129)) &&& 2097151) :=
      xor_mask_congr (k := 21) _ _ _ h
    _ = 0 := by rw [ref19_phase0]; rfl
private theorem ref20_phase0 : evolve (initial0 (0 : BitVec 15)) 20 = (6356509221752942814299679631600785 : BitVec 129) := by
  rw [evolve, ref19_phase0]
  rfl
private theorem shield20_phase0 (tail : BitVec 15) :
    ((evolve (initial0 tail) 20 ^^^ (46561934749403181687483313752840858769 : BitVec 129)) &&& 1048575) = 0 := by
  have h : ∀ i, i < 20 → (evolve (initial0 tail) 20).getLsbD i = (evolve (initial0 (0 : BitVec 15)) 20).getLsbD i := fun i hi => causal (seed_agree (w := 129) 6070469437154461503726746715846665 114 tail) 20 i (by omega)
  calc
    _ = ((evolve (initial0 (0 : BitVec 15)) 20 ^^^ (46561934749403181687483313752840858769 : BitVec 129)) &&& 1048575) :=
      xor_mask_congr (k := 20) _ _ _ h
    _ = 0 := by rw [ref20_phase0]; rfl
private theorem ref21_phase0 : evolve (initial0 (0 : BitVec 15)) 21 = (9890037527598548999583329374180349 : BitVec 129) := by
  rw [evolve, ref20_phase0]
  rfl
private theorem shield21_phase0 (tail : BitVec 15) :
    ((evolve (initial0 tail) 21 ^^^ (588538430453473359750468917400915940349 : BitVec 129)) &&& 524287) = 0 := by
  have h : ∀ i, i < 19 → (evolve (initial0 tail) 21).getLsbD i = (evolve (initial0 (0 : BitVec 15)) 21).getLsbD i := fun i hi => causal (seed_agree (w := 129) 6070469437154461503726746715846665 114 tail) 21 i (by omega)
  calc
    _ = ((evolve (initial0 (0 : BitVec 15)) 21 ^^^ (588538430453473359750468917400915940349 : BitVec 129)) &&& 524287) :=
      xor_mask_congr (k := 19) _ _ _ h
    _ = 0 := by rw [ref21_phase0]; rfl
private theorem ref22_phase0 : evolve (initial0 (0 : BitVec 15)) 22 = (5769250950780837554519114619035138 : BitVec 129) := by
  rw [evolve, ref21_phase0]
  rfl
private theorem shield22_phase0 (tail : BitVec 15) :
    ((evolve (initial0 tail) 22 ^^^ (432286470910592518732677953242186653186 : BitVec 129)) &&& 262143) = 0 := by
  have h : ∀ i, i < 18 → (evolve (initial0 tail) 22).getLsbD i = (evolve (initial0 (0 : BitVec 15)) 22).getLsbD i := fun i hi => causal (seed_agree (w := 129) 6070469437154461503726746715846665 114 tail) 22 i (by omega)
  calc
    _ = ((evolve (initial0 (0 : BitVec 15)) 22 ^^^ (432286470910592518732677953242186653186 : BitVec 129)) &&& 262143) :=
      xor_mask_congr (k := 18) _ _ _ h
    _ = 0 := by rw [ref22_phase0]; rfl
private theorem ref23_phase0 : evolve (initial0 (0 : BitVec 15)) 23 = (9478199060239368220397753612833155 : BitVec 129) := by
  rw [evolve, ref22_phase0]
  rfl
private theorem shield23_phase0 (tail : BitVec 15) :
    ((evolve (initial0 tail) 23 ^^^ (243127493608067688526458180673089507715 : BitVec 129)) &&& 131071) = 0 := by
  have h : ∀ i, i < 17 → (evolve (initial0 tail) 23).getLsbD i = (evolve (initial0 (0 : BitVec 15)) 23).getLsbD i := fun i hi => causal (seed_agree (w := 129) 6070469437154461503726746715846665 114 tail) 23 i (by omega)
  calc
    _ = ((evolve (initial0 (0 : BitVec 15)) 23 ^^^ (243127493608067688526458180673089507715 : BitVec 129)) &&& 131071) :=
      xor_mask_congr (k := 17) _ _ _ h
    _ = 0 := by rw [ref23_phase0]; rfl
private theorem ref24_phase0 : evolve (initial0 (0 : BitVec 15)) 24 = (6139889385516585104758424136244578 : BitVec 129) := by
  rw [evolve, ref23_phase0]
  rfl
private theorem shield24_phase0 (tail : BitVec 15) :
    ((evolve (initial0 tail) 24 ^^^ (267293541749256404754703528774881041762 : BitVec 129)) &&& 65535) = 0 := by
  have h : ∀ i, i < 16 → (evolve (initial0 tail) 24).getLsbD i = (evolve (initial0 (0 : BitVec 15)) 24).getLsbD i := fun i hi => causal (seed_agree (w := 129) 6070469437154461503726746715846665 114 tail) 24 i (by omega)
  calc
    _ = ((evolve (initial0 (0 : BitVec 15)) 24 ^^^ (267293541749256404754703528774881041762 : BitVec 129)) &&& 65535) :=
      xor_mask_congr (k := 16) _ _ _ h
    _ = 0 := by rw [ref24_phase0]; rfl
private theorem ref25_phase0 : evolve (initial0 (0 : BitVec 15)) 25 = (10085941912166883652140732578996891 : BitVec 129) := by
  rw [evolve, ref24_phase0]
  rfl
private theorem shield25_phase0 (tail : BitVec 15) :
    ((evolve (initial0 tail) 25 ^^^ (425151166076909104464876440107049788059 : BitVec 129)) &&& 32767) = 0 := by
  have h : ∀ i, i < 15 → (evolve (initial0 tail) 25).getLsbD i = (evolve (initial0 (0 : BitVec 15)) 25).getLsbD i := fun i hi => causal (seed_agree (w := 129) 6070469437154461503726746715846665 114 tail) 25 i (by omega)
  calc
    _ = ((evolve (initial0 (0 : BitVec 15)) 25 ^^^ (425151166076909104464876440107049788059 : BitVec 129)) &&& 32767) :=
      xor_mask_congr (k := 15) _ _ _ h
    _ = 0 := by rw [ref25_phase0]; rfl

set_option maxRecDepth 10000 in
private theorem compactResult_phase0 :
    CarrierAbstract.search (w:=129) (2968378855019621686 : BitVec 64) 15 114 6070469437154461503726746715846665 = true := by
  decide +kernel

private theorem carrier_phase0 (tail : BitVec 15) :
    (evolve (initial0 tail) 25).extractLsb' 15 64 = 2968378855019621686 := by
  apply CarrierAbstract.search_sound 15 114 (6070469437154461503726746715846665 : BitVec 129) _ _ _ compactResult_phase0
  intro i hi
  simp only [initial0, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  simp [show ¬ 114 ≤ i by omega]
theorem quarter0 (tail : BitVec 15) : trace0 tail = true := by
  simp only [trace0, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨shield0_phase0 tail, shield1_phase0 tail⟩, shield2_phase0 tail⟩, shield3_phase0 tail⟩, shield4_phase0 tail⟩, shield5_phase0 tail⟩, shield6_phase0 tail⟩, shield7_phase0 tail⟩, shield8_phase0 tail⟩, shield9_phase0 tail⟩, shield10_phase0 tail⟩, shield11_phase0 tail⟩, shield12_phase0 tail⟩, shield13_phase0 tail⟩, shield14_phase0 tail⟩, shield15_phase0 tail⟩, shield16_phase0 tail⟩, shield17_phase0 tail⟩, shield18_phase0 tail⟩, shield19_phase0 tail⟩, shield20_phase0 tail⟩, shield21_phase0 tail⟩, shield22_phase0 tail⟩, shield23_phase0 tail⟩, shield24_phase0 tail⟩, shield25_phase0 tail⟩, carrier_phase0 tail⟩
end Ruliology.CellularAutomata.Rule30CarrierAbsorption.QuarterVerification
end

/- Dependency slice of CompactPhase1.lean -/
section
namespace Ruliology.CellularAutomata.Rule30CarrierAbsorption.QuarterVerification
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def initial1 (tail : BitVec 15) : BitVec 129 :=
  (3342097476340206949059431263926281 : BitVec 129) ||| (tail.setWidth 129 <<< 114)

def trace1 (tail : BitVec 15) : Bool :=
  let x0 := initial1 tail
  let x1 := dstep x0
  let x2 := dstep x1
  let x3 := dstep x2
  let x4 := dstep x3
  let x5 := dstep x4
  let x6 := dstep x5
  let x7 := dstep x6
  let x8 := dstep x7
  let x9 := dstep x8
  let x10 := dstep x9
  let x11 := dstep x10
  let x12 := dstep x11
  let x13 := dstep x12
  let x14 := dstep x13
  let x15 := dstep x14
  let x16 := dstep x15
  let x17 := dstep x16
  let x18 := dstep x17
  let x19 := dstep x18
  let x20 := dstep x19
  let x21 := dstep x20
  let x22 := dstep x21
  let x23 := dstep x22
  let x24 := dstep x23
  let x25 := dstep x24
  (((x0 ^^^ (368016415958616221077213383241673766921 : BitVec 129)) &&& (1099511627775 : BitVec 129)) == 0) &&
  (((x1 ^^^ (291945240590393827179083507828821607951 : BitVec 129)) &&& (549755813887 : BitVec 129)) == 0) &&
  (((x2 ^^^ (388609433155148692092064900235987744136 : BitVec 129)) &&& (274877906943 : BitVec 129)) == 0) &&
  (((x3 ^^^ (339475196623882564006007330701126306414 : BitVec 129)) &&& (137438953471 : BitVec 129)) == 0) &&
  (((x4 ^^^ (511253923752651658289719872944736398801 : BitVec 129)) &&& (68719476735 : BitVec 129)) == 0) &&
  (((x5 ^^^ (128852444297147960145967610363834634797 : BitVec 129)) &&& (34359738367 : BitVec 129)) == 0) &&
  (((x6 ^^^ (457981960780470484992776555513826672562 : BitVec 129)) &&& (17179869183 : BitVec 129)) == 0) &&
  (((x7 ^^^ (221872392301422060910710206479244443727 : BitVec 129)) &&& (8589934591 : BitVec 129)) == 0) &&
  (((x8 ^^^ (293867723197519836652420418039963594872 : BitVec 129)) &&& (4294967295 : BitVec 129)) == 0) &&
  (((x9 ^^^ (386616529873681829029522342433756261446 : BitVec 129)) &&& (2147483647 : BitVec 129)) == 0) &&
  (((x10 ^^^ (674107371465429731267811001018401182581 : BitVec 129)) &&& (1073741823 : BitVec 129)) == 0) &&
  (((x11 ^^^ (6642986969951704757263694376672652938 : BitVec 129)) &&& (536870911 : BitVec 129)) == 0) &&
  (((x12 ^^^ (350254820535306754240991668047140655469 : BitVec 129)) &&& (268435455 : BitVec 129)) == 0) &&
  (((x13 ^^^ (261032017034379245308466369792931265938 : BitVec 129)) &&& (134217727 : BitVec 129)) == 0) &&
  (((x14 ^^^ (413849670727622633432183222106882703999 : BitVec 129)) &&& (67108863 : BitVec 129)) == 0) &&
  (((x15 ^^^ (309247584054527912439115699729099490240 : BitVec 129)) &&& (33554431 : BitVec 129)) == 0) &&
  (((x16 ^^^ (370673303621946924529181880015904399920 : BitVec 129)) &&& (16777215 : BitVec 129)) == 0) &&
  (((x17 ^^^ (628905834830299361655243504102454500268 : BitVec 129)) &&& (8388607 : BitVec 129)) == 0) &&
  (((x18 ^^^ (53143895759613638058109555013381223507 : BitVec 129)) &&& (4194303 : BitVec 129)) == 0) &&
  (((x19 ^^^ (79779628914946326220936484922979552110 : BitVec 129)) &&& (2097151 : BitVec 129)) == 0) &&
  (((x20 ^^^ (46561934749403181687483313752840858769 : BitVec 129)) &&& (1048575 : BitVec 129)) == 0) &&
  (((x21 ^^^ (588538430453473359750468917400915940349 : BitVec 129)) &&& (524287 : BitVec 129)) == 0) &&
  (((x22 ^^^ (432286470910592518732677953242186653186 : BitVec 129)) &&& (262143 : BitVec 129)) == 0) &&
  (((x23 ^^^ (243127493608067688526458180673089507715 : BitVec 129)) &&& (131071 : BitVec 129)) == 0) &&
  (((x24 ^^^ (267293541749256404754703528774881041762 : BitVec 129)) &&& (65535 : BitVec 129)) == 0) &&
  (((x25 ^^^ (425151166076909104464876440107049788059 : BitVec 129)) &&& (32767 : BitVec 129)) == 0) &&
  (x25.extractLsb' 15 64 == (6733732640486166110 : BitVec 64))


private theorem ref0_phase1 : evolve (initial1 (0 : BitVec 15)) 0 = (3342097476340206949059431263926281 : BitVec 129) := by
  rfl
private theorem shield0_phase1 (tail : BitVec 15) :
    ((evolve (initial1 tail) 0 ^^^ (368016415958616221077213383241673766921 : BitVec 129)) &&& 1099511627775) = 0 := by
  have h : ∀ i, i < 40 → (evolve (initial1 tail) 0).getLsbD i = (evolve (initial1 (0 : BitVec 15)) 0).getLsbD i := fun i hi => causal (seed_agree (w := 129) 3342097476340206949059431263926281 114 tail) 0 i (by omega)
  calc
    _ = ((evolve (initial1 (0 : BitVec 15)) 0 ^^^ (368016415958616221077213383241673766921 : BitVec 129)) &&& 1099511627775) :=
      xor_mask_congr (k := 40) _ _ _ h
    _ = 0 := by rw [ref0_phase1]; rfl
private theorem ref1_phase1 : evolve (initial1 (0 : BitVec 15)) 1 = (4537312264507011786088388582196751 : BitVec 129) := by
  rw [evolve, ref0_phase1]
  rfl
private theorem shield1_phase1 (tail : BitVec 15) :
    ((evolve (initial1 tail) 1 ^^^ (291945240590393827179083507828821607951 : BitVec 129)) &&& 549755813887) = 0 := by
  have h : ∀ i, i < 39 → (evolve (initial1 tail) 1).getLsbD i = (evolve (initial1 (0 : BitVec 15)) 1).getLsbD i := fun i hi => causal (seed_agree (w := 129) 3342097476340206949059431263926281 114 tail) 1 i (by omega)
  calc
    _ = ((evolve (initial1 (0 : BitVec 15)) 1 ^^^ (291945240590393827179083507828821607951 : BitVec 129)) &&& 549755813887) :=
      xor_mask_congr (k := 39) _ _ _ h
    _ = 0 := by rw [ref1_phase1]; rfl
private theorem ref2_phase1 : evolve (initial1 (0 : BitVec 15)) 2 = (3251172635301302445146766853764488 : BitVec 129) := by
  rw [evolve, ref1_phase1]
  rfl
private theorem shield2_phase1 (tail : BitVec 15) :
    ((evolve (initial1 tail) 2 ^^^ (388609433155148692092064900235987744136 : BitVec 129)) &&& 274877906943) = 0 := by
  have h : ∀ i, i < 38 → (evolve (initial1 tail) 2).getLsbD i = (evolve (initial1 (0 : BitVec 15)) 2).getLsbD i := fun i hi => causal (seed_agree (w := 129) 3342097476340206949059431263926281 114 tail) 2 i (by omega)
  calc
    _ = ((evolve (initial1 (0 : BitVec 15)) 2 ^^^ (388609433155148692092064900235987744136 : BitVec 129)) &&& 274877906943) :=
      xor_mask_congr (k := 38) _ _ _ h
    _ = 0 := by rw [ref2_phase1]; rfl
private theorem ref3_phase1 : evolve (initial1 (0 : BitVec 15)) 3 = (4390863650449762697254089505278574 : BitVec 129) := by
  rw [evolve, ref2_phase1]
  rfl
private theorem shield3_phase1 (tail : BitVec 15) :
    ((evolve (initial1 tail) 3 ^^^ (339475196623882564006007330701126306414 : BitVec 129)) &&& 137438953471) = 0 := by
  have h : ∀ i, i < 37 → (evolve (initial1 tail) 3).getLsbD i = (evolve (initial1 (0 : BitVec 15)) 3).getLsbD i := fun i hi => causal (seed_agree (w := 129) 3342097476340206949059431263926281 114 tail) 3 i (by omega)
  calc
    _ = ((evolve (initial1 (0 : BitVec 15)) 3 ^^^ (339475196623882564006007330701126306414 : BitVec 129)) &&& 137438953471) :=
      xor_mask_congr (k := 37) _ _ _ h
    _ = 0 := by rw [ref3_phase1]; rfl
private theorem ref4_phase1 : evolve (initial1 (0 : BitVec 15)) 4 = (3372208821986451082336858421685713 : BitVec 129) := by
  rw [evolve, ref3_phase1]
  rfl
private theorem shield4_phase1 (tail : BitVec 15) :
    ((evolve (initial1 tail) 4 ^^^ (511253923752651658289719872944736398801 : BitVec 129)) &&& 68719476735) = 0 := by
  have h : ∀ i, i < 36 → (evolve (initial1 tail) 4).getLsbD i = (evolve (initial1 (0 : BitVec 15)) 4).getLsbD i := fun i hi => causal (seed_agree (w := 129) 3342097476340206949059431263926281 114 tail) 4 i (by omega)
  calc
    _ = ((evolve (initial1 (0 : BitVec 15)) 4 ^^^ (511253923752651658289719872944736398801 : BitVec 129)) &&& 68719476735) :=
      xor_mask_congr (k := 36) _ _ _ h
    _ = 0 := by rw [ref4_phase1]; rfl
private theorem ref5_phase1 : evolve (initial1 (0 : BitVec 15)) 5 = (4501641407281011556637809202532909 : BitVec 129) := by
  rw [evolve, ref4_phase1]
  rfl
private theorem shield5_phase1 (tail : BitVec 15) :
    ((evolve (initial1 tail) 5 ^^^ (128852444297147960145967610363834634797 : BitVec 129)) &&& 34359738367) = 0 := by
  have h : ∀ i, i < 35 → (evolve (initial1 tail) 5).getLsbD i = (evolve (initial1 (0 : BitVec 15)) 5).getLsbD i := fun i hi => causal (seed_agree (w := 129) 3342097476340206949059431263926281 114 tail) 5 i (by omega)
  calc
    _ = ((evolve (initial1 (0 : BitVec 15)) 5 ^^^ (128852444297147960145967610363834634797 : BitVec 129)) &&& 34359738367) :=
      xor_mask_congr (k := 35) _ _ _ h
    _ = 0 := by rw [ref5_phase1]; rfl
private theorem ref6_phase1 : evolve (initial1 (0 : BitVec 15)) 6 = (3286962947941880097733310131896242 : BitVec 129) := by
  rw [evolve, ref5_phase1]
  rfl
private theorem shield6_phase1 (tail : BitVec 15) :
    ((evolve (initial1 tail) 6 ^^^ (457981960780470484992776555513826672562 : BitVec 129)) &&& 17179869183) = 0 := by
  have h : ∀ i, i < 34 → (evolve (initial1 tail) 6).getLsbD i = (evolve (initial1 (0 : BitVec 15)) 6).getLsbD i := fun i hi => causal (seed_agree (w := 129) 3342097476340206949059431263926281 114 tail) 6 i (by omega)
  calc
    _ = ((evolve (initial1 (0 : BitVec 15)) 6 ^^^ (457981960780470484992776555513826672562 : BitVec 129)) &&& 17179869183) :=
      xor_mask_congr (k := 34) _ _ _ h
    _ = 0 := by rw [ref6_phase1]; rfl
private theorem ref7_phase1 : evolve (initial1 (0 : BitVec 15)) 7 = (4452680170313145319194160756146255 : BitVec 129) := by
  rw [evolve, ref6_phase1]
  rfl
private theorem shield7_phase1 (tail : BitVec 15) :
    ((evolve (initial1 tail) 7 ^^^ (221872392301422060910710206479244443727 : BitVec 129)) &&& 8589934591) = 0 := by
  have h : ∀ i, i < 33 → (evolve (initial1 tail) 7).getLsbD i = (evolve (initial1 (0 : BitVec 15)) 7).getLsbD i := fun i hi => causal (seed_agree (w := 129) 3342097476340206949059431263926281 114 tail) 7 i (by omega)
  calc
    _ = ((evolve (initial1 (0 : BitVec 15)) 7 ^^^ (221872392301422060910710206479244443727 : BitVec 129)) &&& 8589934591) :=
      xor_mask_congr (k := 33) _ _ _ h
    _ = 0 := by rw [ref7_phase1]; rfl
private theorem ref8_phase1 : evolve (initial1 (0 : BitVec 15)) 8 = (3335092006967350286960909149679736 : BitVec 129) := by
  rw [evolve, ref7_phase1]
  rfl
private theorem shield8_phase1 (tail : BitVec 15) :
    ((evolve (initial1 tail) 8 ^^^ (293867723197519836652420418039963594872 : BitVec 129)) &&& 4294967295) = 0 := by
  have h : ∀ i, i < 32 → (evolve (initial1 tail) 8).getLsbD i = (evolve (initial1 (0 : BitVec 15)) 8).getLsbD i := fun i hi => causal (seed_agree (w := 129) 3342097476340206949059431263926281 114 tail) 8 i (by omega)
  calc
    _ = ((evolve (initial1 (0 : BitVec 15)) 8 ^^^ (293867723197519836652420418039963594872 : BitVec 129)) &&& 4294967295) :=
      xor_mask_congr (k := 32) _ _ _ h
    _ = 0 := by rw [ref8_phase1]; rfl
private theorem ref9_phase1 : evolve (initial1 (0 : BitVec 15)) 9 = (4529411080269752781311399174057030 : BitVec 129) := by
  rw [evolve, ref8_phase1]
  rfl
private theorem shield9_phase1 (tail : BitVec 15) :
    ((evolve (initial1 tail) 9 ^^^ (386616529873681829029522342433756261446 : BitVec 129)) &&& 2147483647) = 0 := by
  have h : ∀ i, i < 31 → (evolve (initial1 tail) 9).getLsbD i = (evolve (initial1 (0 : BitVec 15)) 9).getLsbD i := fun i hi => causal (seed_agree (w := 129) 3342097476340206949059431263926281 114 tail) 9 i (by omega)
  calc
    _ = ((evolve (initial1 (0 : BitVec 15)) 9 ^^^ (386616529873681829029522342433756261446 : BitVec 129)) &&& 2147483647) :=
      xor_mask_congr (k := 31) _ _ _ h
    _ = 0 := by rw [ref9_phase1]; rfl
private theorem ref10_phase1 : evolve (initial1 (0 : BitVec 15)) 10 = (3258965013430811931255471869285237 : BitVec 129) := by
  rw [evolve, ref9_phase1]
  rfl
private theorem shield10_phase1 (tail : BitVec 15) :
    ((evolve (initial1 tail) 10 ^^^ (674107371465429731267811001018401182581 : BitVec 129)) &&& 1073741823) = 0 := by
  have h : ∀ i, i < 30 → (evolve (initial1 tail) 10).getLsbD i = (evolve (initial1 (0 : BitVec 15)) 10).getLsbD i := fun i hi => causal (seed_agree (w := 129) 3342097476340206949059431263926281 114 tail) 10 i (by omega)
  calc
    _ = ((evolve (initial1 (0 : BitVec 15)) 10 ^^^ (674107371465429731267811001018401182581 : BitVec 129)) &&& 1073741823) :=
      xor_mask_congr (k := 30) _ _ _ h
    _ = 0 := by rw [ref10_phase1]; rfl
private theorem ref11_phase1 : evolve (initial1 (0 : BitVec 15)) 11 = (4397644615806466596658175814626954 : BitVec 129) := by
  rw [evolve, ref10_phase1]
  rfl
private theorem shield11_phase1 (tail : BitVec 15) :
    ((evolve (initial1 tail) 11 ^^^ (6642986969951704757263694376672652938 : BitVec 129)) &&& 536870911) = 0 := by
  have h : ∀ i, i < 29 → (evolve (initial1 tail) 11).getLsbD i = (evolve (initial1 (0 : BitVec 15)) 11).getLsbD i := fun i hi => causal (seed_agree (w := 129) 3342097476340206949059431263926281 114 tail) 11 i (by omega)
  calc
    _ = ((evolve (initial1 (0 : BitVec 15)) 11 ^^^ (6642986969951704757263694376672652938 : BitVec 129)) &&& 536870911) :=
      xor_mask_congr (k := 29) _ _ _ h
    _ = 0 := by rw [ref11_phase1]; rfl
private theorem ref12_phase1 : evolve (initial1 (0 : BitVec 15)) 12 = (3380792913186026126424354929283437 : BitVec 129) := by
  rw [evolve, ref11_phase1]
  rfl
private theorem shield12_phase1 (tail : BitVec 15) :
    ((evolve (initial1 tail) 12 ^^^ (350254820535306754240991668047140655469 : BitVec 129)) &&& 268435455) = 0 := by
  have h : ∀ i, i < 28 → (evolve (initial1 tail) 12).getLsbD i = (evolve (initial1 (0 : BitVec 15)) 12).getLsbD i := fun i hi => causal (seed_agree (w := 129) 3342097476340206949059431263926281 114 tail) 12 i (by omega)
  calc
    _ = ((evolve (initial1 (0 : BitVec 15)) 12 ^^^ (350254820535306754240991668047140655469 : BitVec 129)) &&& 268435455) :=
      xor_mask_congr (k := 28) _ _ _ h
    _ = 0 := by rw [ref12_phase1]; rfl
private theorem ref13_phase1 : evolve (initial1 (0 : BitVec 15)) 13 = (4488786942417296757490587352169874 : BitVec 129) := by
  rw [evolve, ref12_phase1]
  rfl
private theorem shield13_phase1 (tail : BitVec 15) :
    ((evolve (initial1 tail) 13 ^^^ (261032017034379245308466369792931265938 : BitVec 129)) &&& 134217727) = 0 := by
  have h : ∀ i, i < 27 → (evolve (initial1 tail) 13).getLsbD i = (evolve (initial1 (0 : BitVec 15)) 13).getLsbD i := fun i hi => causal (seed_agree (w := 129) 3342097476340206949059431263926281 114 tail) 13 i (by omega)
  calc
    _ = ((evolve (initial1 (0 : BitVec 15)) 13 ^^^ (261032017034379245308466369792931265938 : BitVec 129)) &&& 134217727) :=
      xor_mask_congr (k := 27) _ _ _ h
    _ = 0 := by rw [ref13_phase1]; rfl
private theorem ref14_phase1 : evolve (initial1 (0 : BitVec 15)) 14 = (3299401009221155162485453372654207 : BitVec 129) := by
  rw [evolve, ref13_phase1]
  rfl
private theorem shield14_phase1 (tail : BitVec 15) :
    ((evolve (initial1 tail) 14 ^^^ (413849670727622633432183222106882703999 : BitVec 129)) &&& 67108863) = 0 := by
  have h : ∀ i, i < 26 → (evolve (initial1 tail) 14).getLsbD i = (evolve (initial1 (0 : BitVec 15)) 14).getLsbD i := fun i hi => causal (seed_agree (w := 129) 3342097476340206949059431263926281 114 tail) 14 i (by omega)
  calc
    _ = ((evolve (initial1 (0 : BitVec 15)) 14 ^^^ (413849670727622633432183222106882703999 : BitVec 129)) &&& 67108863) :=
      xor_mask_congr (k := 26) _ _ _ h
    _ = 0 := by rw [ref14_phase1]; rfl
private theorem ref15_phase1 : evolve (initial1 (0 : BitVec 15)) 15 = (4448462125795670683703349982888896 : BitVec 129) := by
  rw [evolve, ref14_phase1]
  rfl
private theorem shield15_phase1 (tail : BitVec 15) :
    ((evolve (initial1 tail) 15 ^^^ (309247584054527912439115699729099490240 : BitVec 129)) &&& 33554431) = 0 := by
  have h : ∀ i, i < 25 → (evolve (initial1 tail) 15).getLsbD i = (evolve (initial1 (0 : BitVec 15)) 15).getLsbD i := fun i hi => causal (seed_agree (w := 129) 3342097476340206949059431263926281 114 tail) 15 i (by omega)
  calc
    _ = ((evolve (initial1 (0 : BitVec 15)) 15 ^^^ (309247584054527912439115699729099490240 : BitVec 129)) &&& 33554431) :=
      xor_mask_congr (k := 25) _ _ _ h
    _ = 0 := by rw [ref15_phase1]; rfl
private theorem ref16_phase1 : evolve (initial1 (0 : BitVec 15)) 16 = (3340141540800968260371797486953008 : BitVec 129) := by
  rw [evolve, ref15_phase1]
  rfl
private theorem shield16_phase1 (tail : BitVec 15) :
    ((evolve (initial1 tail) 16 ^^^ (370673303621946924529181880015904399920 : BitVec 129)) &&& 16777215) = 0 := by
  have h : ∀ i, i < 24 → (evolve (initial1 tail) 16).getLsbD i = (evolve (initial1 (0 : BitVec 15)) 16).getLsbD i := fun i hi => causal (seed_agree (w := 129) 3342097476340206949059431263926281 114 tail) 16 i (by omega)
  calc
    _ = ((evolve (initial1 (0 : BitVec 15)) 16 ^^^ (370673303621946924529181880015904399920 : BitVec 129)) &&& 16777215) :=
      xor_mask_congr (k := 24) _ _ _ h
    _ = 0 := by rw [ref16_phase1]; rfl
private theorem ref17_phase1 : evolve (initial1 (0 : BitVec 15)) 17 = (4539566548443305817464244174756780 : BitVec 129) := by
  rw [evolve, ref16_phase1]
  rfl
private theorem shield17_phase1 (tail : BitVec 15) :
    ((evolve (initial1 tail) 17 ^^^ (628905834830299361655243504102454500268 : BitVec 129)) &&& 8388607) = 0 := by
  have h : ∀ i, i < 23 → (evolve (initial1 tail) 17).getLsbD i = (evolve (initial1 (0 : BitVec 15)) 17).getLsbD i := fun i hi => causal (seed_agree (w := 129) 3342097476340206949059431263926281 114 tail) 17 i (by omega)
  calc
    _ = ((evolve (initial1 (0 : BitVec 15)) 17 ^^^ (628905834830299361655243504102454500268 : BitVec 129)) &&& 8388607) :=
      xor_mask_congr (k := 23) _ _ _ h
    _ = 0 := by rw [ref17_phase1]; rfl
private theorem ref18_phase1 : evolve (initial1 (0 : BitVec 15)) 18 = (3248798911849604297755787282576467 : BitVec 129) := by
  rw [evolve, ref17_phase1]
  rfl
private theorem shield18_phase1 (tail : BitVec 15) :
    ((evolve (initial1 tail) 18 ^^^ (53143895759613638058109555013381223507 : BitVec 129)) &&& 4194303) = 0 := by
  have h : ∀ i, i < 22 → (evolve (initial1 tail) 18).getLsbD i = (evolve (initial1 (0 : BitVec 15)) 18).getLsbD i := fun i hi => causal (seed_agree (w := 129) 3342097476340206949059431263926281 114 tail) 18 i (by omega)
  calc
    _ = ((evolve (initial1 (0 : BitVec 15)) 18 ^^^ (53143895759613638058109555013381223507 : BitVec 129)) &&& 4194303) :=
      xor_mask_congr (k := 22) _ _ _ h
    _ = 0 := by rw [ref18_phase1]; rfl
private theorem ref19_phase1 : evolve (initial1 (0 : BitVec 15)) 19 = (4384997953276575394047249158015854 : BitVec 129) := by
  rw [evolve, ref18_phase1]
  rfl
private theorem shield19_phase1 (tail : BitVec 15) :
    ((evolve (initial1 tail) 19 ^^^ (79779628914946326220936484922979552110 : BitVec 129)) &&& 2097151) = 0 := by
  have h : ∀ i, i < 21 → (evolve (initial1 tail) 19).getLsbD i = (evolve (initial1 (0 : BitVec 15)) 19).getLsbD i := fun i hi => causal (seed_agree (w := 129) 3342097476340206949059431263926281 114 tail) 19 i (by omega)
  calc
    _ = ((evolve (initial1 (0 : BitVec 15)) 19 ^^^ (79779628914946326220936484922979552110 : BitVec 129)) &&& 2097151) :=
      xor_mask_congr (k := 21) _ _ _ h
    _ = 0 := by rw [ref19_phase1]; rfl
private theorem ref20_phase1 : evolve (initial1 (0 : BitVec 15)) 20 = (3370666827165231725928022385093777 : BitVec 129) := by
  rw [evolve, ref19_phase1]
  rfl
private theorem shield20_phase1 (tail : BitVec 15) :
    ((evolve (initial1 tail) 20 ^^^ (46561934749403181687483313752840858769 : BitVec 129)) &&& 1048575) = 0 := by
  have h : ∀ i, i < 20 → (evolve (initial1 tail) 20).getLsbD i = (evolve (initial1 (0 : BitVec 15)) 20).getLsbD i := fun i hi => causal (seed_agree (w := 129) 3342097476340206949059431263926281 114 tail) 20 i (by omega)
  calc
    _ = ((evolve (initial1 (0 : BitVec 15)) 20 ^^^ (46561934749403181687483313752840858769 : BitVec 129)) &&& 1048575) :=
      xor_mask_congr (k := 20) _ _ _ h
    _ = 0 := by rw [ref20_phase1]; rfl
private theorem ref21_phase1 : evolve (initial1 (0 : BitVec 15)) 21 = (4496375273768644044501497743938557 : BitVec 129) := by
  rw [evolve, ref20_phase1]
  rfl
private theorem shield21_phase1 (tail : BitVec 15) :
    ((evolve (initial1 tail) 21 ^^^ (588538430453473359750468917400915940349 : BitVec 129)) &&& 524287) = 0 := by
  have h : ∀ i, i < 19 → (evolve (initial1 tail) 21).getLsbD i = (evolve (initial1 (0 : BitVec 15)) 21).getLsbD i := fun i hi => causal (seed_agree (w := 129) 3342097476340206949059431263926281 114 tail) 21 i (by omega)
  calc
    _ = ((evolve (initial1 (0 : BitVec 15)) 21 ^^^ (588538430453473359750468917400915940349 : BitVec 129)) &&& 524287) :=
      xor_mask_congr (k := 19) _ _ _ h
    _ = 0 := by rw [ref21_phase1]; rfl
private theorem ref22_phase1 : evolve (initial1 (0 : BitVec 15)) 22 = (3291782560643824609442366876294658 : BitVec 129) := by
  rw [evolve, ref21_phase1]
  rfl
private theorem shield22_phase1 (tail : BitVec 15) :
    ((evolve (initial1 tail) 22 ^^^ (432286470910592518732677953242186653186 : BitVec 129)) &&& 262143) = 0 := by
  have h : ∀ i, i < 18 → (evolve (initial1 tail) 22).getLsbD i = (evolve (initial1 (0 : BitVec 15)) 22).getLsbD i := fun i hi => causal (seed_agree (w := 129) 3342097476340206949059431263926281 114 tail) 22 i (by omega)
  calc
    _ = ((evolve (initial1 (0 : BitVec 15)) 22 ^^^ (432286470910592518732677953242186653186 : BitVec 129)) &&& 262143) :=
      xor_mask_congr (k := 18) _ _ _ h
    _ = 0 := by rw [ref22_phase1]; rfl
private theorem ref23_phase1 : evolve (initial1 (0 : BitVec 15)) 23 = (4461752179756931270058839680160131 : BitVec 129) := by
  rw [evolve, ref22_phase1]
  rfl
private theorem shield23_phase1 (tail : BitVec 15) :
    ((evolve (initial1 tail) 23 ^^^ (243127493608067688526458180673089507715 : BitVec 129)) &&& 131071) = 0 := by
  have h : ∀ i, i < 17 → (evolve (initial1 tail) 23).getLsbD i = (evolve (initial1 (0 : BitVec 15)) 23).getLsbD i := fun i hi => causal (seed_agree (w := 129) 3342097476340206949059431263926281 114 tail) 23 i (by omega)
  calc
    _ = ((evolve (initial1 (0 : BitVec 15)) 23 ^^^ (243127493608067688526458180673089507715 : BitVec 129)) &&& 131071) :=
      xor_mask_congr (k := 17) _ _ _ h
    _ = 0 := by rw [ref23_phase1]; rfl
private theorem ref24_phase1 : evolve (initial1 (0 : BitVec 15)) 24 = (3326703011488922903073512825740642 : BitVec 129) := by
  rw [evolve, ref23_phase1]
  rfl
private theorem shield24_phase1 (tail : BitVec 15) :
    ((evolve (initial1 tail) 24 ^^^ (267293541749256404754703528774881041762 : BitVec 129)) &&& 65535) = 0 := by
  have h : ∀ i, i < 16 → (evolve (initial1 tail) 24).getLsbD i = (evolve (initial1 (0 : BitVec 15)) 24).getLsbD i := fun i hi => causal (seed_agree (w := 129) 3342097476340206949059431263926281 114 tail) 24 i (by omega)
  calc
    _ = ((evolve (initial1 (0 : BitVec 15)) 24 ^^^ (267293541749256404754703528774881041762 : BitVec 129)) &&& 65535) :=
      xor_mask_congr (k := 16) _ _ _ h
    _ = 0 := by rw [ref24_phase1]; rfl
private theorem ref25_phase1 : evolve (initial1 (0 : BitVec 15)) 25 = (4523581133790950884171848853955227 : BitVec 129) := by
  rw [evolve, ref24_phase1]
  rfl
private theorem shield25_phase1 (tail : BitVec 15) :
    ((evolve (initial1 tail) 25 ^^^ (425151166076909104464876440107049788059 : BitVec 129)) &&& 32767) = 0 := by
  have h : ∀ i, i < 15 → (evolve (initial1 tail) 25).getLsbD i = (evolve (initial1 (0 : BitVec 15)) 25).getLsbD i := fun i hi => causal (seed_agree (w := 129) 3342097476340206949059431263926281 114 tail) 25 i (by omega)
  calc
    _ = ((evolve (initial1 (0 : BitVec 15)) 25 ^^^ (425151166076909104464876440107049788059 : BitVec 129)) &&& 32767) :=
      xor_mask_congr (k := 15) _ _ _ h
    _ = 0 := by rw [ref25_phase1]; rfl

set_option maxRecDepth 10000 in
private theorem compactResult_phase1 :
    CarrierAbstract.search (w:=129) (6733732640486166110 : BitVec 64) 15 114 3342097476340206949059431263926281 = true := by
  decide +kernel

private theorem carrier_phase1 (tail : BitVec 15) :
    (evolve (initial1 tail) 25).extractLsb' 15 64 = 6733732640486166110 := by
  apply CarrierAbstract.search_sound 15 114 (3342097476340206949059431263926281 : BitVec 129) _ _ _ compactResult_phase1
  intro i hi
  simp only [initial1, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  simp [show ¬ 114 ≤ i by omega]
theorem quarter1 (tail : BitVec 15) : trace1 tail = true := by
  simp only [trace1, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨shield0_phase1 tail, shield1_phase1 tail⟩, shield2_phase1 tail⟩, shield3_phase1 tail⟩, shield4_phase1 tail⟩, shield5_phase1 tail⟩, shield6_phase1 tail⟩, shield7_phase1 tail⟩, shield8_phase1 tail⟩, shield9_phase1 tail⟩, shield10_phase1 tail⟩, shield11_phase1 tail⟩, shield12_phase1 tail⟩, shield13_phase1 tail⟩, shield14_phase1 tail⟩, shield15_phase1 tail⟩, shield16_phase1 tail⟩, shield17_phase1 tail⟩, shield18_phase1 tail⟩, shield19_phase1 tail⟩, shield20_phase1 tail⟩, shield21_phase1 tail⟩, shield22_phase1 tail⟩, shield23_phase1 tail⟩, shield24_phase1 tail⟩, shield25_phase1 tail⟩, carrier_phase1 tail⟩
end Ruliology.CellularAutomata.Rule30CarrierAbsorption.QuarterVerification
end

/- Dependency slice of CompactPhase2.lean -/
section
namespace Ruliology.CellularAutomata.Rule30CarrierAbsorption.QuarterVerification
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def initial2 (tail : BitVec 17) : BitVec 131 :=
  (7581508952626510950310816936654857 : BitVec 131) ||| (tail.setWidth 131 <<< 114)

def trace2 (tail : BitVec 17) : Bool :=
  let x0 := initial2 tail
  let x1 := dstep x0
  let x2 := dstep x1
  let x3 := dstep x2
  let x4 := dstep x3
  let x5 := dstep x4
  let x6 := dstep x5
  let x7 := dstep x6
  let x8 := dstep x7
  let x9 := dstep x8
  let x10 := dstep x9
  let x11 := dstep x10
  let x12 := dstep x11
  let x13 := dstep x12
  let x14 := dstep x13
  let x15 := dstep x14
  let x16 := dstep x15
  let x17 := dstep x16
  let x18 := dstep x17
  let x19 := dstep x18
  let x20 := dstep x19
  let x21 := dstep x20
  let x22 := dstep x21
  let x23 := dstep x22
  let x24 := dstep x23
  let x25 := dstep x24
  (((x0 ^^^ (1729145883642370074930711812968746612745 : BitVec 131)) &&& (1099511627775 : BitVec 131)) == 0) &&
  (((x1 ^^^ (972509974432270754105832722692358030863 : BitVec 131)) &&& (549755813887 : BitVec 131)) == 0) &&
  (((x2 ^^^ (1069174166997025619018814115099524167048 : BitVec 131)) &&& (274877906943 : BitVec 131)) == 0) &&
  (((x3 ^^^ (1700604664307636417859505760428199152238 : BitVec 131)) &&& (137438953471 : BitVec 131)) == 0) &&
  (((x4 ^^^ (2552948125278282439069967517535345667537 : BitVec 131)) &&& (68719476735 : BitVec 131)) == 0) &&
  (((x5 ^^^ (1489981911980901813999466040090907480621 : BitVec 131)) &&& (34359738367 : BitVec 131)) == 0) &&
  (((x6 ^^^ (2499676162306101265773024200104435941298 : BitVec 131)) &&& (17179869183 : BitVec 131)) == 0) &&
  (((x7 ^^^ (221872392301422060910710206479244443727 : BitVec 131)) &&& (8589934591 : BitVec 131)) == 0) &&
  (((x8 ^^^ (2335561924723150617432668062630572863608 : BitVec 131)) &&& (4294967295 : BitVec 131)) == 0) &&
  (((x9 ^^^ (386616529873681829029522342433756261446 : BitVec 131)) &&& (2147483647 : BitVec 131)) == 0) &&
  (((x10 ^^^ (2715801572991060512048058645609010451317 : BitVec 131)) &&& (1073741823 : BitVec 131)) == 0) &&
  (((x11 ^^^ (1367772454653705558610762124103745498762 : BitVec 131)) &&& (536870911 : BitVec 131)) == 0) &&
  (((x12 ^^^ (1030819554377183681167740882910677078381 : BitVec 131)) &&& (268435455 : BitVec 131)) == 0) &&
  (((x13 ^^^ (941596750876256172235215584656467688850 : BitVec 131)) &&& (134217727 : BitVec 131)) == 0) &&
  (((x14 ^^^ (1774979138411376487285681651833955549823 : BitVec 131)) &&& (67108863 : BitVec 131)) == 0) &&
  (((x15 ^^^ (2350941785580158693219363344319708758976 : BitVec 131)) &&& (33554431 : BitVec 131)) == 0) &&
  (((x16 ^^^ (370673303621946924529181880015904399920 : BitVec 131)) &&& (16777215 : BitVec 131)) == 0) &&
  (((x17 ^^^ (2670600036355930142435491148693063769004 : BitVec 131)) &&& (8388607 : BitVec 131)) == 0) &&
  (((x18 ^^^ (53143895759613638058109555013381223507 : BitVec 131)) &&& (4194303 : BitVec 131)) == 0) &&
  (((x19 ^^^ (79779628914946326220936484922979552110 : BitVec 131)) &&& (2097151 : BitVec 131)) == 0) &&
  (((x20 ^^^ (2088256136275033962467730958343450127505 : BitVec 131)) &&& (1048575 : BitVec 131)) == 0) &&
  (((x21 ^^^ (588538430453473359750468917400915940349 : BitVec 131)) &&& (524287 : BitVec 131)) == 0) &&
  (((x22 ^^^ (2473980672436223299512925597832795921922 : BitVec 131)) &&& (262143 : BitVec 131)) == 0) &&
  (((x23 ^^^ (243127493608067688526458180673089507715 : BitVec 131)) &&& (131071 : BitVec 131)) == 0) &&
  (((x24 ^^^ (2308987743274887185534951173365490310498 : BitVec 131)) &&& (65535 : BitVec 131)) == 0) &&
  (((x25 ^^^ (425151166076909104464876440107049788059 : BitVec 131)) &&& (32767 : BitVec 131)) == 0) &&
  (x25.extractLsb' 15 66 == (54669702577232915766 : BitVec 66))


private theorem ref0_phase2 : evolve (initial2 (0 : BitVec 17)) 0 = (7581508952626510950310816936654857 : BitVec 131) := by
  rfl
private theorem shield0_phase2 (tail : BitVec 17) :
    ((evolve (initial2 tail) 0 ^^^ (1729145883642370074930711812968746612745 : BitVec 131)) &&& 1099511627775) = 0 := by
  have h : ∀ i, i < 40 → (evolve (initial2 tail) 0).getLsbD i = (evolve (initial2 (0 : BitVec 17)) 0).getLsbD i := fun i hi => causal (seed_agree (w := 131) 7581508952626510950310816936654857 114 tail) 0 i (by omega)
  calc
    _ = ((evolve (initial2 (0 : BitVec 17)) 0 ^^^ (1729145883642370074930711812968746612745 : BitVec 131)) &&& 1099511627775) :=
      xor_mask_congr (k := 40) _ _ _ h
    _ = 0 := by rw [ref0_phase2]; rfl
private theorem ref1_phase2 : evolve (initial2 (0 : BitVec 17)) 1 = (7995950918112533963348265304606223 : BitVec 131) := by
  rw [evolve, ref0_phase2]
  rfl
private theorem shield1_phase2 (tail : BitVec 17) :
    ((evolve (initial2 tail) 1 ^^^ (972509974432270754105832722692358030863 : BitVec 131)) &&& 549755813887) = 0 := by
  have h : ∀ i, i < 39 → (evolve (initial2 tail) 1).getLsbD i = (evolve (initial2 (0 : BitVec 17)) 1).getLsbD i := fun i hi => causal (seed_agree (w := 131) 7581508952626510950310816936654857 114 tail) 1 i (by omega)
  calc
    _ = ((evolve (initial2 (0 : BitVec 17)) 1 ^^^ (972509974432270754105832722692358030863 : BitVec 131)) &&& 549755813887) :=
      xor_mask_congr (k := 39) _ _ _ h
    _ = 0 := by rw [ref1_phase2]; rfl
private theorem ref2_phase2 : evolve (initial2 (0 : BitVec 17)) 2 = (7416140127994982750042633807295880 : BitVec 131) := by
  rw [evolve, ref1_phase2]
  rfl
private theorem shield2_phase2 (tail : BitVec 17) :
    ((evolve (initial2 tail) 2 ^^^ (1069174166997025619018814115099524167048 : BitVec 131)) &&& 274877906943) = 0 := by
  have h : ∀ i, i < 38 → (evolve (initial2 tail) 2).getLsbD i = (evolve (initial2 (0 : BitVec 17)) 2).getLsbD i := fun i hi => causal (seed_agree (w := 131) 7581508952626510950310816936654857 114 tail) 2 i (by omega)
  calc
    _ = ((evolve (initial2 (0 : BitVec 17)) 2 ^^^ (1069174166997025619018814115099524167048 : BitVec 131)) &&& 274877906943) :=
      xor_mask_congr (k := 38) _ _ _ h
    _ = 0 := by rw [ref2_phase2]; rfl
private theorem ref3_phase2 : evolve (initial2 (0 : BitVec 17)) 3 = (8161107327347453395070645624015470 : BitVec 131) := by
  rw [evolve, ref2_phase2]
  rfl
private theorem shield3_phase2 (tail : BitVec 17) :
    ((evolve (initial2 tail) 3 ^^^ (1700604664307636417859505760428199152238 : BitVec 131)) &&& 137438953471) = 0 := by
  have h : ∀ i, i < 37 → (evolve (initial2 tail) 3).getLsbD i = (evolve (initial2 (0 : BitVec 17)) 3).getLsbD i := fun i hi => causal (seed_agree (w := 131) 7581508952626510950310816936654857 114 tail) 3 i (by omega)
  calc
    _ = ((evolve (initial2 (0 : BitVec 17)) 3 ^^^ (1700604664307636417859505760428199152238 : BitVec 131)) &&& 137438953471) :=
      xor_mask_congr (k := 37) _ _ _ h
    _ = 0 := by rw [ref3_phase2]; rfl
private theorem ref4_phase2 : evolve (initial2 (0 : BitVec 17)) 4 = (7785938461331466908793747312569809 : BitVec 131) := by
  rw [evolve, ref3_phase2]
  rfl
private theorem shield4_phase2 (tail : BitVec 17) :
    ((evolve (initial2 tail) 4 ^^^ (2552948125278282439069967517535345667537 : BitVec 131)) &&& 68719476735) = 0 := by
  have h : ∀ i, i < 36 → (evolve (initial2 tail) 4).getLsbD i = (evolve (initial2 (0 : BitVec 17)) 4).getLsbD i := fun i hi => causal (seed_agree (w := 131) 7581508952626510950310816936654857 114 tail) 4 i (by omega)
  calc
    _ = ((evolve (initial2 (0 : BitVec 17)) 4 ^^^ (2552948125278282439069967517535345667537 : BitVec 131)) &&& 68719476735) :=
      xor_mask_congr (k := 36) _ _ _ h
    _ = 0 := by rw [ref4_phase2]; rfl
private theorem ref5_phase2 : evolve (initial2 (0 : BitVec 17)) 5 = (7790377404236406469138247552176685 : BitVec 131) := by
  rw [evolve, ref4_phase2]
  rfl
private theorem shield5_phase2 (tail : BitVec 17) :
    ((evolve (initial2 tail) 5 ^^^ (1489981911980901813999466040090907480621 : BitVec 131)) &&& 34359738367) = 0 := by
  have h : ∀ i, i < 35 → (evolve (initial2 tail) 5).getLsbD i = (evolve (initial2 (0 : BitVec 17)) 5).getLsbD i := fun i hi => causal (seed_agree (w := 131) 7581508952626510950310816936654857 114 tail) 5 i (by omega)
  calc
    _ = ((evolve (initial2 (0 : BitVec 17)) 5 ^^^ (1489981911980901813999466040090907480621 : BitVec 131)) &&& 34359738367) :=
      xor_mask_congr (k := 35) _ _ _ h
    _ = 0 := by rw [ref5_phase2]; rfl
private theorem ref6_phase2 : evolve (initial2 (0 : BitVec 17)) 6 = (7141179287872879417085893680463794 : BitVec 131) := by
  rw [evolve, ref5_phase2]
  rfl
private theorem shield6_phase2 (tail : BitVec 17) :
    ((evolve (initial2 tail) 6 ^^^ (2499676162306101265773024200104435941298 : BitVec 131)) &&& 17179869183) = 0 := by
  have h : ∀ i, i < 34 → (evolve (initial2 tail) 6).getLsbD i = (evolve (initial2 (0 : BitVec 17)) 6).getLsbD i := fun i hi => causal (seed_agree (w := 131) 7581508952626510950310816936654857 114 tail) 6 i (by omega)
  calc
    _ = ((evolve (initial2 (0 : BitVec 17)) 6 ^^^ (2499676162306101265773024200104435941298 : BitVec 131)) &&& 17179869183) :=
      xor_mask_congr (k := 34) _ _ _ h
    _ = 0 := by rw [ref6_phase2]; rfl
private theorem ref7_phase2 : evolve (initial2 (0 : BitVec 17)) 7 = (8277274754023242792803907492102223 : BitVec 131) := by
  rw [evolve, ref6_phase2]
  rfl
private theorem shield7_phase2 (tail : BitVec 17) :
    ((evolve (initial2 tail) 7 ^^^ (221872392301422060910710206479244443727 : BitVec 131)) &&& 8589934591) = 0 := by
  have h : ∀ i, i < 33 → (evolve (initial2 tail) 7).getLsbD i = (evolve (initial2 (0 : BitVec 17)) 7).getLsbD i := fun i hi => causal (seed_agree (w := 131) 7581508952626510950310816936654857 114 tail) 7 i (by omega)
  calc
    _ = ((evolve (initial2 (0 : BitVec 17)) 7 ^^^ (221872392301422060910710206479244443727 : BitVec 131)) &&& 8589934591) :=
      xor_mask_congr (k := 33) _ _ _ h
    _ = 0 := by rw [ref7_phase2]; rfl
private theorem ref8_phase2 : evolve (initial2 (0 : BitVec 17)) 8 = (7587453011450081056518781903450232 : BitVec 131) := by
  rw [evolve, ref7_phase2]
  rfl
private theorem shield8_phase2 (tail : BitVec 17) :
    ((evolve (initial2 tail) 8 ^^^ (2335561924723150617432668062630572863608 : BitVec 131)) &&& 4294967295) = 0 := by
  have h : ∀ i, i < 32 → (evolve (initial2 tail) 8).getLsbD i = (evolve (initial2 (0 : BitVec 17)) 8).getLsbD i := fun i hi => causal (seed_agree (w := 131) 7581508952626510950310816936654857 114 tail) 8 i (by omega)
  calc
    _ = ((evolve (initial2 (0 : BitVec 17)) 8 ^^^ (2335561924723150617432668062630572863608 : BitVec 131)) &&& 4294967295) :=
      xor_mask_congr (k := 32) _ _ _ h
    _ = 0 := by rw [ref8_phase2]; rfl
private theorem ref9_phase2 : evolve (initial2 (0 : BitVec 17)) 9 = (7983094359392731722804805269957702 : BitVec 131) := by
  rw [evolve, ref8_phase2]
  rfl
private theorem shield9_phase2 (tail : BitVec 17) :
    ((evolve (initial2 tail) 9 ^^^ (386616529873681829029522342433756261446 : BitVec 131)) &&& 2147483647) = 0 := by
  have h : ∀ i, i < 31 → (evolve (initial2 tail) 9).getLsbD i = (evolve (initial2 (0 : BitVec 17)) 9).getLsbD i := fun i hi => causal (seed_agree (w := 131) 7581508952626510950310816936654857 114 tail) 9 i (by omega)
  calc
    _ = ((evolve (initial2 (0 : BitVec 17)) 9 ^^^ (386616529873681829029522342433756261446 : BitVec 131)) &&& 2147483647) :=
      xor_mask_congr (k := 31) _ _ _ h
    _ = 0 := by rw [ref9_phase2]; rfl
private theorem ref10_phase2 : evolve (initial2 (0 : BitVec 17)) 10 = (7453047059378605623544911523763061 : BitVec 131) := by
  rw [evolve, ref9_phase2]
  rfl
private theorem shield10_phase2 (tail : BitVec 17) :
    ((evolve (initial2 tail) 10 ^^^ (2715801572991060512048058645609010451317 : BitVec 131)) &&& 1073741823) = 0 := by
  have h : ∀ i, i < 30 → (evolve (initial2 tail) 10).getLsbD i = (evolve (initial2 (0 : BitVec 17)) 10).getLsbD i := fun i hi => causal (seed_agree (w := 131) 7581508952626510950310816936654857 114 tail) 10 i (by omega)
  calc
    _ = ((evolve (initial2 (0 : BitVec 17)) 10 ^^^ (2715801572991060512048058645609010451317 : BitVec 131)) &&& 1073741823) :=
      xor_mask_congr (k := 30) _ _ _ h
    _ = 0 := by rw [ref10_phase2]; rfl
private theorem ref11_phase2 : evolve (initial2 (0 : BitVec 17)) 11 = (8123843516226174717066058096406154 : BitVec 131) := by
  rw [evolve, ref10_phase2]
  rfl
private theorem shield11_phase2 (tail : BitVec 17) :
    ((evolve (initial2 tail) 11 ^^^ (1367772454653705558610762124103745498762 : BitVec 131)) &&& 536870911) = 0 := by
  have h : ∀ i, i < 29 → (evolve (initial2 tail) 11).getLsbD i = (evolve (initial2 (0 : BitVec 17)) 11).getLsbD i := fun i hi => causal (seed_agree (w := 131) 7581508952626510950310816936654857 114 tail) 11 i (by omega)
  calc
    _ = ((evolve (initial2 (0 : BitVec 17)) 11 ^^^ (1367772454653705558610762124103745498762 : BitVec 131)) &&& 536870911) :=
      xor_mask_congr (k := 29) _ _ _ h
    _ = 0 := by rw [ref11_phase2]; rfl
private theorem ref12_phase2 : evolve (initial2 (0 : BitVec 17)) 12 = (7726305562621089070798391399453037 : BitVec 131) := by
  rw [evolve, ref11_phase2]
  rfl
private theorem shield12_phase2 (tail : BitVec 17) :
    ((evolve (initial2 tail) 12 ^^^ (1030819554377183681167740882910677078381 : BitVec 131)) &&& 268435455) = 0 := by
  have h : ∀ i, i < 28 → (evolve (initial2 tail) 12).getLsbD i = (evolve (initial2 (0 : BitVec 17)) 12).getLsbD i := fun i hi => causal (seed_agree (w := 131) 7581508952626510950310816936654857 114 tail) 12 i (by omega)
  calc
    _ = ((evolve (initial2 (0 : BitVec 17)) 12 ^^^ (1030819554377183681167740882910677078381 : BitVec 131)) &&& 268435455) :=
      xor_mask_congr (k := 28) _ _ _ h
    _ = 0 := by rw [ref12_phase2]; rfl
private theorem ref13_phase2 : evolve (initial2 (0 : BitVec 17)) 13 = (7860726215480556077451646952799634 : BitVec 131) := by
  rw [evolve, ref12_phase2]
  rfl
private theorem shield13_phase2 (tail : BitVec 17) :
    ((evolve (initial2 tail) 13 ^^^ (941596750876256172235215584656467688850 : BitVec 131)) &&& 134217727) = 0 := by
  have h : ∀ i, i < 27 → (evolve (initial2 tail) 13).getLsbD i = (evolve (initial2 (0 : BitVec 17)) 13).getLsbD i := fun i hi => causal (seed_agree (w := 131) 7581508952626510950310816936654857 114 tail) 13 i (by omega)
  calc
    _ = ((evolve (initial2 (0 : BitVec 17)) 13 ^^^ (941596750876256172235215584656467688850 : BitVec 131)) &&& 134217727) :=
      xor_mask_congr (k := 27) _ _ _ h
    _ = 0 := by rw [ref13_phase2]; rfl
private theorem ref14_phase2 : evolve (initial2 (0 : BitVec 17)) 14 = (7189830858342016681496798029546111 : BitVec 131) := by
  rw [evolve, ref13_phase2]
  rfl
private theorem shield14_phase2 (tail : BitVec 17) :
    ((evolve (initial2 tail) 14 ^^^ (1774979138411376487285681651833955549823 : BitVec 131)) &&& 67108863) = 0 := by
  have h : ∀ i, i < 26 → (evolve (initial2 tail) 14).getLsbD i = (evolve (initial2 (0 : BitVec 17)) 14).getLsbD i := fun i hi => causal (seed_agree (w := 131) 7581508952626510950310816936654857 114 tail) 14 i (by omega)
  calc
    _ = ((evolve (initial2 (0 : BitVec 17)) 14 ^^^ (1774979138411376487285681651833955549823 : BitVec 131)) &&& 67108863) :=
      xor_mask_congr (k := 26) _ _ _ h
    _ = 0 := by rw [ref14_phase2]; rfl
private theorem ref15_phase2 : evolve (initial2 (0 : BitVec 17)) 15 = (8351545616007596420384775822476224 : BitVec 131) := by
  rw [evolve, ref14_phase2]
  rfl
private theorem shield15_phase2 (tail : BitVec 17) :
    ((evolve (initial2 tail) 15 ^^^ (2350941785580158693219363344319708758976 : BitVec 131)) &&& 33554431) = 0 := by
  have h : ∀ i, i < 25 → (evolve (initial2 tail) 15).getLsbD i = (evolve (initial2 (0 : BitVec 17)) 15).getLsbD i := fun i hi => causal (seed_agree (w := 131) 7581508952626510950310816936654857 114 tail) 15 i (by omega)
  calc
    _ = ((evolve (initial2 (0 : BitVec 17)) 15 ^^^ (2350941785580158693219363344319708758976 : BitVec 131)) &&& 33554431) :=
      xor_mask_congr (k := 25) _ _ _ h
    _ = 0 := by rw [ref15_phase2]; rfl
private theorem ref16_phase2 : evolve (initial2 (0 : BitVec 17)) 16 = (7549071860578569178477168791740976 : BitVec 131) := by
  rw [evolve, ref15_phase2]
  rfl
private theorem shield16_phase2 (tail : BitVec 17) :
    ((evolve (initial2 tail) 16 ^^^ (370673303621946924529181880015904399920 : BitVec 131)) &&& 16777215) = 0 := by
  have h : ∀ i, i < 24 → (evolve (initial2 tail) 16).getLsbD i = (evolve (initial2 (0 : BitVec 17)) 16).getLsbD i := fun i hi => causal (seed_agree (w := 131) 7581508952626510950310816936654857 114 tail) 16 i (by omega)
  calc
    _ = ((evolve (initial2 (0 : BitVec 17)) 16 ^^^ (370673303621946924529181880015904399920 : BitVec 131)) &&& 16777215) :=
      xor_mask_congr (k := 24) _ _ _ h
    _ = 0 := by rw [ref16_phase2]; rfl
private theorem ref17_phase2 : evolve (initial2 (0 : BitVec 17)) 17 = (8015300665348364793271219602496428 : BitVec 131) := by
  rw [evolve, ref16_phase2]
  rfl
private theorem shield17_phase2 (tail : BitVec 17) :
    ((evolve (initial2 tail) 17 ^^^ (2670600036355930142435491148693063769004 : BitVec 131)) &&& 8388607) = 0 := by
  have h : ∀ i, i < 23 → (evolve (initial2 tail) 17).getLsbD i = (evolve (initial2 (0 : BitVec 17)) 17).getLsbD i := fun i hi => causal (seed_agree (w := 131) 7581508952626510950310816936654857 114 tail) 17 i (by omega)
  calc
    _ = ((evolve (initial2 (0 : BitVec 17)) 17 ^^^ (2670600036355930142435491148693063769004 : BitVec 131)) &&& 8388607) :=
      xor_mask_congr (k := 23) _ _ _ h
    _ = 0 := by rw [ref17_phase2]; rfl
private theorem ref18_phase2 : evolve (initial2 (0 : BitVec 17)) 18 = (7401865612899592926397047265522771 : BitVec 131) := by
  rw [evolve, ref17_phase2]
  rfl
private theorem shield18_phase2 (tail : BitVec 17) :
    ((evolve (initial2 tail) 18 ^^^ (53143895759613638058109555013381223507 : BitVec 131)) &&& 4194303) = 0 := by
  have h : ∀ i, i < 22 → (evolve (initial2 tail) 18).getLsbD i = (evolve (initial2 (0 : BitVec 17)) 18).getLsbD i := fun i hi => causal (seed_agree (w := 131) 7581508952626510950310816936654857 114 tail) 18 i (by omega)
  calc
    _ = ((evolve (initial2 (0 : BitVec 17)) 18 ^^^ (53143895759613638058109555013381223507 : BitVec 131)) &&& 4194303) :=
      xor_mask_congr (k := 22) _ _ _ h
    _ = 0 := by rw [ref18_phase2]; rfl
private theorem ref19_phase2 : evolve (initial2 (0 : BitVec 17)) 19 = (8184968099518360112836912221555566 : BitVec 131) := by
  rw [evolve, ref18_phase2]
  rfl
private theorem shield19_phase2 (tail : BitVec 17) :
    ((evolve (initial2 tail) 19 ^^^ (79779628914946326220936484922979552110 : BitVec 131)) &&& 2097151) = 0 := by
  have h : ∀ i, i < 21 → (evolve (initial2 tail) 19).getLsbD i = (evolve (initial2 (0 : BitVec 17)) 19).getLsbD i := fun i hi => causal (seed_agree (w := 131) 7581508952626510950310816936654857 114 tail) 19 i (by omega)
  calc
    _ = ((evolve (initial2 (0 : BitVec 17)) 19 ^^^ (79779628914946326220936484922979552110 : BitVec 131)) &&& 2097151) :=
      xor_mask_congr (k := 21) _ _ _ h
    _ = 0 := by rw [ref19_phase2]; rfl
private theorem ref20_phase2 : evolve (initial2 (0 : BitVec 17)) 20 = (7756412344090407405658461098208401 : BitVec 131) := by
  rw [evolve, ref19_phase2]
  rfl
private theorem shield20_phase2 (tail : BitVec 17) :
    ((evolve (initial2 tail) 20 ^^^ (2088256136275033962467730958343450127505 : BitVec 131)) &&& 1048575) = 0 := by
  have h : ∀ i, i < 20 → (evolve (initial2 tail) 20).getLsbD i = (evolve (initial2 (0 : BitVec 17)) 20).getLsbD i := fun i hi => causal (seed_agree (w := 131) 7581508952626510950310816936654857 114 tail) 20 i (by omega)
  calc
    _ = ((evolve (initial2 (0 : BitVec 17)) 20 ^^^ (2088256136275033962467730958343450127505 : BitVec 131)) &&& 1048575) :=
      xor_mask_congr (k := 20) _ _ _ h
    _ = 0 := by rw [ref20_phase2]; rfl
private theorem ref21_phase2 : evolve (initial2 (0 : BitVec 17)) 21 = (7825548835123875017980849125594109 : BitVec 131) := by
  rw [evolve, ref20_phase2]
  rfl
private theorem shield21_phase2 (tail : BitVec 17) :
    ((evolve (initial2 tail) 21 ^^^ (588538430453473359750468917400915940349 : BitVec 131)) &&& 524287) = 0 := by
  have h : ∀ i, i < 19 → (evolve (initial2 tail) 21).getLsbD i = (evolve (initial2 (0 : BitVec 17)) 21).getLsbD i := fun i hi => causal (seed_agree (w := 131) 7581508952626510950310816936654857 114 tail) 21 i (by omega)
  calc
    _ = ((evolve (initial2 (0 : BitVec 17)) 21 ^^^ (588538430453473359750468917400915940349 : BitVec 131)) &&& 524287) :=
      xor_mask_congr (k := 19) _ _ _ h
    _ = 0 := by rw [ref21_phase2]; rfl
private theorem ref22_phase2 : evolve (initial2 (0 : BitVec 17)) 22 = (7163130831202461666135009256021506 : BitVec 131) := by
  rw [evolve, ref21_phase2]
  rfl
private theorem shield22_phase2 (tail : BitVec 17) :
    ((evolve (initial2 tail) 22 ^^^ (2473980672436223299512925597832795921922 : BitVec 131)) &&& 262143) = 0 := by
  have h : ∀ i, i < 18 → (evolve (initial2 tail) 22).getLsbD i = (evolve (initial2 (0 : BitVec 17)) 22).getLsbD i := fun i hi => causal (seed_agree (w := 131) 7581508952626510950310816936654857 114 tail) 22 i (by omega)
  calc
    _ = ((evolve (initial2 (0 : BitVec 17)) 22 ^^^ (2473980672436223299512925597832795921922 : BitVec 131)) &&& 262143) :=
      xor_mask_congr (k := 18) _ _ _ h
    _ = 0 := by rw [ref22_phase2]; rfl
private theorem ref23_phase2 : evolve (initial2 (0 : BitVec 17)) 23 = (8314882703138835912596497690202499 : BitVec 131) := by
  rw [evolve, ref22_phase2]
  rfl
private theorem shield23_phase2 (tail : BitVec 17) :
    ((evolve (initial2 tail) 23 ^^^ (243127493608067688526458180673089507715 : BitVec 131)) &&& 131071) = 0 := by
  have h : ∀ i, i < 17 → (evolve (initial2 tail) 23).getLsbD i = (evolve (initial2 (0 : BitVec 17)) 23).getLsbD i := fun i hi => causal (seed_agree (w := 131) 7581508952626510950310816936654857 114 tail) 23 i (by omega)
  calc
    _ = ((evolve (initial2 (0 : BitVec 17)) 23 ^^^ (243127493608067688526458180673089507715 : BitVec 131)) &&& 131071) :=
      xor_mask_congr (k := 17) _ _ _ h
    _ = 0 := by rw [ref23_phase2]; rfl
private theorem ref24_phase2 : evolve (initial2 (0 : BitVec 17)) 24 = (7606853957659668946221791835250018 : BitVec 131) := by
  rw [evolve, ref23_phase2]
  rfl
private theorem shield24_phase2 (tail : BitVec 17) :
    ((evolve (initial2 tail) 24 ^^^ (2308987743274887185534951173365490310498 : BitVec 131)) &&& 65535) = 0 := by
  have h : ∀ i, i < 16 → (evolve (initial2 tail) 24).getLsbD i = (evolve (initial2 (0 : BitVec 17)) 24).getLsbD i := fun i hi => causal (seed_agree (w := 131) 7581508952626510950310816936654857 114 tail) 24 i (by omega)
  calc
    _ = ((evolve (initial2 (0 : BitVec 17)) 24 ^^^ (2308987743274887185534951173365490310498 : BitVec 131)) &&& 65535) :=
      xor_mask_congr (k := 16) _ _ _ h
    _ = 0 := by rw [ref24_phase2]; rfl
private theorem ref25_phase2 : evolve (initial2 (0 : BitVec 17)) 25 = (7966867486342785625642217812730523 : BitVec 131) := by
  rw [evolve, ref24_phase2]
  rfl
private theorem shield25_phase2 (tail : BitVec 17) :
    ((evolve (initial2 tail) 25 ^^^ (425151166076909104464876440107049788059 : BitVec 131)) &&& 32767) = 0 := by
  have h : ∀ i, i < 15 → (evolve (initial2 tail) 25).getLsbD i = (evolve (initial2 (0 : BitVec 17)) 25).getLsbD i := fun i hi => causal (seed_agree (w := 131) 7581508952626510950310816936654857 114 tail) 25 i (by omega)
  calc
    _ = ((evolve (initial2 (0 : BitVec 17)) 25 ^^^ (425151166076909104464876440107049788059 : BitVec 131)) &&& 32767) :=
      xor_mask_congr (k := 15) _ _ _ h
    _ = 0 := by rw [ref25_phase2]; rfl

set_option maxRecDepth 10000 in
private theorem compactResult_phase2 :
    CarrierAbstract.search (w:=131) (54669702577232915766 : BitVec 66) 17 114 7581508952626510950310816936654857 = true := by
  decide +kernel

private theorem carrier_phase2 (tail : BitVec 17) :
    (evolve (initial2 tail) 25).extractLsb' 15 66 = 54669702577232915766 := by
  apply CarrierAbstract.search_sound 17 114 (7581508952626510950310816936654857 : BitVec 131) _ _ _ compactResult_phase2
  intro i hi
  simp only [initial2, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  simp [show ¬ 114 ≤ i by omega]
theorem quarter2 (tail : BitVec 17) : trace2 tail = true := by
  simp only [trace2, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨shield0_phase2 tail, shield1_phase2 tail⟩, shield2_phase2 tail⟩, shield3_phase2 tail⟩, shield4_phase2 tail⟩, shield5_phase2 tail⟩, shield6_phase2 tail⟩, shield7_phase2 tail⟩, shield8_phase2 tail⟩, shield9_phase2 tail⟩, shield10_phase2 tail⟩, shield11_phase2 tail⟩, shield12_phase2 tail⟩, shield13_phase2 tail⟩, shield14_phase2 tail⟩, shield15_phase2 tail⟩, shield16_phase2 tail⟩, shield17_phase2 tail⟩, shield18_phase2 tail⟩, shield19_phase2 tail⟩, shield20_phase2 tail⟩, shield21_phase2 tail⟩, shield22_phase2 tail⟩, shield23_phase2 tail⟩, shield24_phase2 tail⟩, shield25_phase2 tail⟩, carrier_phase2 tail⟩
end Ruliology.CellularAutomata.Rule30CarrierAbsorption.QuarterVerification
end

/- Dependency slice of CompactPhase3.lean -/
section
namespace Ruliology.CellularAutomata.Rule30CarrierAbsorption.QuarterVerification
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def initial3 (tail : BitVec 13) : BitVec 129 :=
  (61552613038820501065788042454792201 : BitVec 129) ||| (tail.setWidth 129 <<< 116)

def trace3 (tail : BitVec 13) : Bool :=
  let x0 := initial3 tail
  let x1 := dstep x0
  let x2 := dstep x1
  let x3 := dstep x2
  let x4 := dstep x3
  let x5 := dstep x4
  let x6 := dstep x5
  let x7 := dstep x6
  let x8 := dstep x7
  let x9 := dstep x8
  let x10 := dstep x9
  let x11 := dstep x10
  let x12 := dstep x11
  let x13 := dstep x12
  let x14 := dstep x13
  let x15 := dstep x14
  let x16 := dstep x15
  let x17 := dstep x16
  let x18 := dstep x17
  let x19 := dstep x18
  let x20 := dstep x19
  let x21 := dstep x20
  let x22 := dstep x21
  let x23 := dstep x22
  let x24 := dstep x23
  let x25 := dstep x24
  (((x0 ^^^ (368016415958616221077213383241673766921 : BitVec 129)) &&& (1099511627775 : BitVec 129)) == 0) &&
  (((x1 ^^^ (291945240590393827179083507828821607951 : BitVec 129)) &&& (549755813887 : BitVec 129)) == 0) &&
  (((x2 ^^^ (388609433155148692092064900235987744136 : BitVec 129)) &&& (274877906943 : BitVec 129)) == 0) &&
  (((x3 ^^^ (339475196623882564006007330701126306414 : BitVec 129)) &&& (137438953471 : BitVec 129)) == 0) &&
  (((x4 ^^^ (511253923752651658289719872944736398801 : BitVec 129)) &&& (68719476735 : BitVec 129)) == 0) &&
  (((x5 ^^^ (128852444297147960145967610363834634797 : BitVec 129)) &&& (34359738367 : BitVec 129)) == 0) &&
  (((x6 ^^^ (457981960780470484992776555513826672562 : BitVec 129)) &&& (17179869183 : BitVec 129)) == 0) &&
  (((x7 ^^^ (221872392301422060910710206479244443727 : BitVec 129)) &&& (8589934591 : BitVec 129)) == 0) &&
  (((x8 ^^^ (293867723197519836652420418039963594872 : BitVec 129)) &&& (4294967295 : BitVec 129)) == 0) &&
  (((x9 ^^^ (386616529873681829029522342433756261446 : BitVec 129)) &&& (2147483647 : BitVec 129)) == 0) &&
  (((x10 ^^^ (674107371465429731267811001018401182581 : BitVec 129)) &&& (1073741823 : BitVec 129)) == 0) &&
  (((x11 ^^^ (6642986969951704757263694376672652938 : BitVec 129)) &&& (536870911 : BitVec 129)) == 0) &&
  (((x12 ^^^ (350254820535306754240991668047140655469 : BitVec 129)) &&& (268435455 : BitVec 129)) == 0) &&
  (((x13 ^^^ (261032017034379245308466369792931265938 : BitVec 129)) &&& (134217727 : BitVec 129)) == 0) &&
  (((x14 ^^^ (413849670727622633432183222106882703999 : BitVec 129)) &&& (67108863 : BitVec 129)) == 0) &&
  (((x15 ^^^ (309247584054527912439115699729099490240 : BitVec 129)) &&& (33554431 : BitVec 129)) == 0) &&
  (((x16 ^^^ (370673303621946924529181880015904399920 : BitVec 129)) &&& (16777215 : BitVec 129)) == 0) &&
  (((x17 ^^^ (628905834830299361655243504102454500268 : BitVec 129)) &&& (8388607 : BitVec 129)) == 0) &&
  (((x18 ^^^ (53143895759613638058109555013381223507 : BitVec 129)) &&& (4194303 : BitVec 129)) == 0) &&
  (((x19 ^^^ (79779628914946326220936484922979552110 : BitVec 129)) &&& (2097151 : BitVec 129)) == 0) &&
  (((x20 ^^^ (46561934749403181687483313752840858769 : BitVec 129)) &&& (1048575 : BitVec 129)) == 0) &&
  (((x21 ^^^ (588538430453473359750468917400915940349 : BitVec 129)) &&& (524287 : BitVec 129)) == 0) &&
  (((x22 ^^^ (432286470910592518732677953242186653186 : BitVec 129)) &&& (262143 : BitVec 129)) == 0) &&
  (((x23 ^^^ (243127493608067688526458180673089507715 : BitVec 129)) &&& (131071 : BitVec 129)) == 0) &&
  (((x24 ^^^ (267293541749256404754703528774881041762 : BitVec 129)) &&& (65535 : BitVec 129)) == 0) &&
  (((x25 ^^^ (425151166076909104464876440107049788059 : BitVec 129)) &&& (32767 : BitVec 129)) == 0) &&
  (x25.extractLsb' 15 64 == (5391659951529758302 : BitVec 64))


private theorem ref0_phase3 : evolve (initial3 (0 : BitVec 13)) 0 = (61552613038820501065788042454792201 : BitVec 129) := by
  rfl
private theorem shield0_phase3 (tail : BitVec 13) :
    ((evolve (initial3 tail) 0 ^^^ (368016415958616221077213383241673766921 : BitVec 129)) &&& 1099511627775) = 0 := by
  have h : ∀ i, i < 40 → (evolve (initial3 tail) 0).getLsbD i = (evolve (initial3 (0 : BitVec 13)) 0).getLsbD i := fun i hi => causal (seed_agree (w := 129) 61552613038820501065788042454792201 116 tail) 0 i (by omega)
  calc
    _ = ((evolve (initial3 (0 : BitVec 13)) 0 ^^^ (368016415958616221077213383241673766921 : BitVec 129)) &&& 1099511627775) :=
      xor_mask_congr (k := 40) _ _ _ h
    _ = 0 := by rw [ref0_phase3]; rfl
private theorem ref1_phase3 : evolve (initial3 (0 : BitVec 13)) 1 = (63062205175843906794388182167995919 : BitVec 129) := by
  rw [evolve, ref0_phase3]
  rfl
private theorem shield1_phase3 (tail : BitVec 13) :
    ((evolve (initial3 tail) 1 ^^^ (291945240590393827179083507828821607951 : BitVec 129)) &&& 549755813887) = 0 := by
  have h : ∀ i, i < 39 → (evolve (initial3 tail) 1).getLsbD i = (evolve (initial3 (0 : BitVec 13)) 1).getLsbD i := fun i hi => causal (seed_agree (w := 129) 61552613038820501065788042454792201 116 tail) 1 i (by omega)
  calc
    _ = ((evolve (initial3 (0 : BitVec 13)) 1 ^^^ (291945240590393827179083507828821607951 : BitVec 129)) &&& 549755813887) :=
      xor_mask_congr (k := 39) _ _ _ h
    _ = 0 := by rw [ref1_phase3]; rfl
private theorem ref2_phase3 : evolve (initial3 (0 : BitVec 13)) 2 = (58391438444028824951450362881209736 : BitVec 129) := by
  rw [evolve, ref1_phase3]
  rfl
private theorem shield2_phase3 (tail : BitVec 13) :
    ((evolve (initial3 tail) 2 ^^^ (388609433155148692092064900235987744136 : BitVec 129)) &&& 274877906943) = 0 := by
  have h : ∀ i, i < 38 → (evolve (initial3 tail) 2).getLsbD i = (evolve (initial3 (0 : BitVec 13)) 2).getLsbD i := fun i hi => causal (seed_agree (w := 129) 61552613038820501065788042454792201 116 tail) 2 i (by omega)
  calc
    _ = ((evolve (initial3 (0 : BitVec 13)) 2 ^^^ (388609433155148692092064900235987744136 : BitVec 129)) &&& 274877906943) :=
      xor_mask_congr (k := 38) _ _ _ h
    _ = 0 := by rw [ref2_phase3]; rfl
private theorem ref3_phase3 : evolve (initial3 (0 : BitVec 13)) 3 = (66872727910399075782325842146658926 : BitVec 129) := by
  rw [evolve, ref2_phase3]
  rfl
private theorem shield3_phase3 (tail : BitVec 13) :
    ((evolve (initial3 tail) 3 ^^^ (339475196623882564006007330701126306414 : BitVec 129)) &&& 137438953471) = 0 := by
  have h : ∀ i, i < 37 → (evolve (initial3 tail) 3).getLsbD i = (evolve (initial3 (0 : BitVec 13)) 3).getLsbD i := fun i hi => causal (seed_agree (w := 129) 61552613038820501065788042454792201 116 tail) 3 i (by omega)
  calc
    _ = ((evolve (initial3 (0 : BitVec 13)) 3 ^^^ (339475196623882564006007330701126306414 : BitVec 129)) &&& 137438953471) :=
      xor_mask_congr (k := 37) _ _ _ h
    _ = 0 := by rw [ref3_phase3]; rfl
private theorem ref4_phase3 : evolve (initial3 (0 : BitVec 13)) 4 = (60235845621724251459975222456839633 : BitVec 129) := by
  rw [evolve, ref3_phase3]
  rfl
private theorem shield4_phase3 (tail : BitVec 13) :
    ((evolve (initial3 tail) 4 ^^^ (511253923752651658289719872944736398801 : BitVec 129)) &&& 68719476735) = 0 := by
  have h : ∀ i, i < 36 → (evolve (initial3 tail) 4).getLsbD i = (evolve (initial3 (0 : BitVec 13)) 4).getLsbD i := fun i hi => causal (seed_agree (w := 129) 61552613038820501065788042454792201 116 tail) 4 i (by omega)
  calc
    _ = ((evolve (initial3 (0 : BitVec 13)) 4 ^^^ (511253923752651658289719872944736398801 : BitVec 129)) &&& 68719476735) :=
      xor_mask_congr (k := 36) _ _ _ h
    _ = 0 := by rw [ref4_phase3]; rfl
private theorem ref5_phase3 : evolve (initial3 (0 : BitVec 13)) 5 = (64724076928648534262216875468231213 : BitVec 129) := by
  rw [evolve, ref4_phase3]
  rfl
private theorem shield5_phase3 (tail : BitVec 13) :
    ((evolve (initial3 tail) 5 ^^^ (128852444297147960145967610363834634797 : BitVec 129)) &&& 34359738367) = 0 := by
  have h : ∀ i, i < 35 → (evolve (initial3 tail) 5).getLsbD i = (evolve (initial3 (0 : BitVec 13)) 5).getLsbD i := fun i hi => causal (seed_agree (w := 129) 61552613038820501065788042454792201 116 tail) 5 i (by omega)
  calc
    _ = ((evolve (initial3 (0 : BitVec 13)) 5 ^^^ (128852444297147960145967610363834634797 : BitVec 129)) &&& 34359738367) :=
      xor_mask_congr (k := 35) _ _ _ h
    _ = 0 := by rw [ref5_phase3]; rfl
private theorem ref6_phase3 : evolve (initial3 (0 : BitVec 13)) 6 = (58595865900581014246604764457631666 : BitVec 129) := by
  rw [evolve, ref5_phase3]
  rfl
private theorem shield6_phase3 (tail : BitVec 13) :
    ((evolve (initial3 tail) 6 ^^^ (457981960780470484992776555513826672562 : BitVec 129)) &&& 17179869183) = 0 := by
  have h : ∀ i, i < 34 → (evolve (initial3 tail) 6).getLsbD i = (evolve (initial3 (0 : BitVec 13)) 6).getLsbD i := fun i hi => causal (seed_agree (w := 129) 61552613038820501065788042454792201 116 tail) 6 i (by omega)
  calc
    _ = ((evolve (initial3 (0 : BitVec 13)) 6 ^^^ (457981960780470484992776555513826672562 : BitVec 129)) &&& 17179869183) :=
      xor_mask_congr (k := 34) _ _ _ h
    _ = 0 := by rw [ref6_phase3]; rfl
private theorem ref7_phase3 : evolve (initial3 (0 : BitVec 13)) 7 = (66171379154843807172396101295915087 : BitVec 129) := by
  rw [evolve, ref6_phase3]
  rfl
private theorem shield7_phase3 (tail : BitVec 13) :
    ((evolve (initial3 tail) 7 ^^^ (221872392301422060910710206479244443727 : BitVec 129)) &&& 8589934591) = 0 := by
  have h : ∀ i, i < 33 → (evolve (initial3 tail) 7).getLsbD i = (evolve (initial3 (0 : BitVec 13)) 7).getLsbD i := fun i hi => causal (seed_agree (w := 129) 61552613038820501065788042454792201 116 tail) 7 i (by omega)
  calc
    _ = ((evolve (initial3 (0 : BitVec 13)) 7 ^^^ (221872392301422060910710206479244443727 : BitVec 129)) &&& 8589934591) :=
      xor_mask_congr (k := 33) _ _ _ h
    _ = 0 := by rw [ref7_phase3]; rfl
private theorem ref8_phase3 : evolve (initial3 (0 : BitVec 13)) 8 = (61037388617479581527153533478121592 : BitVec 129) := by
  rw [evolve, ref7_phase3]
  rfl
private theorem shield8_phase3 (tail : BitVec 13) :
    ((evolve (initial3 tail) 8 ^^^ (293867723197519836652420418039963594872 : BitVec 129)) &&& 4294967295) = 0 := by
  have h : ∀ i, i < 32 → (evolve (initial3 tail) 8).getLsbD i = (evolve (initial3 (0 : BitVec 13)) 8).getLsbD i := fun i hi => causal (seed_agree (w := 129) 61552613038820501065788042454792201 116 tail) 8 i (by omega)
  calc
    _ = ((evolve (initial3 (0 : BitVec 13)) 8 ^^^ (293867723197519836652420418039963594872 : BitVec 129)) &&& 4294967295) :=
      xor_mask_congr (k := 32) _ _ _ h
    _ = 0 := by rw [ref8_phase3]; rfl
private theorem ref9_phase3 : evolve (initial3 (0 : BitVec 13)) 9 = (63313461787070885008640224819653702 : BitVec 129) := by
  rw [evolve, ref8_phase3]
  rfl
private theorem shield9_phase3 (tail : BitVec 13) :
    ((evolve (initial3 tail) 9 ^^^ (386616529873681829029522342433756261446 : BitVec 129)) &&& 2147483647) = 0 := by
  have h : ∀ i, i < 31 → (evolve (initial3 tail) 9).getLsbD i = (evolve (initial3 (0 : BitVec 13)) 9).getLsbD i := fun i hi => causal (seed_agree (w := 129) 61552613038820501065788042454792201 116 tail) 9 i (by omega)
  calc
    _ = ((evolve (initial3 (0 : BitVec 13)) 9 ^^^ (386616529873681829029522342433756261446 : BitVec 129)) &&& 2147483647) :=
      xor_mask_congr (k := 31) _ _ _ h
    _ = 0 := by rw [ref9_phase3]; rfl
private theorem ref10_phase3 : evolve (initial3 (0 : BitVec 13)) 10 = (58037333906953724938755607719334773 : BitVec 129) := by
  rw [evolve, ref9_phase3]
  rfl
private theorem shield10_phase3 (tail : BitVec 13) :
    ((evolve (initial3 tail) 10 ^^^ (674107371465429731267811001018401182581 : BitVec 129)) &&& 1073741823) = 0 := by
  have h : ∀ i, i < 30 → (evolve (initial3 tail) 10).getLsbD i = (evolve (initial3 (0 : BitVec 13)) 10).getLsbD i := fun i hi => causal (seed_agree (w := 129) 61552613038820501065788042454792201 116 tail) 10 i (by omega)
  calc
    _ = ((evolve (initial3 (0 : BitVec 13)) 10 ^^^ (674107371465429731267811001018401182581 : BitVec 129)) &&& 1073741823) :=
      xor_mask_congr (k := 30) _ _ _ h
    _ = 0 := by rw [ref10_phase3]; rfl
private theorem ref11_phase3 : evolve (initial3 (0 : BitVec 13)) 11 = (67226817286567430616683839903985290 : BitVec 129) := by
  rw [evolve, ref10_phase3]
  rfl
private theorem shield11_phase3 (tail : BitVec 13) :
    ((evolve (initial3 tail) 11 ^^^ (6642986969951704757263694376672652938 : BitVec 129)) &&& 536870911) = 0 := by
  have h : ∀ i, i < 29 → (evolve (initial3 tail) 11).getLsbD i = (evolve (initial3 (0 : BitVec 13)) 11).getLsbD i := fun i hi => causal (seed_agree (w := 129) 61552613038820501065788042454792201 116 tail) 11 i (by omega)
  calc
    _ = ((evolve (initial3 (0 : BitVec 13)) 11 ^^^ (6642986969951704757263694376672652938 : BitVec 129)) &&& 536870911) :=
      xor_mask_congr (k := 29) _ _ _ h
    _ = 0 := by rw [ref11_phase3]; rfl
private theorem ref12_phase3 : evolve (initial3 (0 : BitVec 13)) 12 = (60024465872815888977899664989524333 : BitVec 129) := by
  rw [evolve, ref11_phase3]
  rfl
private theorem shield12_phase3 (tail : BitVec 13) :
    ((evolve (initial3 tail) 12 ^^^ (350254820535306754240991668047140655469 : BitVec 129)) &&& 268435455) = 0 := by
  have h : ∀ i, i < 28 → (evolve (initial3 tail) 12).getLsbD i = (evolve (initial3 (0 : BitVec 13)) 12).getLsbD i := fun i hi => causal (seed_agree (w := 129) 61552613038820501065788042454792201 116 tail) 12 i (by omega)
  calc
    _ = ((evolve (initial3 (0 : BitVec 13)) 12 ^^^ (350254820535306754240991668047140655469 : BitVec 129)) &&& 268435455) :=
      xor_mask_congr (k := 28) _ _ _ h
    _ = 0 := by rw [ref12_phase3]; rfl
private theorem ref13_phase3 : evolve (initial3 (0 : BitVec 13)) 13 = (64428398233562665303630836778925458 : BitVec 129) := by
  rw [evolve, ref12_phase3]
  rfl
private theorem shield13_phase3 (tail : BitVec 13) :
    ((evolve (initial3 tail) 13 ^^^ (261032017034379245308466369792931265938 : BitVec 129)) &&& 134217727) = 0 := by
  have h : ∀ i, i < 27 → (evolve (initial3 tail) 13).getLsbD i = (evolve (initial3 (0 : BitVec 13)) 13).getLsbD i := fun i hi => causal (seed_agree (w := 129) 61552613038820501065788042454792201 116 tail) 13 i (by omega)
  calc
    _ = ((evolve (initial3 (0 : BitVec 13)) 13 ^^^ (261032017034379245308466369792931265938 : BitVec 129)) &&& 134217727) :=
      xor_mask_congr (k := 27) _ _ _ h
    _ = 0 := by rw [ref13_phase3]; rfl
private theorem ref14_phase3 : evolve (initial3 (0 : BitVec 13)) 14 = (58879580610024736988255198325375615 : BitVec 129) := by
  rw [evolve, ref13_phase3]
  rfl
private theorem shield14_phase3 (tail : BitVec 13) :
    ((evolve (initial3 tail) 14 ^^^ (413849670727622633432183222106882703999 : BitVec 129)) &&& 67108863) = 0 := by
  have h : ∀ i, i < 26 → (evolve (initial3 tail) 14).getLsbD i = (evolve (initial3 (0 : BitVec 13)) 14).getLsbD i := fun i hi => causal (seed_agree (w := 129) 61552613038820501065788042454792201 116 tail) 14 i (by omega)
  calc
    _ = ((evolve (initial3 (0 : BitVec 13)) 14 ^^^ (413849670727622633432183222106882703999 : BitVec 129)) &&& 67108863) :=
      xor_mask_congr (k := 26) _ _ _ h
    _ = 0 := by rw [ref14_phase3]; rfl
private theorem ref15_phase3 : evolve (initial3 (0 : BitVec 13)) 15 = (65735586382168502803398897425286080 : BitVec 129) := by
  rw [evolve, ref14_phase3]
  rfl
private theorem shield15_phase3 (tail : BitVec 13) :
    ((evolve (initial3 tail) 15 ^^^ (309247584054527912439115699729099490240 : BitVec 129)) &&& 33554431) = 0 := by
  have h : ∀ i, i < 25 → (evolve (initial3 tail) 15).getLsbD i = (evolve (initial3 (0 : BitVec 13)) 15).getLsbD i := fun i hi => causal (seed_agree (w := 129) 61552613038820501065788042454792201 116 tail) 15 i (by omega)
  calc
    _ = ((evolve (initial3 (0 : BitVec 13)) 15 ^^^ (309247584054527912439115699729099490240 : BitVec 129)) &&& 33554431) :=
      xor_mask_congr (k := 25) _ _ _ h
    _ = 0 := by rw [ref15_phase3]; rfl
private theorem ref16_phase3 : evolve (initial3 (0 : BitVec 13)) 16 = (61491373869056697729279659352089136 : BitVec 129) := by
  rw [evolve, ref15_phase3]
  rfl
private theorem shield16_phase3 (tail : BitVec 13) :
    ((evolve (initial3 tail) 16 ^^^ (370673303621946924529181880015904399920 : BitVec 129)) &&& 16777215) = 0 := by
  have h : ∀ i, i < 24 → (evolve (initial3 tail) 16).getLsbD i = (evolve (initial3 (0 : BitVec 13)) 16).getLsbD i := fun i hi => causal (seed_agree (w := 129) 61552613038820501065788042454792201 116 tail) 16 i (by omega)
  calc
    _ = ((evolve (initial3 (0 : BitVec 13)) 16 ^^^ (370673303621946924529181880015904399920 : BitVec 129)) &&& 16777215) :=
      xor_mask_congr (k := 24) _ _ _ h
    _ = 0 := by rw [ref16_phase3]; rfl
private theorem ref17_phase3 : evolve (initial3 (0 : BitVec 13)) 17 = (63122973773662161063303023668927404 : BitVec 129) := by
  rw [evolve, ref16_phase3]
  rfl
private theorem shield17_phase3 (tail : BitVec 13) :
    ((evolve (initial3 tail) 17 ^^^ (628905834830299361655243504102454500268 : BitVec 129)) &&& 8388607) = 0 := by
  have h : ∀ i, i < 23 → (evolve (initial3 tail) 17).getLsbD i = (evolve (initial3 (0 : BitVec 13)) 17).getLsbD i := fun i hi => causal (seed_agree (w := 129) 61552613038820501065788042454792201 116 tail) 17 i (by omega)
  calc
    _ = ((evolve (initial3 (0 : BitVec 13)) 17 ^^^ (628905834830299361655243504102454500268 : BitVec 129)) &&& 8388607) :=
      xor_mask_congr (k := 23) _ _ _ h
    _ = 0 := by rw [ref17_phase3]; rfl
private theorem ref18_phase3 : evolve (initial3 (0 : BitVec 13)) 18 = (58214164076987966975271744864744531 : BitVec 129) := by
  rw [evolve, ref17_phase3]
  rfl
private theorem shield18_phase3 (tail : BitVec 13) :
    ((evolve (initial3 tail) 18 ^^^ (53143895759613638058109555013381223507 : BitVec 129)) &&& 4194303) = 0 := by
  have h : ∀ i, i < 22 → (evolve (initial3 tail) 18).getLsbD i = (evolve (initial3 (0 : BitVec 13)) 18).getLsbD i := fun i hi => causal (seed_agree (w := 129) 61552613038820501065788042454792201 116 tail) 18 i (by omega)
  calc
    _ = ((evolve (initial3 (0 : BitVec 13)) 18 ^^^ (53143895759613638058109555013381223507 : BitVec 129)) &&& 4194303) :=
      xor_mask_congr (k := 22) _ _ _ h
    _ = 0 := by rw [ref18_phase3]; rfl
private theorem ref19_phase3 : evolve (initial3 (0 : BitVec 13)) 19 = (67047430301964096054188634678791022 : BitVec 129) := by
  rw [evolve, ref18_phase3]
  rfl
private theorem shield19_phase3 (tail : BitVec 13) :
    ((evolve (initial3 tail) 19 ^^^ (79779628914946326220936484922979552110 : BitVec 129)) &&& 2097151) = 0 := by
  have h : ∀ i, i < 21 → (evolve (initial3 tail) 19).getLsbD i = (evolve (initial3 (0 : BitVec 13)) 19).getLsbD i := fun i hi => causal (seed_agree (w := 129) 61552613038820501065788042454792201 116 tail) 19 i (by omega)
  calc
    _ = ((evolve (initial3 (0 : BitVec 13)) 19 ^^^ (79779628914946326220936484922979552110 : BitVec 129)) &&& 2097151) :=
      xor_mask_congr (k := 21) _ _ _ h
    _ = 0 := by rw [ref19_phase3]; rfl
private theorem ref20_phase3 : evolve (initial3 (0 : BitVec 13)) 20 = (60184043406303586154435068618075281 : BitVec 129) := by
  rw [evolve, ref19_phase3]
  rfl
private theorem shield20_phase3 (tail : BitVec 13) :
    ((evolve (initial3 tail) 20 ^^^ (46561934749403181687483313752840858769 : BitVec 129)) &&& 1048575) = 0 := by
  have h : ∀ i, i < 20 → (evolve (initial3 tail) 20).getLsbD i = (evolve (initial3 (0 : BitVec 13)) 20).getLsbD i := fun i hi => causal (seed_agree (w := 129) 61552613038820501065788042454792201 116 tail) 20 i (by omega)
  calc
    _ = ((evolve (initial3 (0 : BitVec 13)) 20 ^^^ (46561934749403181687483313752840858769 : BitVec 129)) &&& 1048575) :=
      xor_mask_congr (k := 20) _ _ _ h
    _ = 0 := by rw [ref20_phase3]; rfl
private theorem ref21_phase3 : evolve (initial3 (0 : BitVec 13)) 21 = (64756233497701340279332695201289213 : BitVec 129) := by
  rw [evolve, ref20_phase3]
  rfl
private theorem shield21_phase3 (tail : BitVec 13) :
    ((evolve (initial3 tail) 21 ^^^ (588538430453473359750468917400915940349 : BitVec 129)) &&& 524287) = 0 := by
  have h : ∀ i, i < 19 → (evolve (initial3 tail) 21).getLsbD i = (evolve (initial3 (0 : BitVec 13)) 21).getLsbD i := fun i hi => causal (seed_agree (w := 129) 61552613038820501065788042454792201 116 tail) 21 i (by omega)
  calc
    _ = ((evolve (initial3 (0 : BitVec 13)) 21 ^^^ (588538430453473359750468917400915940349 : BitVec 129)) &&& 524287) :=
      xor_mask_congr (k := 19) _ _ _ h
    _ = 0 := by rw [ref21_phase3]; rfl
private theorem ref22_phase3 : evolve (initial3 (0 : BitVec 13)) 22 = (58550681258367849888268617420381698 : BitVec 129) := by
  rw [evolve, ref21_phase3]
  rfl
private theorem shield22_phase3 (tail : BitVec 13) :
    ((evolve (initial3 tail) 22 ^^^ (432286470910592518732677953242186653186 : BitVec 129)) &&& 262143) = 0 := by
  have h : ∀ i, i < 18 → (evolve (initial3 tail) 22).getLsbD i = (evolve (initial3 (0 : BitVec 13)) 22).getLsbD i := fun i hi => causal (seed_agree (w := 129) 61552613038820501065788042454792201 116 tail) 22 i (by omega)
  calc
    _ = ((evolve (initial3 (0 : BitVec 13)) 22 ^^^ (432286470910592518732677953242186653186 : BitVec 129)) &&& 262143) :=
      xor_mask_congr (k := 18) _ _ _ h
    _ = 0 := by rw [ref22_phase3]; rfl
private theorem ref23_phase3 : evolve (initial3 (0 : BitVec 13)) 23 = (65982996800839098730250435970666883 : BitVec 129) := by
  rw [evolve, ref22_phase3]
  rfl
private theorem shield23_phase3 (tail : BitVec 13) :
    ((evolve (initial3 tail) 23 ^^^ (243127493608067688526458180673089507715 : BitVec 129)) &&& 131071) = 0 := by
  have h : ∀ i, i < 17 → (evolve (initial3 tail) 23).getLsbD i = (evolve (initial3 (0 : BitVec 13)) 23).getLsbD i := fun i hi => causal (seed_agree (w := 129) 61552613038820501065788042454792201 116 tail) 23 i (by omega)
  calc
    _ = ((evolve (initial3 (0 : BitVec 13)) 23 ^^^ (243127493608067688526458180673089507715 : BitVec 129)) &&& 131071) :=
      xor_mask_congr (k := 17) _ _ _ h
    _ = 0 := by rw [ref23_phase3]; rfl
private theorem ref24_phase3 : evolve (initial3 (0 : BitVec 13)) 24 = (61230802559437165643046722198494562 : BitVec 129) := by
  rw [evolve, ref23_phase3]
  rfl
private theorem shield24_phase3 (tail : BitVec 13) :
    ((evolve (initial3 tail) 24 ^^^ (267293541749256404754703528774881041762 : BitVec 129)) &&& 65535) = 0 := by
  have h : ∀ i, i < 16 → (evolve (initial3 tail) 24).getLsbD i = (evolve (initial3 (0 : BitVec 13)) 24).getLsbD i := fun i hi => causal (seed_agree (w := 129) 61552613038820501065788042454792201 116 tail) 24 i (by omega)
  calc
    _ = ((evolve (initial3 (0 : BitVec 13)) 24 ^^^ (267293541749256404754703528774881041762 : BitVec 129)) &&& 65535) :=
      xor_mask_congr (k := 16) _ _ _ h
    _ = 0 := by rw [ref24_phase3]; rfl
private theorem ref25_phase3 : evolve (initial3 (0 : BitVec 13)) 25 = (63546658993747160223165999175639707 : BitVec 129) := by
  rw [evolve, ref24_phase3]
  rfl
private theorem shield25_phase3 (tail : BitVec 13) :
    ((evolve (initial3 tail) 25 ^^^ (425151166076909104464876440107049788059 : BitVec 129)) &&& 32767) = 0 := by
  have h : ∀ i, i < 15 → (evolve (initial3 tail) 25).getLsbD i = (evolve (initial3 (0 : BitVec 13)) 25).getLsbD i := fun i hi => causal (seed_agree (w := 129) 61552613038820501065788042454792201 116 tail) 25 i (by omega)
  calc
    _ = ((evolve (initial3 (0 : BitVec 13)) 25 ^^^ (425151166076909104464876440107049788059 : BitVec 129)) &&& 32767) :=
      xor_mask_congr (k := 15) _ _ _ h
    _ = 0 := by rw [ref25_phase3]; rfl

set_option maxRecDepth 10000 in
private theorem compactResult_phase3 :
    CarrierAbstract.search (w:=129) (5391659951529758302 : BitVec 64) 13 116 61552613038820501065788042454792201 = true := by
  decide +kernel

private theorem carrier_phase3 (tail : BitVec 13) :
    (evolve (initial3 tail) 25).extractLsb' 15 64 = 5391659951529758302 := by
  apply CarrierAbstract.search_sound 13 116 (61552613038820501065788042454792201 : BitVec 129) _ _ _ compactResult_phase3
  intro i hi
  simp only [initial3, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  simp [show ¬ 116 ≤ i by omega]
theorem quarter3 (tail : BitVec 13) : trace3 tail = true := by
  simp only [trace3, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨shield0_phase3 tail, shield1_phase3 tail⟩, shield2_phase3 tail⟩, shield3_phase3 tail⟩, shield4_phase3 tail⟩, shield5_phase3 tail⟩, shield6_phase3 tail⟩, shield7_phase3 tail⟩, shield8_phase3 tail⟩, shield9_phase3 tail⟩, shield10_phase3 tail⟩, shield11_phase3 tail⟩, shield12_phase3 tail⟩, shield13_phase3 tail⟩, shield14_phase3 tail⟩, shield15_phase3 tail⟩, shield16_phase3 tail⟩, shield17_phase3 tail⟩, shield18_phase3 tail⟩, shield19_phase3 tail⟩, shield20_phase3 tail⟩, shield21_phase3 tail⟩, shield22_phase3 tail⟩, shield23_phase3 tail⟩, shield24_phase3 tail⟩, shield25_phase3 tail⟩, carrier_phase3 tail⟩
end Ruliology.CellularAutomata.Rule30CarrierAbsorption.QuarterVerification
end

/- Dependency slice of CampaignQuarterCycle.lean -/
section
namespace Ruliology.CellularAutomata.Rule30CarrierAbsorption.QuarterVerification

end Ruliology.CellularAutomata.Rule30CarrierAbsorption.QuarterVerification
end

/- Dependency slice of CampaignQuarterLift.lean -/
section
namespace Ruliology.CellularAutomata.Rule30CarrierAbsorption.QuarterVerification

abbrev SpaceTime := Nat → Int → Bool

def Physical (x : SpaceTime) : Prop :=
  ∀ t p, x (t+1) p = (x t (p-1) ^^ (x t p || x t (p+1)))

def window (w : Nat) (x : Int → Bool) (origin : Int) : BitVec w :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin w => x (origin+i.val))).cast (by simp)

theorem window_bit (w : Nat) (x : Int → Bool) (origin : Int) (i : Nat) (hi : i < w) :
    (window w x origin).getLsbD i = x (origin+i) := by
  simp only [window, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, dite_true, Option.getD_some]

/-- A right-shifting coordinate system converts the Rule 30 update into
the one-sided update used by the finite-cone certificates. -/
theorem moving_cone {w : Nat} {x : SpaceTime} (phys : Physical x) (origin : Int)
    (input : BitVec w) (hinit : ∀ i, i < w → input.getLsbD i = x 0 (origin+i)) :
    ∀ t i, i+2*t < w → (evolve input t).getLsbD i = x t (origin+i+t) := by
  intro t
  induction t with
  | zero =>
    intro i hi
    simpa [evolve] using hinit i (by omega)
  | succ t ih =>
    intro i hi
    rw [evolve_bit, ih i (by omega), ih (i+1) (by omega), ih (i+2) (by omega), phys]
    have h0 : origin + (i : Int) + (t : Int) = origin + (i : Int) + ((t+1 : Nat) : Int) - 1 := by omega
    have h1 : origin + ((i+1 : Nat) : Int) + (t : Int) = origin + (i : Int) + ((t+1 : Nat) : Int) := by omega
    have h2 : origin + ((i+2 : Nat) : Int) + (t : Int) = origin + (i : Int) + ((t+1 : Nat) : Int) + 1 := by omega
    rw [h0, h1, h2]

theorem physical_prefix {x y : SpaceTime} (physX : Physical x) (physY : Physical y) (front : Int)
    (hinit : ∀ p, p < front → x 0 p = y 0 p) :
    ∀ (t : Nat) (p : Int), p+t < front → x t p = y t p := by
  intro t
  induction t with
  | zero =>
    intro p hp
    exact hinit p (by omega)
  | succ t ih =>
    intro p hp
    rw [physX, physY, ih (p-1) (by omega), ih p (by omega), ih (p+1) (by omega)]

theorem get_bit_of_xor_mask_zero {w k : Nat} {row ref : BitVec w}
    (h : ((row ^^^ ref) &&& BitVec.ofNat w (2^k-1)) = 0)
    {i : Nat} (hi : i < k) (hiw : i < w) :
    row.getLsbD i = ref.getLsbD i := by
  have hb := congrArg (fun bits : BitVec w => bits.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one, hi, hiw, decide_true, Bool.and_true] at hb
  cases ha : row.getLsbD i <;> cases hb' : ref.getLsbD i <;> simp_all

/-- Convert a 25-step shield and carrier certificate on a finite window
to the full-line shield through the last tick and the carrier translated
ten cells west. The rule evolves an arbitrary fixed initial wake. -/
theorem lift_quarter {w width : Nat} {x ether : SpaceTime}
    (physX : Physical x) (physE : Physical ether) (front : Int)
    (input : BitVec w) (result : BitVec width)
    (hw : 65+width ≤ w)
    (hwest : ∀ p, p < front → x 0 p = ether 0 p)
    (hinit : ∀ i, i < w → input.getLsbD i = x 0 (front-50+i))
    (hshield : ∀ t i, t ≤ 25 → i+t < 40 →
      (evolve input t).getLsbD i = ether t (front-50+i+t))
    (hcarrier : (evolve input 25).extractLsb' 15 width = result) :
    (∀ t p, t ≤ 25 → p < front-10 → x t p = ether t p) ∧
    (∀ i, i < width → x 25 (front-10+i) = result.getLsbD i) := by
  constructor
  · intro t p ht hp
    by_cases h : p < front-50+t
    · exact physical_prefix physX physE front hwest t p (by omega)
    · let i := (p-(front-50+t)).toNat
      have hp' : p = front-50+i+t := by
        dsimp [i]
        omega
      have hi : i+t < 40 := by omega
      have hbound : i+2*t < w := by omega
      rw [hp', ← moving_cone physX (front-50) input hinit t i hbound]
      exact hshield t i ht hi
  · intro i hi
    have hib : (15+i)+2*25 < w := by omega
    have hmove := moving_cone physX (front-50) input hinit 25 (15+i) hib
    have hp : front-50 + ((15+i : Nat) : Int) + (25 : Nat) = front-10+i := by omega
    rw [hp] at hmove
    rw [← hmove, ← hcarrier]
    simp [hi]

end Ruliology.CellularAutomata.Rule30CarrierAbsorption.QuarterVerification
end

/- Dependency slice of CampaignQuarterPhysical.lean -/
section
namespace Ruliology.CellularAutomata.Rule30CarrierAbsorption.QuarterVerification

open OrdinaryEther80 (ether ether_rule)

def ether80 (t : Nat) (p : Int) : Bool := ether t (((p+1) % 80).toNat)

theorem ether_translate (t : Nat) (p k : Int) :
    ether80 t (p+80*k) = ether80 t p := by
  have h : (p+80*k+1) % 80 = (p+1) % 80 := by omega
  simp [ether80, h]

theorem ether_physical (start : Nat) :
    Physical (fun t p => ether80 (start+t) p) := by
  intro t p
  let j : Nat := (p % 80).toNat
  have h0 : ((p-1+1)%80).toNat = j := by congr 1; omega
  have h1 : ((p+1)%80).toNat = (j+1)%80 := by dsimp [j]; omega
  have h2 : ((p+1+1)%80).toNat = (j+2)%80 := by dsimp [j]; omega
  have hp : start+(t+1) = start+t+1 := by omega
  simp only [ether80, h0, h1, h2, hp]
  simpa only [ether, Nat.mod_mod] using ether_rule (start+t) j

theorem seed_append {free k : Nat} (tail : BitVec free) (known : BitVec k) :
    (seed (w := free+k) known.toNat k tail) = tail ++ known := by
  apply BitVec.eq_of_getLsbD_eq_iff.2
  intro i hi
  simp only [seed, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_ofNat,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.testBit_toNat, hi,
    decide_true, Bool.true_and]
  by_cases hk : i < k
  · simp [hk]
  · have h : known.getLsbD i = false := BitVec.getLsbD_of_ge known i (by omega)
    have hm : i-k < free+k := by omega
    simp [hk, hm, h]

theorem window_append (w k : Nat) (x : Int → Bool) (origin : Int) :
    window w x (origin+k) ++ window k x origin = window (w+k) x origin := by
  apply BitVec.eq_of_getLsbD_eq_iff.2
  intro i hi
  rw [BitVec.getLsbD_append, window_bit _ _ _ _ hi]
  by_cases hk : i < k
  · rw [ite_eq_left hk, window_bit _ _ _ _ hk]
  · rw [ite_eq_right hk, window_bit _ _ _ _ (by omega)]
    congr 1
    omega

theorem known_prefix {k : Nat} {x : Int → Bool} {start : Nat} {front : Int}
    (carrier : BitVec k)
    (hwest : ∀ p, p < front → x p = ether80 start p)
    (hcarrier : ∀ i, i < k → x (front+i) = carrier.getLsbD i) :
    window (k+50) x (front-50) = carrier ++ window 50 (ether80 start) (front-50) := by
  apply BitVec.eq_of_getLsbD_eq_iff.2
  intro i hi
  rw [BitVec.getLsbD_append, window_bit _ _ _ _ hi]
  by_cases hk : i < 50
  · rw [ite_eq_left hk, window_bit _ _ _ _ hk]
    exact hwest _ (by omega)
  · rw [ite_eq_right hk, ← hcarrier _ (by omega)]
    congr 1
    omega

theorem known_prefix_translate (t : Nat) (p m : Int) :
    window 50 (ether80 t) (p+80*m) = window 50 (ether80 t) p := by
  apply BitVec.eq_of_getLsbD_eq_iff.2
  intro i hi
  rw [window_bit _ _ _ _ hi, window_bit _ _ _ _ hi]
  have h : p+80*m+(i : Int) = p+i+80*m := by omega
  rw [h, ether_translate]

end Ruliology.CellularAutomata.Rule30CarrierAbsorption.QuarterVerification
end

/- Dependency slice of CampaignQuarterPhysicalCycle.lean -/
section
namespace Ruliology.CellularAutomata.Rule30CarrierAbsorption.QuarterVerification

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem initialEther0 :
    (5391659951529758302 : BitVec 64) ++ window 50 (ether80 0) ((3 : Int)-50) =
      (6070469437154461503726746715846665 : BitVec 114) := by rfl
private theorem ether0_0 :
    window 40 (ether80 0) ((3 : Int)-50+0) =
      (950835116041 : BitVec 40) := by rfl
private theorem ether0_1 :
    window 40 (ether80 1) ((3 : Int)-50+1) =
      (698396460559 : BitVec 40) := by rfl
private theorem ether0_2 :
    window 40 (ether80 2) ((3 : Int)-50+2) =
      (392793650568 : BitVec 40) := by rfl
private theorem ether0_3 :
    window 40 (ether80 3) ((3 : Int)-50+3) =
      (431836007022 : BitVec 40) := by rfl
private theorem ether0_4 :
    window 40 (ether80 4) ((3 : Int)-50+4) =
      (686868753873 : BitVec 40) := by rfl
private theorem ether0_5 :
    window 40 (ether80 5) ((3 : Int)-50+5) =
      (1031127536173 : BitVec 40) := by rfl
private theorem ether0_6 :
    window 40 (ether80 6) ((3 : Int)-50+6) =
      (601798901682 : BitVec 40) := by rfl
private theorem ether0_7 :
    window 40 (ether80 7) ((3 : Int)-50+7) =
      (1009611161679 : BitVec 40) := by rfl
private theorem ether0_8 :
    window 40 (ether80 8) ((3 : Int)-50+8) =
      (89613545592 : BitVec 40) := by rfl
private theorem ether0_9 :
    window 40 (ether80 9) ((3 : Int)-50+9) =
      (943325948998 : BitVec 40) := by rfl
private theorem ether0_10 :
    window 40 (ether80 10) ((3 : Int)-50+10) =
      (156153172853 : BitVec 40) := by rfl
private theorem ether0_11 :
    window 40 (ether80 11) ((3 : Int)-50+11) =
      (1096903519882 : BitVec 40) := by rfl
private theorem ether0_12 :
    window 40 (ether80 12) ((3 : Int)-50+12) =
      (552438894957 : BitVec 40) := by rfl
private theorem ether0_13 :
    window 40 (ether80 13) ((3 : Int)-50+13) =
      (416344702354 : BitVec 40) := by rfl
private theorem ether0_14 :
    window 40 (ether80 14) ((3 : Int)-50+14) =
      (380307899007 : BitVec 40) := by rfl
private theorem ether0_15 :
    window 40 (ether80 15) ((3 : Int)-50+15) =
      (716908364736 : BitVec 40) := by rfl
private theorem ether0_16 :
    window 40 (ether80 16) ((3 : Int)-50+16) =
      (949537825328 : BitVec 40) := by rfl
private theorem ether0_17 :
    window 40 (ether80 17) ((3 : Int)-50+17) =
      (149713755052 : BitVec 40) := by rfl
private theorem ether0_18 :
    window 40 (ether80 18) ((3 : Int)-50+18) =
      (1078646764627 : BitVec 40) := by rfl
private theorem ether0_19 :
    window 40 (ether80 19) ((3 : Int)-50+19) =
      (21464648558 : BitVec 40) := by rfl
private theorem ether0_20 :
    window 40 (ether80 20) ((3 : Int)-50+20) =
      (32222735505 : BitVec 40) := by rfl
private theorem ether0_21 :
    window 40 (ether80 21) ((3 : Int)-50+21) =
      (843439936509 : BitVec 40) := by rfl
private theorem ether0_22 :
    window 40 (ether80 22) ((3 : Int)-50+22) =
      (237708779010 : BitVec 40) := by rfl
private theorem ether0_23 :
    window 40 (ether80 23) ((3 : Int)-50+23) =
      (999232835971 : BitVec 40) := by rfl
private theorem ether0_24 :
    window 40 (ether80 24) ((3 : Int)-50+24) =
      (98198412642 : BitVec 40) := by rfl
private theorem ether0_25 :
    window 40 (ether80 25) ((3 : Int)-50+25) =
      (932592722587 : BitVec 40) := by rfl
/-- Physical quarter 0, with all initial cells east of the input carrier free. -/
theorem physicalQuarter0 {x : SpaceTime} (law : Physical x) (m front : Int)
    (hfront : front = (3 : Int)+80*m)
    (hwest : ∀ p, p < front → x 0 p = ether80 0 p)
    (hhead : ∀ i : Nat, i < 64 → x 0 (front+i) = (5391659951529758302 : BitVec 64).getLsbD i) :
    (∀ (t : Nat) (p : Int), t ≤ 25 → p < front-10 → x t p = ether80 (0+t) p) ∧
    (∀ i : Nat, i < 64 → x 25 (front-10+i) = (2968378855019621686 : BitVec 64).getLsbD i) := by
  let tail : BitVec 15 := window 15 (x 0) (front+64)
  have prefixEq : window 114 (x 0) (front-50) = (6070469437154461503726746715846665 : BitVec 114) := by
    rw [known_prefix (5391659951529758302 : BitVec 64) hwest hhead]
    have hadd : front-50 = ((3 : Int)-50)+80*m := by omega
    rw [hadd, known_prefix_translate, initialEther0]
  have initialEq : initial0 tail = window 129 (x 0) (front-50) := by
    calc
      _ = tail ++ (6070469437154461503726746715846665 : BitVec 114) := seed_append tail (6070469437154461503726746715846665 : BitVec 114)
      _ = tail ++ window 114 (x 0) (front-50) := by rw [prefixEq]
      _ = _ := by
        dsimp only [tail]
        have hshift : front+64 = (front-50)+(114 : Nat) := by omega
        rw [hshift, window_append]
  have check := quarter0 tail
  simp only [trace0, Bool.and_eq_true, beq_iff_eq] at check
  obtain ⟨checks, hfinal⟩ := check
  obtain ⟨checks, h25⟩ := checks
  obtain ⟨checks, h24⟩ := checks
  obtain ⟨checks, h23⟩ := checks
  obtain ⟨checks, h22⟩ := checks
  obtain ⟨checks, h21⟩ := checks
  obtain ⟨checks, h20⟩ := checks
  obtain ⟨checks, h19⟩ := checks
  obtain ⟨checks, h18⟩ := checks
  obtain ⟨checks, h17⟩ := checks
  obtain ⟨checks, h16⟩ := checks
  obtain ⟨checks, h15⟩ := checks
  obtain ⟨checks, h14⟩ := checks
  obtain ⟨checks, h13⟩ := checks
  obtain ⟨checks, h12⟩ := checks
  obtain ⟨checks, h11⟩ := checks
  obtain ⟨checks, h10⟩ := checks
  obtain ⟨checks, h9⟩ := checks
  obtain ⟨checks, h8⟩ := checks
  obtain ⟨checks, h7⟩ := checks
  obtain ⟨checks, h6⟩ := checks
  obtain ⟨checks, h5⟩ := checks
  obtain ⟨checks, h4⟩ := checks
  obtain ⟨checks, h3⟩ := checks
  obtain ⟨checks, h2⟩ := checks
  obtain ⟨checks, h1⟩ := checks
  have h0 := checks
  apply lift_quarter law (ether_physical 0) front (initial0 tail) (2968378855019621686 : BitVec 64) (by decide) hwest
  · intro i hi
    rw [initialEq]
    exact window_bit _ _ _ _ hi
  · intro t i ht hi
    have __carrier_t_cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 25 := by omega
    rcases __carrier_t_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hbit : (evolve (initial0 tail) 0).getLsbD i = (368016415958616221077213383241673766921 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 40) (row := evolve (initial0 tail) 0)
          (ref := (368016415958616221077213383241673766921 : BitVec 129)) h0 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(0 : Nat) = ((3 : Int)-50+0+i)+80*m := by omega
      have hE := window_bit 40 (ether80 0) ((3 : Int)-50+0) i hpow
      rw [ether0_0] at hE
      have hw : (368016415958616221077213383241673766921 : BitVec 129).getLsbD i = (950835116041 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 368016415958616221077213383241673766921).getLsbD i = (BitVec.ofNat 40 368016415958616221077213383241673766921).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial0 tail) 1).getLsbD i = (291945240590393827179083507828821607951 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 39) (row := evolve (initial0 tail) 1)
          (ref := (291945240590393827179083507828821607951 : BitVec 129)) h1 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(1 : Nat) = ((3 : Int)-50+1+i)+80*m := by omega
      have hE := window_bit 40 (ether80 1) ((3 : Int)-50+1) i hpow
      rw [ether0_1] at hE
      have hw : (291945240590393827179083507828821607951 : BitVec 129).getLsbD i = (698396460559 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 291945240590393827179083507828821607951).getLsbD i = (BitVec.ofNat 40 291945240590393827179083507828821607951).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial0 tail) 2).getLsbD i = (388609433155148692092064900235987744136 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 38) (row := evolve (initial0 tail) 2)
          (ref := (388609433155148692092064900235987744136 : BitVec 129)) h2 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(2 : Nat) = ((3 : Int)-50+2+i)+80*m := by omega
      have hE := window_bit 40 (ether80 2) ((3 : Int)-50+2) i hpow
      rw [ether0_2] at hE
      have hw : (388609433155148692092064900235987744136 : BitVec 129).getLsbD i = (392793650568 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 388609433155148692092064900235987744136).getLsbD i = (BitVec.ofNat 40 388609433155148692092064900235987744136).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial0 tail) 3).getLsbD i = (339475196623882564006007330701126306414 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 37) (row := evolve (initial0 tail) 3)
          (ref := (339475196623882564006007330701126306414 : BitVec 129)) h3 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(3 : Nat) = ((3 : Int)-50+3+i)+80*m := by omega
      have hE := window_bit 40 (ether80 3) ((3 : Int)-50+3) i hpow
      rw [ether0_3] at hE
      have hw : (339475196623882564006007330701126306414 : BitVec 129).getLsbD i = (431836007022 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 339475196623882564006007330701126306414).getLsbD i = (BitVec.ofNat 40 339475196623882564006007330701126306414).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial0 tail) 4).getLsbD i = (511253923752651658289719872944736398801 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 36) (row := evolve (initial0 tail) 4)
          (ref := (511253923752651658289719872944736398801 : BitVec 129)) h4 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(4 : Nat) = ((3 : Int)-50+4+i)+80*m := by omega
      have hE := window_bit 40 (ether80 4) ((3 : Int)-50+4) i hpow
      rw [ether0_4] at hE
      have hw : (511253923752651658289719872944736398801 : BitVec 129).getLsbD i = (686868753873 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 511253923752651658289719872944736398801).getLsbD i = (BitVec.ofNat 40 511253923752651658289719872944736398801).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial0 tail) 5).getLsbD i = (128852444297147960145967610363834634797 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 35) (row := evolve (initial0 tail) 5)
          (ref := (128852444297147960145967610363834634797 : BitVec 129)) h5 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(5 : Nat) = ((3 : Int)-50+5+i)+80*m := by omega
      have hE := window_bit 40 (ether80 5) ((3 : Int)-50+5) i hpow
      rw [ether0_5] at hE
      have hw : (128852444297147960145967610363834634797 : BitVec 129).getLsbD i = (1031127536173 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 128852444297147960145967610363834634797).getLsbD i = (BitVec.ofNat 40 128852444297147960145967610363834634797).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial0 tail) 6).getLsbD i = (457981960780470484992776555513826672562 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 34) (row := evolve (initial0 tail) 6)
          (ref := (457981960780470484992776555513826672562 : BitVec 129)) h6 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(6 : Nat) = ((3 : Int)-50+6+i)+80*m := by omega
      have hE := window_bit 40 (ether80 6) ((3 : Int)-50+6) i hpow
      rw [ether0_6] at hE
      have hw : (457981960780470484992776555513826672562 : BitVec 129).getLsbD i = (601798901682 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 457981960780470484992776555513826672562).getLsbD i = (BitVec.ofNat 40 457981960780470484992776555513826672562).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial0 tail) 7).getLsbD i = (221872392301422060910710206479244443727 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 33) (row := evolve (initial0 tail) 7)
          (ref := (221872392301422060910710206479244443727 : BitVec 129)) h7 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(7 : Nat) = ((3 : Int)-50+7+i)+80*m := by omega
      have hE := window_bit 40 (ether80 7) ((3 : Int)-50+7) i hpow
      rw [ether0_7] at hE
      have hw : (221872392301422060910710206479244443727 : BitVec 129).getLsbD i = (1009611161679 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 221872392301422060910710206479244443727).getLsbD i = (BitVec.ofNat 40 221872392301422060910710206479244443727).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial0 tail) 8).getLsbD i = (293867723197519836652420418039963594872 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 32) (row := evolve (initial0 tail) 8)
          (ref := (293867723197519836652420418039963594872 : BitVec 129)) h8 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(8 : Nat) = ((3 : Int)-50+8+i)+80*m := by omega
      have hE := window_bit 40 (ether80 8) ((3 : Int)-50+8) i hpow
      rw [ether0_8] at hE
      have hw : (293867723197519836652420418039963594872 : BitVec 129).getLsbD i = (89613545592 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 293867723197519836652420418039963594872).getLsbD i = (BitVec.ofNat 40 293867723197519836652420418039963594872).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial0 tail) 9).getLsbD i = (386616529873681829029522342433756261446 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 31) (row := evolve (initial0 tail) 9)
          (ref := (386616529873681829029522342433756261446 : BitVec 129)) h9 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(9 : Nat) = ((3 : Int)-50+9+i)+80*m := by omega
      have hE := window_bit 40 (ether80 9) ((3 : Int)-50+9) i hpow
      rw [ether0_9] at hE
      have hw : (386616529873681829029522342433756261446 : BitVec 129).getLsbD i = (943325948998 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 386616529873681829029522342433756261446).getLsbD i = (BitVec.ofNat 40 386616529873681829029522342433756261446).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial0 tail) 10).getLsbD i = (674107371465429731267811001018401182581 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 30) (row := evolve (initial0 tail) 10)
          (ref := (674107371465429731267811001018401182581 : BitVec 129)) h10 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(10 : Nat) = ((3 : Int)-50+10+i)+80*m := by omega
      have hE := window_bit 40 (ether80 10) ((3 : Int)-50+10) i hpow
      rw [ether0_10] at hE
      have hw : (674107371465429731267811001018401182581 : BitVec 129).getLsbD i = (156153172853 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 674107371465429731267811001018401182581).getLsbD i = (BitVec.ofNat 40 674107371465429731267811001018401182581).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial0 tail) 11).getLsbD i = (6642986969951704757263694376672652938 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 29) (row := evolve (initial0 tail) 11)
          (ref := (6642986969951704757263694376672652938 : BitVec 129)) h11 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(11 : Nat) = ((3 : Int)-50+11+i)+80*m := by omega
      have hE := window_bit 40 (ether80 11) ((3 : Int)-50+11) i hpow
      rw [ether0_11] at hE
      have hw : (6642986969951704757263694376672652938 : BitVec 129).getLsbD i = (1096903519882 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 6642986969951704757263694376672652938).getLsbD i = (BitVec.ofNat 40 6642986969951704757263694376672652938).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial0 tail) 12).getLsbD i = (350254820535306754240991668047140655469 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 28) (row := evolve (initial0 tail) 12)
          (ref := (350254820535306754240991668047140655469 : BitVec 129)) h12 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(12 : Nat) = ((3 : Int)-50+12+i)+80*m := by omega
      have hE := window_bit 40 (ether80 12) ((3 : Int)-50+12) i hpow
      rw [ether0_12] at hE
      have hw : (350254820535306754240991668047140655469 : BitVec 129).getLsbD i = (552438894957 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 350254820535306754240991668047140655469).getLsbD i = (BitVec.ofNat 40 350254820535306754240991668047140655469).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial0 tail) 13).getLsbD i = (261032017034379245308466369792931265938 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 27) (row := evolve (initial0 tail) 13)
          (ref := (261032017034379245308466369792931265938 : BitVec 129)) h13 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(13 : Nat) = ((3 : Int)-50+13+i)+80*m := by omega
      have hE := window_bit 40 (ether80 13) ((3 : Int)-50+13) i hpow
      rw [ether0_13] at hE
      have hw : (261032017034379245308466369792931265938 : BitVec 129).getLsbD i = (416344702354 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 261032017034379245308466369792931265938).getLsbD i = (BitVec.ofNat 40 261032017034379245308466369792931265938).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial0 tail) 14).getLsbD i = (413849670727622633432183222106882703999 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 26) (row := evolve (initial0 tail) 14)
          (ref := (413849670727622633432183222106882703999 : BitVec 129)) h14 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(14 : Nat) = ((3 : Int)-50+14+i)+80*m := by omega
      have hE := window_bit 40 (ether80 14) ((3 : Int)-50+14) i hpow
      rw [ether0_14] at hE
      have hw : (413849670727622633432183222106882703999 : BitVec 129).getLsbD i = (380307899007 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 413849670727622633432183222106882703999).getLsbD i = (BitVec.ofNat 40 413849670727622633432183222106882703999).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial0 tail) 15).getLsbD i = (309247584054527912439115699729099490240 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 25) (row := evolve (initial0 tail) 15)
          (ref := (309247584054527912439115699729099490240 : BitVec 129)) h15 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(15 : Nat) = ((3 : Int)-50+15+i)+80*m := by omega
      have hE := window_bit 40 (ether80 15) ((3 : Int)-50+15) i hpow
      rw [ether0_15] at hE
      have hw : (309247584054527912439115699729099490240 : BitVec 129).getLsbD i = (716908364736 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 309247584054527912439115699729099490240).getLsbD i = (BitVec.ofNat 40 309247584054527912439115699729099490240).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial0 tail) 16).getLsbD i = (370673303621946924529181880015904399920 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 24) (row := evolve (initial0 tail) 16)
          (ref := (370673303621946924529181880015904399920 : BitVec 129)) h16 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(16 : Nat) = ((3 : Int)-50+16+i)+80*m := by omega
      have hE := window_bit 40 (ether80 16) ((3 : Int)-50+16) i hpow
      rw [ether0_16] at hE
      have hw : (370673303621946924529181880015904399920 : BitVec 129).getLsbD i = (949537825328 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 370673303621946924529181880015904399920).getLsbD i = (BitVec.ofNat 40 370673303621946924529181880015904399920).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial0 tail) 17).getLsbD i = (628905834830299361655243504102454500268 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 23) (row := evolve (initial0 tail) 17)
          (ref := (628905834830299361655243504102454500268 : BitVec 129)) h17 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(17 : Nat) = ((3 : Int)-50+17+i)+80*m := by omega
      have hE := window_bit 40 (ether80 17) ((3 : Int)-50+17) i hpow
      rw [ether0_17] at hE
      have hw : (628905834830299361655243504102454500268 : BitVec 129).getLsbD i = (149713755052 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 628905834830299361655243504102454500268).getLsbD i = (BitVec.ofNat 40 628905834830299361655243504102454500268).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial0 tail) 18).getLsbD i = (53143895759613638058109555013381223507 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 22) (row := evolve (initial0 tail) 18)
          (ref := (53143895759613638058109555013381223507 : BitVec 129)) h18 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(18 : Nat) = ((3 : Int)-50+18+i)+80*m := by omega
      have hE := window_bit 40 (ether80 18) ((3 : Int)-50+18) i hpow
      rw [ether0_18] at hE
      have hw : (53143895759613638058109555013381223507 : BitVec 129).getLsbD i = (1078646764627 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 53143895759613638058109555013381223507).getLsbD i = (BitVec.ofNat 40 53143895759613638058109555013381223507).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial0 tail) 19).getLsbD i = (79779628914946326220936484922979552110 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 21) (row := evolve (initial0 tail) 19)
          (ref := (79779628914946326220936484922979552110 : BitVec 129)) h19 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(19 : Nat) = ((3 : Int)-50+19+i)+80*m := by omega
      have hE := window_bit 40 (ether80 19) ((3 : Int)-50+19) i hpow
      rw [ether0_19] at hE
      have hw : (79779628914946326220936484922979552110 : BitVec 129).getLsbD i = (21464648558 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 79779628914946326220936484922979552110).getLsbD i = (BitVec.ofNat 40 79779628914946326220936484922979552110).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial0 tail) 20).getLsbD i = (46561934749403181687483313752840858769 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 20) (row := evolve (initial0 tail) 20)
          (ref := (46561934749403181687483313752840858769 : BitVec 129)) h20 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(20 : Nat) = ((3 : Int)-50+20+i)+80*m := by omega
      have hE := window_bit 40 (ether80 20) ((3 : Int)-50+20) i hpow
      rw [ether0_20] at hE
      have hw : (46561934749403181687483313752840858769 : BitVec 129).getLsbD i = (32222735505 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 46561934749403181687483313752840858769).getLsbD i = (BitVec.ofNat 40 46561934749403181687483313752840858769).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial0 tail) 21).getLsbD i = (588538430453473359750468917400915940349 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 19) (row := evolve (initial0 tail) 21)
          (ref := (588538430453473359750468917400915940349 : BitVec 129)) h21 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(21 : Nat) = ((3 : Int)-50+21+i)+80*m := by omega
      have hE := window_bit 40 (ether80 21) ((3 : Int)-50+21) i hpow
      rw [ether0_21] at hE
      have hw : (588538430453473359750468917400915940349 : BitVec 129).getLsbD i = (843439936509 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 588538430453473359750468917400915940349).getLsbD i = (BitVec.ofNat 40 588538430453473359750468917400915940349).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial0 tail) 22).getLsbD i = (432286470910592518732677953242186653186 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 18) (row := evolve (initial0 tail) 22)
          (ref := (432286470910592518732677953242186653186 : BitVec 129)) h22 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(22 : Nat) = ((3 : Int)-50+22+i)+80*m := by omega
      have hE := window_bit 40 (ether80 22) ((3 : Int)-50+22) i hpow
      rw [ether0_22] at hE
      have hw : (432286470910592518732677953242186653186 : BitVec 129).getLsbD i = (237708779010 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 432286470910592518732677953242186653186).getLsbD i = (BitVec.ofNat 40 432286470910592518732677953242186653186).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial0 tail) 23).getLsbD i = (243127493608067688526458180673089507715 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 17) (row := evolve (initial0 tail) 23)
          (ref := (243127493608067688526458180673089507715 : BitVec 129)) h23 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(23 : Nat) = ((3 : Int)-50+23+i)+80*m := by omega
      have hE := window_bit 40 (ether80 23) ((3 : Int)-50+23) i hpow
      rw [ether0_23] at hE
      have hw : (243127493608067688526458180673089507715 : BitVec 129).getLsbD i = (999232835971 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 243127493608067688526458180673089507715).getLsbD i = (BitVec.ofNat 40 243127493608067688526458180673089507715).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial0 tail) 24).getLsbD i = (267293541749256404754703528774881041762 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 16) (row := evolve (initial0 tail) 24)
          (ref := (267293541749256404754703528774881041762 : BitVec 129)) h24 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(24 : Nat) = ((3 : Int)-50+24+i)+80*m := by omega
      have hE := window_bit 40 (ether80 24) ((3 : Int)-50+24) i hpow
      rw [ether0_24] at hE
      have hw : (267293541749256404754703528774881041762 : BitVec 129).getLsbD i = (98198412642 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 267293541749256404754703528774881041762).getLsbD i = (BitVec.ofNat 40 267293541749256404754703528774881041762).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial0 tail) 25).getLsbD i = (425151166076909104464876440107049788059 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 15) (row := evolve (initial0 tail) 25)
          (ref := (425151166076909104464876440107049788059 : BitVec 129)) h25 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(25 : Nat) = ((3 : Int)-50+25+i)+80*m := by omega
      have hE := window_bit 40 (ether80 25) ((3 : Int)-50+25) i hpow
      rw [ether0_25] at hE
      have hw : (425151166076909104464876440107049788059 : BitVec 129).getLsbD i = (932592722587 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 425151166076909104464876440107049788059).getLsbD i = (BitVec.ofNat 40 425151166076909104464876440107049788059).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
  · exact hfinal

private theorem initialEther1 :
    (2968378855019621686 : BitVec 64) ++ window 50 (ether80 25) ((-7 : Int)-50) =
      (3342097476340206949059431263926281 : BitVec 114) := by rfl
private theorem ether1_0 :
    window 40 (ether80 25) ((-7 : Int)-50+0) =
      (950835116041 : BitVec 40) := by rfl
private theorem ether1_1 :
    window 40 (ether80 26) ((-7 : Int)-50+1) =
      (698396460559 : BitVec 40) := by rfl
private theorem ether1_2 :
    window 40 (ether80 27) ((-7 : Int)-50+2) =
      (392793650568 : BitVec 40) := by rfl
private theorem ether1_3 :
    window 40 (ether80 28) ((-7 : Int)-50+3) =
      (431836007022 : BitVec 40) := by rfl
private theorem ether1_4 :
    window 40 (ether80 29) ((-7 : Int)-50+4) =
      (686868753873 : BitVec 40) := by rfl
private theorem ether1_5 :
    window 40 (ether80 30) ((-7 : Int)-50+5) =
      (1031127536173 : BitVec 40) := by rfl
private theorem ether1_6 :
    window 40 (ether80 31) ((-7 : Int)-50+6) =
      (601798901682 : BitVec 40) := by rfl
private theorem ether1_7 :
    window 40 (ether80 32) ((-7 : Int)-50+7) =
      (1009611161679 : BitVec 40) := by rfl
private theorem ether1_8 :
    window 40 (ether80 33) ((-7 : Int)-50+8) =
      (89613545592 : BitVec 40) := by rfl
private theorem ether1_9 :
    window 40 (ether80 34) ((-7 : Int)-50+9) =
      (943325948998 : BitVec 40) := by rfl
private theorem ether1_10 :
    window 40 (ether80 35) ((-7 : Int)-50+10) =
      (156153172853 : BitVec 40) := by rfl
private theorem ether1_11 :
    window 40 (ether80 36) ((-7 : Int)-50+11) =
      (1096903519882 : BitVec 40) := by rfl
private theorem ether1_12 :
    window 40 (ether80 37) ((-7 : Int)-50+12) =
      (552438894957 : BitVec 40) := by rfl
private theorem ether1_13 :
    window 40 (ether80 38) ((-7 : Int)-50+13) =
      (416344702354 : BitVec 40) := by rfl
private theorem ether1_14 :
    window 40 (ether80 39) ((-7 : Int)-50+14) =
      (380307899007 : BitVec 40) := by rfl
private theorem ether1_15 :
    window 40 (ether80 40) ((-7 : Int)-50+15) =
      (716908364736 : BitVec 40) := by rfl
private theorem ether1_16 :
    window 40 (ether80 41) ((-7 : Int)-50+16) =
      (949537825328 : BitVec 40) := by rfl
private theorem ether1_17 :
    window 40 (ether80 42) ((-7 : Int)-50+17) =
      (149713755052 : BitVec 40) := by rfl
private theorem ether1_18 :
    window 40 (ether80 43) ((-7 : Int)-50+18) =
      (1078646764627 : BitVec 40) := by rfl
private theorem ether1_19 :
    window 40 (ether80 44) ((-7 : Int)-50+19) =
      (21464648558 : BitVec 40) := by rfl
private theorem ether1_20 :
    window 40 (ether80 45) ((-7 : Int)-50+20) =
      (32222735505 : BitVec 40) := by rfl
private theorem ether1_21 :
    window 40 (ether80 46) ((-7 : Int)-50+21) =
      (843439936509 : BitVec 40) := by rfl
private theorem ether1_22 :
    window 40 (ether80 47) ((-7 : Int)-50+22) =
      (237708779010 : BitVec 40) := by rfl
private theorem ether1_23 :
    window 40 (ether80 48) ((-7 : Int)-50+23) =
      (999232835971 : BitVec 40) := by rfl
private theorem ether1_24 :
    window 40 (ether80 49) ((-7 : Int)-50+24) =
      (98198412642 : BitVec 40) := by rfl
private theorem ether1_25 :
    window 40 (ether80 50) ((-7 : Int)-50+25) =
      (932592722587 : BitVec 40) := by rfl
/-- Physical quarter 1, with all initial cells east of the input carrier free. -/
theorem physicalQuarter1 {x : SpaceTime} (law : Physical x) (m front : Int)
    (hfront : front = (-7 : Int)+80*m)
    (hwest : ∀ p, p < front → x 0 p = ether80 25 p)
    (hhead : ∀ i : Nat, i < 64 → x 0 (front+i) = (2968378855019621686 : BitVec 64).getLsbD i) :
    (∀ (t : Nat) (p : Int), t ≤ 25 → p < front-10 → x t p = ether80 (25+t) p) ∧
    (∀ i : Nat, i < 64 → x 25 (front-10+i) = (6733732640486166110 : BitVec 64).getLsbD i) := by
  let tail : BitVec 15 := window 15 (x 0) (front+64)
  have prefixEq : window 114 (x 0) (front-50) = (3342097476340206949059431263926281 : BitVec 114) := by
    rw [known_prefix (2968378855019621686 : BitVec 64) hwest hhead]
    have hadd : front-50 = ((-7 : Int)-50)+80*m := by omega
    rw [hadd, known_prefix_translate, initialEther1]
  have initialEq : initial1 tail = window 129 (x 0) (front-50) := by
    calc
      _ = tail ++ (3342097476340206949059431263926281 : BitVec 114) := seed_append tail (3342097476340206949059431263926281 : BitVec 114)
      _ = tail ++ window 114 (x 0) (front-50) := by rw [prefixEq]
      _ = _ := by
        dsimp only [tail]
        have hshift : front+64 = (front-50)+(114 : Nat) := by omega
        rw [hshift, window_append]
  have check := quarter1 tail
  simp only [trace1, Bool.and_eq_true, beq_iff_eq] at check
  obtain ⟨checks, hfinal⟩ := check
  obtain ⟨checks, h25⟩ := checks
  obtain ⟨checks, h24⟩ := checks
  obtain ⟨checks, h23⟩ := checks
  obtain ⟨checks, h22⟩ := checks
  obtain ⟨checks, h21⟩ := checks
  obtain ⟨checks, h20⟩ := checks
  obtain ⟨checks, h19⟩ := checks
  obtain ⟨checks, h18⟩ := checks
  obtain ⟨checks, h17⟩ := checks
  obtain ⟨checks, h16⟩ := checks
  obtain ⟨checks, h15⟩ := checks
  obtain ⟨checks, h14⟩ := checks
  obtain ⟨checks, h13⟩ := checks
  obtain ⟨checks, h12⟩ := checks
  obtain ⟨checks, h11⟩ := checks
  obtain ⟨checks, h10⟩ := checks
  obtain ⟨checks, h9⟩ := checks
  obtain ⟨checks, h8⟩ := checks
  obtain ⟨checks, h7⟩ := checks
  obtain ⟨checks, h6⟩ := checks
  obtain ⟨checks, h5⟩ := checks
  obtain ⟨checks, h4⟩ := checks
  obtain ⟨checks, h3⟩ := checks
  obtain ⟨checks, h2⟩ := checks
  obtain ⟨checks, h1⟩ := checks
  have h0 := checks
  apply lift_quarter law (ether_physical 25) front (initial1 tail) (6733732640486166110 : BitVec 64) (by decide) hwest
  · intro i hi
    rw [initialEq]
    exact window_bit _ _ _ _ hi
  · intro t i ht hi
    have __carrier_t_cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 25 := by omega
    rcases __carrier_t_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hbit : (evolve (initial1 tail) 0).getLsbD i = (368016415958616221077213383241673766921 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 40) (row := evolve (initial1 tail) 0)
          (ref := (368016415958616221077213383241673766921 : BitVec 129)) h0 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(0 : Nat) = ((-7 : Int)-50+0+i)+80*m := by omega
      have hE := window_bit 40 (ether80 25) ((-7 : Int)-50+0) i hpow
      rw [ether1_0] at hE
      have hw : (368016415958616221077213383241673766921 : BitVec 129).getLsbD i = (950835116041 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 368016415958616221077213383241673766921).getLsbD i = (BitVec.ofNat 40 368016415958616221077213383241673766921).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial1 tail) 1).getLsbD i = (291945240590393827179083507828821607951 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 39) (row := evolve (initial1 tail) 1)
          (ref := (291945240590393827179083507828821607951 : BitVec 129)) h1 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(1 : Nat) = ((-7 : Int)-50+1+i)+80*m := by omega
      have hE := window_bit 40 (ether80 26) ((-7 : Int)-50+1) i hpow
      rw [ether1_1] at hE
      have hw : (291945240590393827179083507828821607951 : BitVec 129).getLsbD i = (698396460559 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 291945240590393827179083507828821607951).getLsbD i = (BitVec.ofNat 40 291945240590393827179083507828821607951).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial1 tail) 2).getLsbD i = (388609433155148692092064900235987744136 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 38) (row := evolve (initial1 tail) 2)
          (ref := (388609433155148692092064900235987744136 : BitVec 129)) h2 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(2 : Nat) = ((-7 : Int)-50+2+i)+80*m := by omega
      have hE := window_bit 40 (ether80 27) ((-7 : Int)-50+2) i hpow
      rw [ether1_2] at hE
      have hw : (388609433155148692092064900235987744136 : BitVec 129).getLsbD i = (392793650568 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 388609433155148692092064900235987744136).getLsbD i = (BitVec.ofNat 40 388609433155148692092064900235987744136).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial1 tail) 3).getLsbD i = (339475196623882564006007330701126306414 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 37) (row := evolve (initial1 tail) 3)
          (ref := (339475196623882564006007330701126306414 : BitVec 129)) h3 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(3 : Nat) = ((-7 : Int)-50+3+i)+80*m := by omega
      have hE := window_bit 40 (ether80 28) ((-7 : Int)-50+3) i hpow
      rw [ether1_3] at hE
      have hw : (339475196623882564006007330701126306414 : BitVec 129).getLsbD i = (431836007022 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 339475196623882564006007330701126306414).getLsbD i = (BitVec.ofNat 40 339475196623882564006007330701126306414).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial1 tail) 4).getLsbD i = (511253923752651658289719872944736398801 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 36) (row := evolve (initial1 tail) 4)
          (ref := (511253923752651658289719872944736398801 : BitVec 129)) h4 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(4 : Nat) = ((-7 : Int)-50+4+i)+80*m := by omega
      have hE := window_bit 40 (ether80 29) ((-7 : Int)-50+4) i hpow
      rw [ether1_4] at hE
      have hw : (511253923752651658289719872944736398801 : BitVec 129).getLsbD i = (686868753873 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 511253923752651658289719872944736398801).getLsbD i = (BitVec.ofNat 40 511253923752651658289719872944736398801).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial1 tail) 5).getLsbD i = (128852444297147960145967610363834634797 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 35) (row := evolve (initial1 tail) 5)
          (ref := (128852444297147960145967610363834634797 : BitVec 129)) h5 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(5 : Nat) = ((-7 : Int)-50+5+i)+80*m := by omega
      have hE := window_bit 40 (ether80 30) ((-7 : Int)-50+5) i hpow
      rw [ether1_5] at hE
      have hw : (128852444297147960145967610363834634797 : BitVec 129).getLsbD i = (1031127536173 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 128852444297147960145967610363834634797).getLsbD i = (BitVec.ofNat 40 128852444297147960145967610363834634797).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial1 tail) 6).getLsbD i = (457981960780470484992776555513826672562 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 34) (row := evolve (initial1 tail) 6)
          (ref := (457981960780470484992776555513826672562 : BitVec 129)) h6 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(6 : Nat) = ((-7 : Int)-50+6+i)+80*m := by omega
      have hE := window_bit 40 (ether80 31) ((-7 : Int)-50+6) i hpow
      rw [ether1_6] at hE
      have hw : (457981960780470484992776555513826672562 : BitVec 129).getLsbD i = (601798901682 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 457981960780470484992776555513826672562).getLsbD i = (BitVec.ofNat 40 457981960780470484992776555513826672562).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial1 tail) 7).getLsbD i = (221872392301422060910710206479244443727 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 33) (row := evolve (initial1 tail) 7)
          (ref := (221872392301422060910710206479244443727 : BitVec 129)) h7 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(7 : Nat) = ((-7 : Int)-50+7+i)+80*m := by omega
      have hE := window_bit 40 (ether80 32) ((-7 : Int)-50+7) i hpow
      rw [ether1_7] at hE
      have hw : (221872392301422060910710206479244443727 : BitVec 129).getLsbD i = (1009611161679 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 221872392301422060910710206479244443727).getLsbD i = (BitVec.ofNat 40 221872392301422060910710206479244443727).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial1 tail) 8).getLsbD i = (293867723197519836652420418039963594872 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 32) (row := evolve (initial1 tail) 8)
          (ref := (293867723197519836652420418039963594872 : BitVec 129)) h8 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(8 : Nat) = ((-7 : Int)-50+8+i)+80*m := by omega
      have hE := window_bit 40 (ether80 33) ((-7 : Int)-50+8) i hpow
      rw [ether1_8] at hE
      have hw : (293867723197519836652420418039963594872 : BitVec 129).getLsbD i = (89613545592 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 293867723197519836652420418039963594872).getLsbD i = (BitVec.ofNat 40 293867723197519836652420418039963594872).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial1 tail) 9).getLsbD i = (386616529873681829029522342433756261446 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 31) (row := evolve (initial1 tail) 9)
          (ref := (386616529873681829029522342433756261446 : BitVec 129)) h9 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(9 : Nat) = ((-7 : Int)-50+9+i)+80*m := by omega
      have hE := window_bit 40 (ether80 34) ((-7 : Int)-50+9) i hpow
      rw [ether1_9] at hE
      have hw : (386616529873681829029522342433756261446 : BitVec 129).getLsbD i = (943325948998 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 386616529873681829029522342433756261446).getLsbD i = (BitVec.ofNat 40 386616529873681829029522342433756261446).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial1 tail) 10).getLsbD i = (674107371465429731267811001018401182581 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 30) (row := evolve (initial1 tail) 10)
          (ref := (674107371465429731267811001018401182581 : BitVec 129)) h10 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(10 : Nat) = ((-7 : Int)-50+10+i)+80*m := by omega
      have hE := window_bit 40 (ether80 35) ((-7 : Int)-50+10) i hpow
      rw [ether1_10] at hE
      have hw : (674107371465429731267811001018401182581 : BitVec 129).getLsbD i = (156153172853 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 674107371465429731267811001018401182581).getLsbD i = (BitVec.ofNat 40 674107371465429731267811001018401182581).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial1 tail) 11).getLsbD i = (6642986969951704757263694376672652938 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 29) (row := evolve (initial1 tail) 11)
          (ref := (6642986969951704757263694376672652938 : BitVec 129)) h11 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(11 : Nat) = ((-7 : Int)-50+11+i)+80*m := by omega
      have hE := window_bit 40 (ether80 36) ((-7 : Int)-50+11) i hpow
      rw [ether1_11] at hE
      have hw : (6642986969951704757263694376672652938 : BitVec 129).getLsbD i = (1096903519882 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 6642986969951704757263694376672652938).getLsbD i = (BitVec.ofNat 40 6642986969951704757263694376672652938).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial1 tail) 12).getLsbD i = (350254820535306754240991668047140655469 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 28) (row := evolve (initial1 tail) 12)
          (ref := (350254820535306754240991668047140655469 : BitVec 129)) h12 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(12 : Nat) = ((-7 : Int)-50+12+i)+80*m := by omega
      have hE := window_bit 40 (ether80 37) ((-7 : Int)-50+12) i hpow
      rw [ether1_12] at hE
      have hw : (350254820535306754240991668047140655469 : BitVec 129).getLsbD i = (552438894957 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 350254820535306754240991668047140655469).getLsbD i = (BitVec.ofNat 40 350254820535306754240991668047140655469).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial1 tail) 13).getLsbD i = (261032017034379245308466369792931265938 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 27) (row := evolve (initial1 tail) 13)
          (ref := (261032017034379245308466369792931265938 : BitVec 129)) h13 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(13 : Nat) = ((-7 : Int)-50+13+i)+80*m := by omega
      have hE := window_bit 40 (ether80 38) ((-7 : Int)-50+13) i hpow
      rw [ether1_13] at hE
      have hw : (261032017034379245308466369792931265938 : BitVec 129).getLsbD i = (416344702354 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 261032017034379245308466369792931265938).getLsbD i = (BitVec.ofNat 40 261032017034379245308466369792931265938).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial1 tail) 14).getLsbD i = (413849670727622633432183222106882703999 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 26) (row := evolve (initial1 tail) 14)
          (ref := (413849670727622633432183222106882703999 : BitVec 129)) h14 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(14 : Nat) = ((-7 : Int)-50+14+i)+80*m := by omega
      have hE := window_bit 40 (ether80 39) ((-7 : Int)-50+14) i hpow
      rw [ether1_14] at hE
      have hw : (413849670727622633432183222106882703999 : BitVec 129).getLsbD i = (380307899007 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 413849670727622633432183222106882703999).getLsbD i = (BitVec.ofNat 40 413849670727622633432183222106882703999).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial1 tail) 15).getLsbD i = (309247584054527912439115699729099490240 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 25) (row := evolve (initial1 tail) 15)
          (ref := (309247584054527912439115699729099490240 : BitVec 129)) h15 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(15 : Nat) = ((-7 : Int)-50+15+i)+80*m := by omega
      have hE := window_bit 40 (ether80 40) ((-7 : Int)-50+15) i hpow
      rw [ether1_15] at hE
      have hw : (309247584054527912439115699729099490240 : BitVec 129).getLsbD i = (716908364736 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 309247584054527912439115699729099490240).getLsbD i = (BitVec.ofNat 40 309247584054527912439115699729099490240).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial1 tail) 16).getLsbD i = (370673303621946924529181880015904399920 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 24) (row := evolve (initial1 tail) 16)
          (ref := (370673303621946924529181880015904399920 : BitVec 129)) h16 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(16 : Nat) = ((-7 : Int)-50+16+i)+80*m := by omega
      have hE := window_bit 40 (ether80 41) ((-7 : Int)-50+16) i hpow
      rw [ether1_16] at hE
      have hw : (370673303621946924529181880015904399920 : BitVec 129).getLsbD i = (949537825328 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 370673303621946924529181880015904399920).getLsbD i = (BitVec.ofNat 40 370673303621946924529181880015904399920).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial1 tail) 17).getLsbD i = (628905834830299361655243504102454500268 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 23) (row := evolve (initial1 tail) 17)
          (ref := (628905834830299361655243504102454500268 : BitVec 129)) h17 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(17 : Nat) = ((-7 : Int)-50+17+i)+80*m := by omega
      have hE := window_bit 40 (ether80 42) ((-7 : Int)-50+17) i hpow
      rw [ether1_17] at hE
      have hw : (628905834830299361655243504102454500268 : BitVec 129).getLsbD i = (149713755052 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 628905834830299361655243504102454500268).getLsbD i = (BitVec.ofNat 40 628905834830299361655243504102454500268).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial1 tail) 18).getLsbD i = (53143895759613638058109555013381223507 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 22) (row := evolve (initial1 tail) 18)
          (ref := (53143895759613638058109555013381223507 : BitVec 129)) h18 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(18 : Nat) = ((-7 : Int)-50+18+i)+80*m := by omega
      have hE := window_bit 40 (ether80 43) ((-7 : Int)-50+18) i hpow
      rw [ether1_18] at hE
      have hw : (53143895759613638058109555013381223507 : BitVec 129).getLsbD i = (1078646764627 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 53143895759613638058109555013381223507).getLsbD i = (BitVec.ofNat 40 53143895759613638058109555013381223507).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial1 tail) 19).getLsbD i = (79779628914946326220936484922979552110 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 21) (row := evolve (initial1 tail) 19)
          (ref := (79779628914946326220936484922979552110 : BitVec 129)) h19 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(19 : Nat) = ((-7 : Int)-50+19+i)+80*m := by omega
      have hE := window_bit 40 (ether80 44) ((-7 : Int)-50+19) i hpow
      rw [ether1_19] at hE
      have hw : (79779628914946326220936484922979552110 : BitVec 129).getLsbD i = (21464648558 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 79779628914946326220936484922979552110).getLsbD i = (BitVec.ofNat 40 79779628914946326220936484922979552110).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial1 tail) 20).getLsbD i = (46561934749403181687483313752840858769 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 20) (row := evolve (initial1 tail) 20)
          (ref := (46561934749403181687483313752840858769 : BitVec 129)) h20 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(20 : Nat) = ((-7 : Int)-50+20+i)+80*m := by omega
      have hE := window_bit 40 (ether80 45) ((-7 : Int)-50+20) i hpow
      rw [ether1_20] at hE
      have hw : (46561934749403181687483313752840858769 : BitVec 129).getLsbD i = (32222735505 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 46561934749403181687483313752840858769).getLsbD i = (BitVec.ofNat 40 46561934749403181687483313752840858769).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial1 tail) 21).getLsbD i = (588538430453473359750468917400915940349 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 19) (row := evolve (initial1 tail) 21)
          (ref := (588538430453473359750468917400915940349 : BitVec 129)) h21 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(21 : Nat) = ((-7 : Int)-50+21+i)+80*m := by omega
      have hE := window_bit 40 (ether80 46) ((-7 : Int)-50+21) i hpow
      rw [ether1_21] at hE
      have hw : (588538430453473359750468917400915940349 : BitVec 129).getLsbD i = (843439936509 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 588538430453473359750468917400915940349).getLsbD i = (BitVec.ofNat 40 588538430453473359750468917400915940349).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial1 tail) 22).getLsbD i = (432286470910592518732677953242186653186 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 18) (row := evolve (initial1 tail) 22)
          (ref := (432286470910592518732677953242186653186 : BitVec 129)) h22 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(22 : Nat) = ((-7 : Int)-50+22+i)+80*m := by omega
      have hE := window_bit 40 (ether80 47) ((-7 : Int)-50+22) i hpow
      rw [ether1_22] at hE
      have hw : (432286470910592518732677953242186653186 : BitVec 129).getLsbD i = (237708779010 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 432286470910592518732677953242186653186).getLsbD i = (BitVec.ofNat 40 432286470910592518732677953242186653186).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial1 tail) 23).getLsbD i = (243127493608067688526458180673089507715 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 17) (row := evolve (initial1 tail) 23)
          (ref := (243127493608067688526458180673089507715 : BitVec 129)) h23 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(23 : Nat) = ((-7 : Int)-50+23+i)+80*m := by omega
      have hE := window_bit 40 (ether80 48) ((-7 : Int)-50+23) i hpow
      rw [ether1_23] at hE
      have hw : (243127493608067688526458180673089507715 : BitVec 129).getLsbD i = (999232835971 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 243127493608067688526458180673089507715).getLsbD i = (BitVec.ofNat 40 243127493608067688526458180673089507715).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial1 tail) 24).getLsbD i = (267293541749256404754703528774881041762 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 16) (row := evolve (initial1 tail) 24)
          (ref := (267293541749256404754703528774881041762 : BitVec 129)) h24 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(24 : Nat) = ((-7 : Int)-50+24+i)+80*m := by omega
      have hE := window_bit 40 (ether80 49) ((-7 : Int)-50+24) i hpow
      rw [ether1_24] at hE
      have hw : (267293541749256404754703528774881041762 : BitVec 129).getLsbD i = (98198412642 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 267293541749256404754703528774881041762).getLsbD i = (BitVec.ofNat 40 267293541749256404754703528774881041762).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial1 tail) 25).getLsbD i = (425151166076909104464876440107049788059 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 15) (row := evolve (initial1 tail) 25)
          (ref := (425151166076909104464876440107049788059 : BitVec 129)) h25 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(25 : Nat) = ((-7 : Int)-50+25+i)+80*m := by omega
      have hE := window_bit 40 (ether80 50) ((-7 : Int)-50+25) i hpow
      rw [ether1_25] at hE
      have hw : (425151166076909104464876440107049788059 : BitVec 129).getLsbD i = (932592722587 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 425151166076909104464876440107049788059).getLsbD i = (BitVec.ofNat 40 425151166076909104464876440107049788059).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
  · exact hfinal

private theorem initialEther2 :
    (6733732640486166110 : BitVec 64) ++ window 50 (ether80 50) ((-17 : Int)-50) =
      (7581508952626510950310816936654857 : BitVec 114) := by rfl
private theorem ether2_0 :
    window 40 (ether80 50) ((-17 : Int)-50+0) =
      (950835116041 : BitVec 40) := by rfl
private theorem ether2_1 :
    window 40 (ether80 51) ((-17 : Int)-50+1) =
      (698396460559 : BitVec 40) := by rfl
private theorem ether2_2 :
    window 40 (ether80 52) ((-17 : Int)-50+2) =
      (392793650568 : BitVec 40) := by rfl
private theorem ether2_3 :
    window 40 (ether80 53) ((-17 : Int)-50+3) =
      (431836007022 : BitVec 40) := by rfl
private theorem ether2_4 :
    window 40 (ether80 54) ((-17 : Int)-50+4) =
      (686868753873 : BitVec 40) := by rfl
private theorem ether2_5 :
    window 40 (ether80 55) ((-17 : Int)-50+5) =
      (1031127536173 : BitVec 40) := by rfl
private theorem ether2_6 :
    window 40 (ether80 56) ((-17 : Int)-50+6) =
      (601798901682 : BitVec 40) := by rfl
private theorem ether2_7 :
    window 40 (ether80 57) ((-17 : Int)-50+7) =
      (1009611161679 : BitVec 40) := by rfl
private theorem ether2_8 :
    window 40 (ether80 58) ((-17 : Int)-50+8) =
      (89613545592 : BitVec 40) := by rfl
private theorem ether2_9 :
    window 40 (ether80 59) ((-17 : Int)-50+9) =
      (943325948998 : BitVec 40) := by rfl
private theorem ether2_10 :
    window 40 (ether80 60) ((-17 : Int)-50+10) =
      (156153172853 : BitVec 40) := by rfl
private theorem ether2_11 :
    window 40 (ether80 61) ((-17 : Int)-50+11) =
      (1096903519882 : BitVec 40) := by rfl
private theorem ether2_12 :
    window 40 (ether80 62) ((-17 : Int)-50+12) =
      (552438894957 : BitVec 40) := by rfl
private theorem ether2_13 :
    window 40 (ether80 63) ((-17 : Int)-50+13) =
      (416344702354 : BitVec 40) := by rfl
private theorem ether2_14 :
    window 40 (ether80 64) ((-17 : Int)-50+14) =
      (380307899007 : BitVec 40) := by rfl
private theorem ether2_15 :
    window 40 (ether80 65) ((-17 : Int)-50+15) =
      (716908364736 : BitVec 40) := by rfl
private theorem ether2_16 :
    window 40 (ether80 66) ((-17 : Int)-50+16) =
      (949537825328 : BitVec 40) := by rfl
private theorem ether2_17 :
    window 40 (ether80 67) ((-17 : Int)-50+17) =
      (149713755052 : BitVec 40) := by rfl
private theorem ether2_18 :
    window 40 (ether80 68) ((-17 : Int)-50+18) =
      (1078646764627 : BitVec 40) := by rfl
private theorem ether2_19 :
    window 40 (ether80 69) ((-17 : Int)-50+19) =
      (21464648558 : BitVec 40) := by rfl
private theorem ether2_20 :
    window 40 (ether80 70) ((-17 : Int)-50+20) =
      (32222735505 : BitVec 40) := by rfl
private theorem ether2_21 :
    window 40 (ether80 71) ((-17 : Int)-50+21) =
      (843439936509 : BitVec 40) := by rfl
private theorem ether2_22 :
    window 40 (ether80 72) ((-17 : Int)-50+22) =
      (237708779010 : BitVec 40) := by rfl
private theorem ether2_23 :
    window 40 (ether80 73) ((-17 : Int)-50+23) =
      (999232835971 : BitVec 40) := by rfl
private theorem ether2_24 :
    window 40 (ether80 74) ((-17 : Int)-50+24) =
      (98198412642 : BitVec 40) := by rfl
private theorem ether2_25 :
    window 40 (ether80 75) ((-17 : Int)-50+25) =
      (932592722587 : BitVec 40) := by rfl
/-- Physical quarter 2, with all initial cells east of the input carrier free. -/
theorem physicalQuarter2 {x : SpaceTime} (law : Physical x) (m front : Int)
    (hfront : front = (-17 : Int)+80*m)
    (hwest : ∀ p, p < front → x 0 p = ether80 50 p)
    (hhead : ∀ i : Nat, i < 64 → x 0 (front+i) = (6733732640486166110 : BitVec 64).getLsbD i) :
    (∀ (t : Nat) (p : Int), t ≤ 25 → p < front-10 → x t p = ether80 (50+t) p) ∧
    (∀ i : Nat, i < 66 → x 25 (front-10+i) = (54669702577232915766 : BitVec 66).getLsbD i) := by
  let tail : BitVec 17 := window 17 (x 0) (front+64)
  have prefixEq : window 114 (x 0) (front-50) = (7581508952626510950310816936654857 : BitVec 114) := by
    rw [known_prefix (6733732640486166110 : BitVec 64) hwest hhead]
    have hadd : front-50 = ((-17 : Int)-50)+80*m := by omega
    rw [hadd, known_prefix_translate, initialEther2]
  have initialEq : initial2 tail = window 131 (x 0) (front-50) := by
    calc
      _ = tail ++ (7581508952626510950310816936654857 : BitVec 114) := seed_append tail (7581508952626510950310816936654857 : BitVec 114)
      _ = tail ++ window 114 (x 0) (front-50) := by rw [prefixEq]
      _ = _ := by
        dsimp only [tail]
        have hshift : front+64 = (front-50)+(114 : Nat) := by omega
        rw [hshift, window_append]
  have check := quarter2 tail
  simp only [trace2, Bool.and_eq_true, beq_iff_eq] at check
  obtain ⟨checks, hfinal⟩ := check
  obtain ⟨checks, h25⟩ := checks
  obtain ⟨checks, h24⟩ := checks
  obtain ⟨checks, h23⟩ := checks
  obtain ⟨checks, h22⟩ := checks
  obtain ⟨checks, h21⟩ := checks
  obtain ⟨checks, h20⟩ := checks
  obtain ⟨checks, h19⟩ := checks
  obtain ⟨checks, h18⟩ := checks
  obtain ⟨checks, h17⟩ := checks
  obtain ⟨checks, h16⟩ := checks
  obtain ⟨checks, h15⟩ := checks
  obtain ⟨checks, h14⟩ := checks
  obtain ⟨checks, h13⟩ := checks
  obtain ⟨checks, h12⟩ := checks
  obtain ⟨checks, h11⟩ := checks
  obtain ⟨checks, h10⟩ := checks
  obtain ⟨checks, h9⟩ := checks
  obtain ⟨checks, h8⟩ := checks
  obtain ⟨checks, h7⟩ := checks
  obtain ⟨checks, h6⟩ := checks
  obtain ⟨checks, h5⟩ := checks
  obtain ⟨checks, h4⟩ := checks
  obtain ⟨checks, h3⟩ := checks
  obtain ⟨checks, h2⟩ := checks
  obtain ⟨checks, h1⟩ := checks
  have h0 := checks
  apply lift_quarter law (ether_physical 50) front (initial2 tail) (54669702577232915766 : BitVec 66) (by decide) hwest
  · intro i hi
    rw [initialEq]
    exact window_bit _ _ _ _ hi
  · intro t i ht hi
    have __carrier_t_cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 25 := by omega
    rcases __carrier_t_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hbit : (evolve (initial2 tail) 0).getLsbD i = (1729145883642370074930711812968746612745 : BitVec 131).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 40) (row := evolve (initial2 tail) 0)
          (ref := (1729145883642370074930711812968746612745 : BitVec 131)) h0 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(0 : Nat) = ((-17 : Int)-50+0+i)+80*m := by omega
      have hE := window_bit 40 (ether80 50) ((-17 : Int)-50+0) i hpow
      rw [ether2_0] at hE
      have hw : (1729145883642370074930711812968746612745 : BitVec 131).getLsbD i = (950835116041 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 131 1729145883642370074930711812968746612745).getLsbD i = (BitVec.ofNat 40 1729145883642370074930711812968746612745).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 131 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial2 tail) 1).getLsbD i = (972509974432270754105832722692358030863 : BitVec 131).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 39) (row := evolve (initial2 tail) 1)
          (ref := (972509974432270754105832722692358030863 : BitVec 131)) h1 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(1 : Nat) = ((-17 : Int)-50+1+i)+80*m := by omega
      have hE := window_bit 40 (ether80 51) ((-17 : Int)-50+1) i hpow
      rw [ether2_1] at hE
      have hw : (972509974432270754105832722692358030863 : BitVec 131).getLsbD i = (698396460559 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 131 972509974432270754105832722692358030863).getLsbD i = (BitVec.ofNat 40 972509974432270754105832722692358030863).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 131 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial2 tail) 2).getLsbD i = (1069174166997025619018814115099524167048 : BitVec 131).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 38) (row := evolve (initial2 tail) 2)
          (ref := (1069174166997025619018814115099524167048 : BitVec 131)) h2 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(2 : Nat) = ((-17 : Int)-50+2+i)+80*m := by omega
      have hE := window_bit 40 (ether80 52) ((-17 : Int)-50+2) i hpow
      rw [ether2_2] at hE
      have hw : (1069174166997025619018814115099524167048 : BitVec 131).getLsbD i = (392793650568 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 131 1069174166997025619018814115099524167048).getLsbD i = (BitVec.ofNat 40 1069174166997025619018814115099524167048).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 131 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial2 tail) 3).getLsbD i = (1700604664307636417859505760428199152238 : BitVec 131).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 37) (row := evolve (initial2 tail) 3)
          (ref := (1700604664307636417859505760428199152238 : BitVec 131)) h3 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(3 : Nat) = ((-17 : Int)-50+3+i)+80*m := by omega
      have hE := window_bit 40 (ether80 53) ((-17 : Int)-50+3) i hpow
      rw [ether2_3] at hE
      have hw : (1700604664307636417859505760428199152238 : BitVec 131).getLsbD i = (431836007022 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 131 1700604664307636417859505760428199152238).getLsbD i = (BitVec.ofNat 40 1700604664307636417859505760428199152238).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 131 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial2 tail) 4).getLsbD i = (2552948125278282439069967517535345667537 : BitVec 131).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 36) (row := evolve (initial2 tail) 4)
          (ref := (2552948125278282439069967517535345667537 : BitVec 131)) h4 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(4 : Nat) = ((-17 : Int)-50+4+i)+80*m := by omega
      have hE := window_bit 40 (ether80 54) ((-17 : Int)-50+4) i hpow
      rw [ether2_4] at hE
      have hw : (2552948125278282439069967517535345667537 : BitVec 131).getLsbD i = (686868753873 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 131 2552948125278282439069967517535345667537).getLsbD i = (BitVec.ofNat 40 2552948125278282439069967517535345667537).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 131 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial2 tail) 5).getLsbD i = (1489981911980901813999466040090907480621 : BitVec 131).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 35) (row := evolve (initial2 tail) 5)
          (ref := (1489981911980901813999466040090907480621 : BitVec 131)) h5 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(5 : Nat) = ((-17 : Int)-50+5+i)+80*m := by omega
      have hE := window_bit 40 (ether80 55) ((-17 : Int)-50+5) i hpow
      rw [ether2_5] at hE
      have hw : (1489981911980901813999466040090907480621 : BitVec 131).getLsbD i = (1031127536173 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 131 1489981911980901813999466040090907480621).getLsbD i = (BitVec.ofNat 40 1489981911980901813999466040090907480621).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 131 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial2 tail) 6).getLsbD i = (2499676162306101265773024200104435941298 : BitVec 131).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 34) (row := evolve (initial2 tail) 6)
          (ref := (2499676162306101265773024200104435941298 : BitVec 131)) h6 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(6 : Nat) = ((-17 : Int)-50+6+i)+80*m := by omega
      have hE := window_bit 40 (ether80 56) ((-17 : Int)-50+6) i hpow
      rw [ether2_6] at hE
      have hw : (2499676162306101265773024200104435941298 : BitVec 131).getLsbD i = (601798901682 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 131 2499676162306101265773024200104435941298).getLsbD i = (BitVec.ofNat 40 2499676162306101265773024200104435941298).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 131 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial2 tail) 7).getLsbD i = (221872392301422060910710206479244443727 : BitVec 131).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 33) (row := evolve (initial2 tail) 7)
          (ref := (221872392301422060910710206479244443727 : BitVec 131)) h7 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(7 : Nat) = ((-17 : Int)-50+7+i)+80*m := by omega
      have hE := window_bit 40 (ether80 57) ((-17 : Int)-50+7) i hpow
      rw [ether2_7] at hE
      have hw : (221872392301422060910710206479244443727 : BitVec 131).getLsbD i = (1009611161679 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 131 221872392301422060910710206479244443727).getLsbD i = (BitVec.ofNat 40 221872392301422060910710206479244443727).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 131 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial2 tail) 8).getLsbD i = (2335561924723150617432668062630572863608 : BitVec 131).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 32) (row := evolve (initial2 tail) 8)
          (ref := (2335561924723150617432668062630572863608 : BitVec 131)) h8 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(8 : Nat) = ((-17 : Int)-50+8+i)+80*m := by omega
      have hE := window_bit 40 (ether80 58) ((-17 : Int)-50+8) i hpow
      rw [ether2_8] at hE
      have hw : (2335561924723150617432668062630572863608 : BitVec 131).getLsbD i = (89613545592 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 131 2335561924723150617432668062630572863608).getLsbD i = (BitVec.ofNat 40 2335561924723150617432668062630572863608).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 131 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial2 tail) 9).getLsbD i = (386616529873681829029522342433756261446 : BitVec 131).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 31) (row := evolve (initial2 tail) 9)
          (ref := (386616529873681829029522342433756261446 : BitVec 131)) h9 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(9 : Nat) = ((-17 : Int)-50+9+i)+80*m := by omega
      have hE := window_bit 40 (ether80 59) ((-17 : Int)-50+9) i hpow
      rw [ether2_9] at hE
      have hw : (386616529873681829029522342433756261446 : BitVec 131).getLsbD i = (943325948998 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 131 386616529873681829029522342433756261446).getLsbD i = (BitVec.ofNat 40 386616529873681829029522342433756261446).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 131 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial2 tail) 10).getLsbD i = (2715801572991060512048058645609010451317 : BitVec 131).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 30) (row := evolve (initial2 tail) 10)
          (ref := (2715801572991060512048058645609010451317 : BitVec 131)) h10 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(10 : Nat) = ((-17 : Int)-50+10+i)+80*m := by omega
      have hE := window_bit 40 (ether80 60) ((-17 : Int)-50+10) i hpow
      rw [ether2_10] at hE
      have hw : (2715801572991060512048058645609010451317 : BitVec 131).getLsbD i = (156153172853 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 131 2715801572991060512048058645609010451317).getLsbD i = (BitVec.ofNat 40 2715801572991060512048058645609010451317).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 131 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial2 tail) 11).getLsbD i = (1367772454653705558610762124103745498762 : BitVec 131).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 29) (row := evolve (initial2 tail) 11)
          (ref := (1367772454653705558610762124103745498762 : BitVec 131)) h11 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(11 : Nat) = ((-17 : Int)-50+11+i)+80*m := by omega
      have hE := window_bit 40 (ether80 61) ((-17 : Int)-50+11) i hpow
      rw [ether2_11] at hE
      have hw : (1367772454653705558610762124103745498762 : BitVec 131).getLsbD i = (1096903519882 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 131 1367772454653705558610762124103745498762).getLsbD i = (BitVec.ofNat 40 1367772454653705558610762124103745498762).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 131 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial2 tail) 12).getLsbD i = (1030819554377183681167740882910677078381 : BitVec 131).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 28) (row := evolve (initial2 tail) 12)
          (ref := (1030819554377183681167740882910677078381 : BitVec 131)) h12 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(12 : Nat) = ((-17 : Int)-50+12+i)+80*m := by omega
      have hE := window_bit 40 (ether80 62) ((-17 : Int)-50+12) i hpow
      rw [ether2_12] at hE
      have hw : (1030819554377183681167740882910677078381 : BitVec 131).getLsbD i = (552438894957 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 131 1030819554377183681167740882910677078381).getLsbD i = (BitVec.ofNat 40 1030819554377183681167740882910677078381).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 131 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial2 tail) 13).getLsbD i = (941596750876256172235215584656467688850 : BitVec 131).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 27) (row := evolve (initial2 tail) 13)
          (ref := (941596750876256172235215584656467688850 : BitVec 131)) h13 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(13 : Nat) = ((-17 : Int)-50+13+i)+80*m := by omega
      have hE := window_bit 40 (ether80 63) ((-17 : Int)-50+13) i hpow
      rw [ether2_13] at hE
      have hw : (941596750876256172235215584656467688850 : BitVec 131).getLsbD i = (416344702354 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 131 941596750876256172235215584656467688850).getLsbD i = (BitVec.ofNat 40 941596750876256172235215584656467688850).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 131 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial2 tail) 14).getLsbD i = (1774979138411376487285681651833955549823 : BitVec 131).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 26) (row := evolve (initial2 tail) 14)
          (ref := (1774979138411376487285681651833955549823 : BitVec 131)) h14 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(14 : Nat) = ((-17 : Int)-50+14+i)+80*m := by omega
      have hE := window_bit 40 (ether80 64) ((-17 : Int)-50+14) i hpow
      rw [ether2_14] at hE
      have hw : (1774979138411376487285681651833955549823 : BitVec 131).getLsbD i = (380307899007 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 131 1774979138411376487285681651833955549823).getLsbD i = (BitVec.ofNat 40 1774979138411376487285681651833955549823).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 131 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial2 tail) 15).getLsbD i = (2350941785580158693219363344319708758976 : BitVec 131).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 25) (row := evolve (initial2 tail) 15)
          (ref := (2350941785580158693219363344319708758976 : BitVec 131)) h15 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(15 : Nat) = ((-17 : Int)-50+15+i)+80*m := by omega
      have hE := window_bit 40 (ether80 65) ((-17 : Int)-50+15) i hpow
      rw [ether2_15] at hE
      have hw : (2350941785580158693219363344319708758976 : BitVec 131).getLsbD i = (716908364736 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 131 2350941785580158693219363344319708758976).getLsbD i = (BitVec.ofNat 40 2350941785580158693219363344319708758976).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 131 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial2 tail) 16).getLsbD i = (370673303621946924529181880015904399920 : BitVec 131).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 24) (row := evolve (initial2 tail) 16)
          (ref := (370673303621946924529181880015904399920 : BitVec 131)) h16 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(16 : Nat) = ((-17 : Int)-50+16+i)+80*m := by omega
      have hE := window_bit 40 (ether80 66) ((-17 : Int)-50+16) i hpow
      rw [ether2_16] at hE
      have hw : (370673303621946924529181880015904399920 : BitVec 131).getLsbD i = (949537825328 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 131 370673303621946924529181880015904399920).getLsbD i = (BitVec.ofNat 40 370673303621946924529181880015904399920).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 131 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial2 tail) 17).getLsbD i = (2670600036355930142435491148693063769004 : BitVec 131).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 23) (row := evolve (initial2 tail) 17)
          (ref := (2670600036355930142435491148693063769004 : BitVec 131)) h17 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(17 : Nat) = ((-17 : Int)-50+17+i)+80*m := by omega
      have hE := window_bit 40 (ether80 67) ((-17 : Int)-50+17) i hpow
      rw [ether2_17] at hE
      have hw : (2670600036355930142435491148693063769004 : BitVec 131).getLsbD i = (149713755052 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 131 2670600036355930142435491148693063769004).getLsbD i = (BitVec.ofNat 40 2670600036355930142435491148693063769004).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 131 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial2 tail) 18).getLsbD i = (53143895759613638058109555013381223507 : BitVec 131).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 22) (row := evolve (initial2 tail) 18)
          (ref := (53143895759613638058109555013381223507 : BitVec 131)) h18 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(18 : Nat) = ((-17 : Int)-50+18+i)+80*m := by omega
      have hE := window_bit 40 (ether80 68) ((-17 : Int)-50+18) i hpow
      rw [ether2_18] at hE
      have hw : (53143895759613638058109555013381223507 : BitVec 131).getLsbD i = (1078646764627 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 131 53143895759613638058109555013381223507).getLsbD i = (BitVec.ofNat 40 53143895759613638058109555013381223507).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 131 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial2 tail) 19).getLsbD i = (79779628914946326220936484922979552110 : BitVec 131).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 21) (row := evolve (initial2 tail) 19)
          (ref := (79779628914946326220936484922979552110 : BitVec 131)) h19 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(19 : Nat) = ((-17 : Int)-50+19+i)+80*m := by omega
      have hE := window_bit 40 (ether80 69) ((-17 : Int)-50+19) i hpow
      rw [ether2_19] at hE
      have hw : (79779628914946326220936484922979552110 : BitVec 131).getLsbD i = (21464648558 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 131 79779628914946326220936484922979552110).getLsbD i = (BitVec.ofNat 40 79779628914946326220936484922979552110).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 131 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial2 tail) 20).getLsbD i = (2088256136275033962467730958343450127505 : BitVec 131).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 20) (row := evolve (initial2 tail) 20)
          (ref := (2088256136275033962467730958343450127505 : BitVec 131)) h20 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(20 : Nat) = ((-17 : Int)-50+20+i)+80*m := by omega
      have hE := window_bit 40 (ether80 70) ((-17 : Int)-50+20) i hpow
      rw [ether2_20] at hE
      have hw : (2088256136275033962467730958343450127505 : BitVec 131).getLsbD i = (32222735505 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 131 2088256136275033962467730958343450127505).getLsbD i = (BitVec.ofNat 40 2088256136275033962467730958343450127505).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 131 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial2 tail) 21).getLsbD i = (588538430453473359750468917400915940349 : BitVec 131).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 19) (row := evolve (initial2 tail) 21)
          (ref := (588538430453473359750468917400915940349 : BitVec 131)) h21 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(21 : Nat) = ((-17 : Int)-50+21+i)+80*m := by omega
      have hE := window_bit 40 (ether80 71) ((-17 : Int)-50+21) i hpow
      rw [ether2_21] at hE
      have hw : (588538430453473359750468917400915940349 : BitVec 131).getLsbD i = (843439936509 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 131 588538430453473359750468917400915940349).getLsbD i = (BitVec.ofNat 40 588538430453473359750468917400915940349).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 131 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial2 tail) 22).getLsbD i = (2473980672436223299512925597832795921922 : BitVec 131).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 18) (row := evolve (initial2 tail) 22)
          (ref := (2473980672436223299512925597832795921922 : BitVec 131)) h22 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(22 : Nat) = ((-17 : Int)-50+22+i)+80*m := by omega
      have hE := window_bit 40 (ether80 72) ((-17 : Int)-50+22) i hpow
      rw [ether2_22] at hE
      have hw : (2473980672436223299512925597832795921922 : BitVec 131).getLsbD i = (237708779010 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 131 2473980672436223299512925597832795921922).getLsbD i = (BitVec.ofNat 40 2473980672436223299512925597832795921922).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 131 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial2 tail) 23).getLsbD i = (243127493608067688526458180673089507715 : BitVec 131).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 17) (row := evolve (initial2 tail) 23)
          (ref := (243127493608067688526458180673089507715 : BitVec 131)) h23 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(23 : Nat) = ((-17 : Int)-50+23+i)+80*m := by omega
      have hE := window_bit 40 (ether80 73) ((-17 : Int)-50+23) i hpow
      rw [ether2_23] at hE
      have hw : (243127493608067688526458180673089507715 : BitVec 131).getLsbD i = (999232835971 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 131 243127493608067688526458180673089507715).getLsbD i = (BitVec.ofNat 40 243127493608067688526458180673089507715).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 131 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial2 tail) 24).getLsbD i = (2308987743274887185534951173365490310498 : BitVec 131).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 16) (row := evolve (initial2 tail) 24)
          (ref := (2308987743274887185534951173365490310498 : BitVec 131)) h24 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(24 : Nat) = ((-17 : Int)-50+24+i)+80*m := by omega
      have hE := window_bit 40 (ether80 74) ((-17 : Int)-50+24) i hpow
      rw [ether2_24] at hE
      have hw : (2308987743274887185534951173365490310498 : BitVec 131).getLsbD i = (98198412642 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 131 2308987743274887185534951173365490310498).getLsbD i = (BitVec.ofNat 40 2308987743274887185534951173365490310498).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 131 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial2 tail) 25).getLsbD i = (425151166076909104464876440107049788059 : BitVec 131).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 15) (row := evolve (initial2 tail) 25)
          (ref := (425151166076909104464876440107049788059 : BitVec 131)) h25 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(25 : Nat) = ((-17 : Int)-50+25+i)+80*m := by omega
      have hE := window_bit 40 (ether80 75) ((-17 : Int)-50+25) i hpow
      rw [ether2_25] at hE
      have hw : (425151166076909104464876440107049788059 : BitVec 131).getLsbD i = (932592722587 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 131 425151166076909104464876440107049788059).getLsbD i = (BitVec.ofNat 40 425151166076909104464876440107049788059).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 131 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
  · exact hfinal

private theorem initialEther3 :
    (54669702577232915766 : BitVec 66) ++ window 50 (ether80 75) ((-27 : Int)-50) =
      (61552613038820501065788042454792201 : BitVec 116) := by rfl
private theorem ether3_0 :
    window 40 (ether80 75) ((-27 : Int)-50+0) =
      (950835116041 : BitVec 40) := by rfl
private theorem ether3_1 :
    window 40 (ether80 76) ((-27 : Int)-50+1) =
      (698396460559 : BitVec 40) := by rfl
private theorem ether3_2 :
    window 40 (ether80 77) ((-27 : Int)-50+2) =
      (392793650568 : BitVec 40) := by rfl
private theorem ether3_3 :
    window 40 (ether80 78) ((-27 : Int)-50+3) =
      (431836007022 : BitVec 40) := by rfl
private theorem ether3_4 :
    window 40 (ether80 79) ((-27 : Int)-50+4) =
      (686868753873 : BitVec 40) := by rfl
private theorem ether3_5 :
    window 40 (ether80 80) ((-27 : Int)-50+5) =
      (1031127536173 : BitVec 40) := by rfl
private theorem ether3_6 :
    window 40 (ether80 81) ((-27 : Int)-50+6) =
      (601798901682 : BitVec 40) := by rfl
private theorem ether3_7 :
    window 40 (ether80 82) ((-27 : Int)-50+7) =
      (1009611161679 : BitVec 40) := by rfl
private theorem ether3_8 :
    window 40 (ether80 83) ((-27 : Int)-50+8) =
      (89613545592 : BitVec 40) := by rfl
private theorem ether3_9 :
    window 40 (ether80 84) ((-27 : Int)-50+9) =
      (943325948998 : BitVec 40) := by rfl
private theorem ether3_10 :
    window 40 (ether80 85) ((-27 : Int)-50+10) =
      (156153172853 : BitVec 40) := by rfl
private theorem ether3_11 :
    window 40 (ether80 86) ((-27 : Int)-50+11) =
      (1096903519882 : BitVec 40) := by rfl
private theorem ether3_12 :
    window 40 (ether80 87) ((-27 : Int)-50+12) =
      (552438894957 : BitVec 40) := by rfl
private theorem ether3_13 :
    window 40 (ether80 88) ((-27 : Int)-50+13) =
      (416344702354 : BitVec 40) := by rfl
private theorem ether3_14 :
    window 40 (ether80 89) ((-27 : Int)-50+14) =
      (380307899007 : BitVec 40) := by rfl
private theorem ether3_15 :
    window 40 (ether80 90) ((-27 : Int)-50+15) =
      (716908364736 : BitVec 40) := by rfl
private theorem ether3_16 :
    window 40 (ether80 91) ((-27 : Int)-50+16) =
      (949537825328 : BitVec 40) := by rfl
private theorem ether3_17 :
    window 40 (ether80 92) ((-27 : Int)-50+17) =
      (149713755052 : BitVec 40) := by rfl
private theorem ether3_18 :
    window 40 (ether80 93) ((-27 : Int)-50+18) =
      (1078646764627 : BitVec 40) := by rfl
private theorem ether3_19 :
    window 40 (ether80 94) ((-27 : Int)-50+19) =
      (21464648558 : BitVec 40) := by rfl
private theorem ether3_20 :
    window 40 (ether80 95) ((-27 : Int)-50+20) =
      (32222735505 : BitVec 40) := by rfl
private theorem ether3_21 :
    window 40 (ether80 96) ((-27 : Int)-50+21) =
      (843439936509 : BitVec 40) := by rfl
private theorem ether3_22 :
    window 40 (ether80 97) ((-27 : Int)-50+22) =
      (237708779010 : BitVec 40) := by rfl
private theorem ether3_23 :
    window 40 (ether80 98) ((-27 : Int)-50+23) =
      (999232835971 : BitVec 40) := by rfl
private theorem ether3_24 :
    window 40 (ether80 99) ((-27 : Int)-50+24) =
      (98198412642 : BitVec 40) := by rfl
private theorem ether3_25 :
    window 40 (ether80 100) ((-27 : Int)-50+25) =
      (932592722587 : BitVec 40) := by rfl
/-- Physical quarter 3, with all initial cells east of the input carrier free. -/
theorem physicalQuarter3 {x : SpaceTime} (law : Physical x) (m front : Int)
    (hfront : front = (-27 : Int)+80*m)
    (hwest : ∀ p, p < front → x 0 p = ether80 75 p)
    (hhead : ∀ i : Nat, i < 66 → x 0 (front+i) = (54669702577232915766 : BitVec 66).getLsbD i) :
    (∀ (t : Nat) (p : Int), t ≤ 25 → p < front-10 → x t p = ether80 (75+t) p) ∧
    (∀ i : Nat, i < 64 → x 25 (front-10+i) = (5391659951529758302 : BitVec 64).getLsbD i) := by
  let tail : BitVec 13 := window 13 (x 0) (front+66)
  have prefixEq : window 116 (x 0) (front-50) = (61552613038820501065788042454792201 : BitVec 116) := by
    rw [known_prefix (54669702577232915766 : BitVec 66) hwest hhead]
    have hadd : front-50 = ((-27 : Int)-50)+80*m := by omega
    rw [hadd, known_prefix_translate, initialEther3]
  have initialEq : initial3 tail = window 129 (x 0) (front-50) := by
    calc
      _ = tail ++ (61552613038820501065788042454792201 : BitVec 116) := seed_append tail (61552613038820501065788042454792201 : BitVec 116)
      _ = tail ++ window 116 (x 0) (front-50) := by rw [prefixEq]
      _ = _ := by
        dsimp only [tail]
        have hshift : front+66 = (front-50)+(116 : Nat) := by omega
        rw [hshift, window_append]
  have check := quarter3 tail
  simp only [trace3, Bool.and_eq_true, beq_iff_eq] at check
  obtain ⟨checks, hfinal⟩ := check
  obtain ⟨checks, h25⟩ := checks
  obtain ⟨checks, h24⟩ := checks
  obtain ⟨checks, h23⟩ := checks
  obtain ⟨checks, h22⟩ := checks
  obtain ⟨checks, h21⟩ := checks
  obtain ⟨checks, h20⟩ := checks
  obtain ⟨checks, h19⟩ := checks
  obtain ⟨checks, h18⟩ := checks
  obtain ⟨checks, h17⟩ := checks
  obtain ⟨checks, h16⟩ := checks
  obtain ⟨checks, h15⟩ := checks
  obtain ⟨checks, h14⟩ := checks
  obtain ⟨checks, h13⟩ := checks
  obtain ⟨checks, h12⟩ := checks
  obtain ⟨checks, h11⟩ := checks
  obtain ⟨checks, h10⟩ := checks
  obtain ⟨checks, h9⟩ := checks
  obtain ⟨checks, h8⟩ := checks
  obtain ⟨checks, h7⟩ := checks
  obtain ⟨checks, h6⟩ := checks
  obtain ⟨checks, h5⟩ := checks
  obtain ⟨checks, h4⟩ := checks
  obtain ⟨checks, h3⟩ := checks
  obtain ⟨checks, h2⟩ := checks
  obtain ⟨checks, h1⟩ := checks
  have h0 := checks
  apply lift_quarter law (ether_physical 75) front (initial3 tail) (5391659951529758302 : BitVec 64) (by decide) hwest
  · intro i hi
    rw [initialEq]
    exact window_bit _ _ _ _ hi
  · intro t i ht hi
    have __carrier_t_cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 25 := by omega
    rcases __carrier_t_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hbit : (evolve (initial3 tail) 0).getLsbD i = (368016415958616221077213383241673766921 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 40) (row := evolve (initial3 tail) 0)
          (ref := (368016415958616221077213383241673766921 : BitVec 129)) h0 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(0 : Nat) = ((-27 : Int)-50+0+i)+80*m := by omega
      have hE := window_bit 40 (ether80 75) ((-27 : Int)-50+0) i hpow
      rw [ether3_0] at hE
      have hw : (368016415958616221077213383241673766921 : BitVec 129).getLsbD i = (950835116041 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 368016415958616221077213383241673766921).getLsbD i = (BitVec.ofNat 40 368016415958616221077213383241673766921).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial3 tail) 1).getLsbD i = (291945240590393827179083507828821607951 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 39) (row := evolve (initial3 tail) 1)
          (ref := (291945240590393827179083507828821607951 : BitVec 129)) h1 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(1 : Nat) = ((-27 : Int)-50+1+i)+80*m := by omega
      have hE := window_bit 40 (ether80 76) ((-27 : Int)-50+1) i hpow
      rw [ether3_1] at hE
      have hw : (291945240590393827179083507828821607951 : BitVec 129).getLsbD i = (698396460559 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 291945240590393827179083507828821607951).getLsbD i = (BitVec.ofNat 40 291945240590393827179083507828821607951).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial3 tail) 2).getLsbD i = (388609433155148692092064900235987744136 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 38) (row := evolve (initial3 tail) 2)
          (ref := (388609433155148692092064900235987744136 : BitVec 129)) h2 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(2 : Nat) = ((-27 : Int)-50+2+i)+80*m := by omega
      have hE := window_bit 40 (ether80 77) ((-27 : Int)-50+2) i hpow
      rw [ether3_2] at hE
      have hw : (388609433155148692092064900235987744136 : BitVec 129).getLsbD i = (392793650568 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 388609433155148692092064900235987744136).getLsbD i = (BitVec.ofNat 40 388609433155148692092064900235987744136).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial3 tail) 3).getLsbD i = (339475196623882564006007330701126306414 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 37) (row := evolve (initial3 tail) 3)
          (ref := (339475196623882564006007330701126306414 : BitVec 129)) h3 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(3 : Nat) = ((-27 : Int)-50+3+i)+80*m := by omega
      have hE := window_bit 40 (ether80 78) ((-27 : Int)-50+3) i hpow
      rw [ether3_3] at hE
      have hw : (339475196623882564006007330701126306414 : BitVec 129).getLsbD i = (431836007022 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 339475196623882564006007330701126306414).getLsbD i = (BitVec.ofNat 40 339475196623882564006007330701126306414).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial3 tail) 4).getLsbD i = (511253923752651658289719872944736398801 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 36) (row := evolve (initial3 tail) 4)
          (ref := (511253923752651658289719872944736398801 : BitVec 129)) h4 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(4 : Nat) = ((-27 : Int)-50+4+i)+80*m := by omega
      have hE := window_bit 40 (ether80 79) ((-27 : Int)-50+4) i hpow
      rw [ether3_4] at hE
      have hw : (511253923752651658289719872944736398801 : BitVec 129).getLsbD i = (686868753873 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 511253923752651658289719872944736398801).getLsbD i = (BitVec.ofNat 40 511253923752651658289719872944736398801).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial3 tail) 5).getLsbD i = (128852444297147960145967610363834634797 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 35) (row := evolve (initial3 tail) 5)
          (ref := (128852444297147960145967610363834634797 : BitVec 129)) h5 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(5 : Nat) = ((-27 : Int)-50+5+i)+80*m := by omega
      have hE := window_bit 40 (ether80 80) ((-27 : Int)-50+5) i hpow
      rw [ether3_5] at hE
      have hw : (128852444297147960145967610363834634797 : BitVec 129).getLsbD i = (1031127536173 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 128852444297147960145967610363834634797).getLsbD i = (BitVec.ofNat 40 128852444297147960145967610363834634797).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial3 tail) 6).getLsbD i = (457981960780470484992776555513826672562 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 34) (row := evolve (initial3 tail) 6)
          (ref := (457981960780470484992776555513826672562 : BitVec 129)) h6 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(6 : Nat) = ((-27 : Int)-50+6+i)+80*m := by omega
      have hE := window_bit 40 (ether80 81) ((-27 : Int)-50+6) i hpow
      rw [ether3_6] at hE
      have hw : (457981960780470484992776555513826672562 : BitVec 129).getLsbD i = (601798901682 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 457981960780470484992776555513826672562).getLsbD i = (BitVec.ofNat 40 457981960780470484992776555513826672562).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial3 tail) 7).getLsbD i = (221872392301422060910710206479244443727 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 33) (row := evolve (initial3 tail) 7)
          (ref := (221872392301422060910710206479244443727 : BitVec 129)) h7 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(7 : Nat) = ((-27 : Int)-50+7+i)+80*m := by omega
      have hE := window_bit 40 (ether80 82) ((-27 : Int)-50+7) i hpow
      rw [ether3_7] at hE
      have hw : (221872392301422060910710206479244443727 : BitVec 129).getLsbD i = (1009611161679 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 221872392301422060910710206479244443727).getLsbD i = (BitVec.ofNat 40 221872392301422060910710206479244443727).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial3 tail) 8).getLsbD i = (293867723197519836652420418039963594872 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 32) (row := evolve (initial3 tail) 8)
          (ref := (293867723197519836652420418039963594872 : BitVec 129)) h8 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(8 : Nat) = ((-27 : Int)-50+8+i)+80*m := by omega
      have hE := window_bit 40 (ether80 83) ((-27 : Int)-50+8) i hpow
      rw [ether3_8] at hE
      have hw : (293867723197519836652420418039963594872 : BitVec 129).getLsbD i = (89613545592 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 293867723197519836652420418039963594872).getLsbD i = (BitVec.ofNat 40 293867723197519836652420418039963594872).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial3 tail) 9).getLsbD i = (386616529873681829029522342433756261446 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 31) (row := evolve (initial3 tail) 9)
          (ref := (386616529873681829029522342433756261446 : BitVec 129)) h9 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(9 : Nat) = ((-27 : Int)-50+9+i)+80*m := by omega
      have hE := window_bit 40 (ether80 84) ((-27 : Int)-50+9) i hpow
      rw [ether3_9] at hE
      have hw : (386616529873681829029522342433756261446 : BitVec 129).getLsbD i = (943325948998 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 386616529873681829029522342433756261446).getLsbD i = (BitVec.ofNat 40 386616529873681829029522342433756261446).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial3 tail) 10).getLsbD i = (674107371465429731267811001018401182581 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 30) (row := evolve (initial3 tail) 10)
          (ref := (674107371465429731267811001018401182581 : BitVec 129)) h10 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(10 : Nat) = ((-27 : Int)-50+10+i)+80*m := by omega
      have hE := window_bit 40 (ether80 85) ((-27 : Int)-50+10) i hpow
      rw [ether3_10] at hE
      have hw : (674107371465429731267811001018401182581 : BitVec 129).getLsbD i = (156153172853 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 674107371465429731267811001018401182581).getLsbD i = (BitVec.ofNat 40 674107371465429731267811001018401182581).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial3 tail) 11).getLsbD i = (6642986969951704757263694376672652938 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 29) (row := evolve (initial3 tail) 11)
          (ref := (6642986969951704757263694376672652938 : BitVec 129)) h11 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(11 : Nat) = ((-27 : Int)-50+11+i)+80*m := by omega
      have hE := window_bit 40 (ether80 86) ((-27 : Int)-50+11) i hpow
      rw [ether3_11] at hE
      have hw : (6642986969951704757263694376672652938 : BitVec 129).getLsbD i = (1096903519882 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 6642986969951704757263694376672652938).getLsbD i = (BitVec.ofNat 40 6642986969951704757263694376672652938).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial3 tail) 12).getLsbD i = (350254820535306754240991668047140655469 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 28) (row := evolve (initial3 tail) 12)
          (ref := (350254820535306754240991668047140655469 : BitVec 129)) h12 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(12 : Nat) = ((-27 : Int)-50+12+i)+80*m := by omega
      have hE := window_bit 40 (ether80 87) ((-27 : Int)-50+12) i hpow
      rw [ether3_12] at hE
      have hw : (350254820535306754240991668047140655469 : BitVec 129).getLsbD i = (552438894957 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 350254820535306754240991668047140655469).getLsbD i = (BitVec.ofNat 40 350254820535306754240991668047140655469).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial3 tail) 13).getLsbD i = (261032017034379245308466369792931265938 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 27) (row := evolve (initial3 tail) 13)
          (ref := (261032017034379245308466369792931265938 : BitVec 129)) h13 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(13 : Nat) = ((-27 : Int)-50+13+i)+80*m := by omega
      have hE := window_bit 40 (ether80 88) ((-27 : Int)-50+13) i hpow
      rw [ether3_13] at hE
      have hw : (261032017034379245308466369792931265938 : BitVec 129).getLsbD i = (416344702354 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 261032017034379245308466369792931265938).getLsbD i = (BitVec.ofNat 40 261032017034379245308466369792931265938).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial3 tail) 14).getLsbD i = (413849670727622633432183222106882703999 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 26) (row := evolve (initial3 tail) 14)
          (ref := (413849670727622633432183222106882703999 : BitVec 129)) h14 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(14 : Nat) = ((-27 : Int)-50+14+i)+80*m := by omega
      have hE := window_bit 40 (ether80 89) ((-27 : Int)-50+14) i hpow
      rw [ether3_14] at hE
      have hw : (413849670727622633432183222106882703999 : BitVec 129).getLsbD i = (380307899007 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 413849670727622633432183222106882703999).getLsbD i = (BitVec.ofNat 40 413849670727622633432183222106882703999).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial3 tail) 15).getLsbD i = (309247584054527912439115699729099490240 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 25) (row := evolve (initial3 tail) 15)
          (ref := (309247584054527912439115699729099490240 : BitVec 129)) h15 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(15 : Nat) = ((-27 : Int)-50+15+i)+80*m := by omega
      have hE := window_bit 40 (ether80 90) ((-27 : Int)-50+15) i hpow
      rw [ether3_15] at hE
      have hw : (309247584054527912439115699729099490240 : BitVec 129).getLsbD i = (716908364736 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 309247584054527912439115699729099490240).getLsbD i = (BitVec.ofNat 40 309247584054527912439115699729099490240).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial3 tail) 16).getLsbD i = (370673303621946924529181880015904399920 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 24) (row := evolve (initial3 tail) 16)
          (ref := (370673303621946924529181880015904399920 : BitVec 129)) h16 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(16 : Nat) = ((-27 : Int)-50+16+i)+80*m := by omega
      have hE := window_bit 40 (ether80 91) ((-27 : Int)-50+16) i hpow
      rw [ether3_16] at hE
      have hw : (370673303621946924529181880015904399920 : BitVec 129).getLsbD i = (949537825328 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 370673303621946924529181880015904399920).getLsbD i = (BitVec.ofNat 40 370673303621946924529181880015904399920).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial3 tail) 17).getLsbD i = (628905834830299361655243504102454500268 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 23) (row := evolve (initial3 tail) 17)
          (ref := (628905834830299361655243504102454500268 : BitVec 129)) h17 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(17 : Nat) = ((-27 : Int)-50+17+i)+80*m := by omega
      have hE := window_bit 40 (ether80 92) ((-27 : Int)-50+17) i hpow
      rw [ether3_17] at hE
      have hw : (628905834830299361655243504102454500268 : BitVec 129).getLsbD i = (149713755052 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 628905834830299361655243504102454500268).getLsbD i = (BitVec.ofNat 40 628905834830299361655243504102454500268).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial3 tail) 18).getLsbD i = (53143895759613638058109555013381223507 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 22) (row := evolve (initial3 tail) 18)
          (ref := (53143895759613638058109555013381223507 : BitVec 129)) h18 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(18 : Nat) = ((-27 : Int)-50+18+i)+80*m := by omega
      have hE := window_bit 40 (ether80 93) ((-27 : Int)-50+18) i hpow
      rw [ether3_18] at hE
      have hw : (53143895759613638058109555013381223507 : BitVec 129).getLsbD i = (1078646764627 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 53143895759613638058109555013381223507).getLsbD i = (BitVec.ofNat 40 53143895759613638058109555013381223507).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial3 tail) 19).getLsbD i = (79779628914946326220936484922979552110 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 21) (row := evolve (initial3 tail) 19)
          (ref := (79779628914946326220936484922979552110 : BitVec 129)) h19 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(19 : Nat) = ((-27 : Int)-50+19+i)+80*m := by omega
      have hE := window_bit 40 (ether80 94) ((-27 : Int)-50+19) i hpow
      rw [ether3_19] at hE
      have hw : (79779628914946326220936484922979552110 : BitVec 129).getLsbD i = (21464648558 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 79779628914946326220936484922979552110).getLsbD i = (BitVec.ofNat 40 79779628914946326220936484922979552110).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial3 tail) 20).getLsbD i = (46561934749403181687483313752840858769 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 20) (row := evolve (initial3 tail) 20)
          (ref := (46561934749403181687483313752840858769 : BitVec 129)) h20 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(20 : Nat) = ((-27 : Int)-50+20+i)+80*m := by omega
      have hE := window_bit 40 (ether80 95) ((-27 : Int)-50+20) i hpow
      rw [ether3_20] at hE
      have hw : (46561934749403181687483313752840858769 : BitVec 129).getLsbD i = (32222735505 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 46561934749403181687483313752840858769).getLsbD i = (BitVec.ofNat 40 46561934749403181687483313752840858769).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial3 tail) 21).getLsbD i = (588538430453473359750468917400915940349 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 19) (row := evolve (initial3 tail) 21)
          (ref := (588538430453473359750468917400915940349 : BitVec 129)) h21 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(21 : Nat) = ((-27 : Int)-50+21+i)+80*m := by omega
      have hE := window_bit 40 (ether80 96) ((-27 : Int)-50+21) i hpow
      rw [ether3_21] at hE
      have hw : (588538430453473359750468917400915940349 : BitVec 129).getLsbD i = (843439936509 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 588538430453473359750468917400915940349).getLsbD i = (BitVec.ofNat 40 588538430453473359750468917400915940349).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial3 tail) 22).getLsbD i = (432286470910592518732677953242186653186 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 18) (row := evolve (initial3 tail) 22)
          (ref := (432286470910592518732677953242186653186 : BitVec 129)) h22 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(22 : Nat) = ((-27 : Int)-50+22+i)+80*m := by omega
      have hE := window_bit 40 (ether80 97) ((-27 : Int)-50+22) i hpow
      rw [ether3_22] at hE
      have hw : (432286470910592518732677953242186653186 : BitVec 129).getLsbD i = (237708779010 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 432286470910592518732677953242186653186).getLsbD i = (BitVec.ofNat 40 432286470910592518732677953242186653186).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial3 tail) 23).getLsbD i = (243127493608067688526458180673089507715 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 17) (row := evolve (initial3 tail) 23)
          (ref := (243127493608067688526458180673089507715 : BitVec 129)) h23 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(23 : Nat) = ((-27 : Int)-50+23+i)+80*m := by omega
      have hE := window_bit 40 (ether80 98) ((-27 : Int)-50+23) i hpow
      rw [ether3_23] at hE
      have hw : (243127493608067688526458180673089507715 : BitVec 129).getLsbD i = (999232835971 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 243127493608067688526458180673089507715).getLsbD i = (BitVec.ofNat 40 243127493608067688526458180673089507715).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial3 tail) 24).getLsbD i = (267293541749256404754703528774881041762 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 16) (row := evolve (initial3 tail) 24)
          (ref := (267293541749256404754703528774881041762 : BitVec 129)) h24 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(24 : Nat) = ((-27 : Int)-50+24+i)+80*m := by omega
      have hE := window_bit 40 (ether80 99) ((-27 : Int)-50+24) i hpow
      rw [ether3_24] at hE
      have hw : (267293541749256404754703528774881041762 : BitVec 129).getLsbD i = (98198412642 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 267293541749256404754703528774881041762).getLsbD i = (BitVec.ofNat 40 267293541749256404754703528774881041762).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
    · have hbit : (evolve (initial3 tail) 25).getLsbD i = (425151166076909104464876440107049788059 : BitVec 129).getLsbD i :=
        get_bit_of_xor_mask_zero (k := 15) (row := evolve (initial3 tail) 25)
          (ref := (425151166076909104464876440107049788059 : BitVec 129)) h25 (by omega) (by omega)
      have hpow : i < 40 := by omega
      have hf : front-50+(i : Int)+(25 : Nat) = ((-27 : Int)-50+25+i)+80*m := by omega
      have hE := window_bit 40 (ether80 100) ((-27 : Int)-50+25) i hpow
      rw [ether3_25] at hE
      have hw : (425151166076909104464876440107049788059 : BitVec 129).getLsbD i = (932592722587 : BitVec 40).getLsbD i := by
        change (BitVec.ofNat 129 425151166076909104464876440107049788059).getLsbD i = (BitVec.ofNat 40 425151166076909104464876440107049788059).getLsbD i
        simp only [BitVec.getLsbD_ofNat, show i < 129 by omega, hpow, decide_true, Bool.true_and]
      rw [hf, ether_translate]
      exact hbit.trans (hw.trans hE)
  · exact hfinal

end Ruliology.CellularAutomata.Rule30CarrierAbsorption.QuarterVerification
end

/- Dependency slice of CampaignQuarterMacro.lean -/
section
namespace Ruliology.CellularAutomata.Rule30CarrierAbsorption.QuarterVerification

def shifted (x : SpaceTime) (delay : Nat) (delta : Int) : SpaceTime :=
  fun t p => x (delay+t) (p+delta)

theorem physical_shift {x : SpaceTime} (law : Physical x) (delay : Nat) (delta : Int) :
    Physical (shifted x delay delta) := by
  intro t p
  unfold shifted
  rw [show delay+(t+1) = delay+t+1 by omega, law,
    show p-1+delta = p+delta-1 by omega, show p+1+delta = p+delta+1 by omega]

def carrier0 : BitVec 64 := 5391659951529758302

/-- Four consecutive physical quarters consume 40 cells of the spatial
ether and restore the initial carrier. The exterior is arbitrary. -/
theorem physical_cycle100 {x : SpaceTime} (law : Physical x) (m front : Int)
    (hfront : front = 3+80*m)
    (hwest : ∀ p, p < front → x 0 p = ether80 0 p)
    (hcarrier : ∀ i : Nat, i < 64 → x 0 (front+i) = carrier0.getLsbD i) :
    (∀ (t : Nat) (p : Int), t ≤ 100 → p < front-40 → x t p = ether80 t p) ∧
    (∀ i : Nat, i < 64 → x 100 (front-40+i) = carrier0.getLsbD i) := by
  have a := physicalQuarter0 law m front hfront hwest hcarrier
  have b := physicalQuarter1 (physical_shift law 25 0) m (front-10) (by omega)
    (by intro p h; simpa [shifted] using a.1 25 p (by omega) h)
    (by intro i h; simpa [shifted] using a.2 i h)
  have c := physicalQuarter2 (physical_shift law 50 0) m (front-20) (by omega)
    (by intro p h; simpa [shifted] using b.1 25 p (by omega) (by omega))
    (by
      intro i h
      have hloc : front-10-10+(i : Int) = front-20+i := by omega
      simpa [shifted, hloc] using b.2 i h)
  have d := physicalQuarter3 (physical_shift law 75 0) m (front-30) (by omega)
    (by intro p h; simpa [shifted] using c.1 25 p (by omega) (by omega))
    (by
      intro i h
      have hloc : front-20-10+(i : Int) = front-30+i := by omega
      simpa [shifted, hloc] using c.2 i h)
  constructor
  · intro t p ht hp
    by_cases h25 : t ≤ 25
    · simpa using a.1 t p h25 (by omega)
    by_cases h50 : t ≤ 50
    · have he := b.1 (t-25) p (by omega) (by omega)
      simpa [shifted, show 25+(t-25) = t by omega] using he
    by_cases h75 : t ≤ 75
    · have he := c.1 (t-50) p (by omega) (by omega)
      simpa [shifted, show 50+(t-50) = t by omega] using he
    · have he := d.1 (t-75) p (by omega) (by omega)
      simpa [shifted, show 75+(t-75) = t by omega] using he
  · intro i h
    have hloc : front-30-10+(i : Int) = front-40+i := by omega
    simpa [shifted, hloc, carrier0] using d.2 i h

open OrdinaryEther80 (ether)

private theorem screw_table :
    ∀ (t : Fin 8) (j : Fin 80), ether (100+t.val) (j.val+40) = ether t.val j.val := by
  decide +kernel

theorem screw100 (t : Nat) (p : Int) :
    ether80 (100+t) (p-40) = ether80 t p := by
  let j : Nat := ((p+1)%80).toNat
  have h : j < 80 := by dsimp [j]; omega
  have hj : ((p-40+1)%80).toNat = (j+40)%80 := by dsimp [j]; omega
  have htab := screw_table ⟨t%8, by omega⟩ ⟨j, h⟩
  simpa only [ether80, ether, hj, Nat.add_mod, Nat.mod_mod] using htab

/-- The returning carrier has an arbitrary fixed initial exterior. After
200 physical steps its front is 80 sites west. At all intervening times
the physical ether survives everywhere west of the returning front. -/
theorem physical_macro200 {x : SpaceTime} (law : Physical x) (m front : Int)
    (hfront : front = 3+80*m)
    (hwest : ∀ p, p < front → x 0 p = ether80 0 p)
    (hcarrier : ∀ i : Nat, i < 64 → x 0 (front+i) = carrier0.getLsbD i) :
    (∀ (t : Nat) (p : Int), t ≤ 200 → p < front-80 → x t p = ether80 t p) ∧
    (∀ i : Nat, i < 64 → x 200 (front-80+i) = carrier0.getLsbD i) := by
  have a := physical_cycle100 law m front hfront hwest hcarrier
  have b := physical_cycle100 (physical_shift law 100 (-40)) m front hfront
    (by
      intro p hp
      have he := a.1 100 (p-40) (by omega) (by omega)
      exact he.trans (screw100 0 p))
    (by
      intro i h
      have hloc : front+(i : Int)+(-40) = front-40+i := by omega
      simpa [shifted, hloc] using a.2 i h)
  constructor
  · intro t p ht hp
    by_cases h100 : t ≤ 100
    · exact a.1 t p h100 (by omega)
    · have he := b.1 (t-100) (p+40) (by omega) (by omega)
      have hs := screw100 (t-100) (p+40)
      have ht' : 100+(t-100) = t := by omega
      have hp' : p+40+(-40) = p := by omega
      have hpp : p+40-40 = p := by omega
      simp only [shifted, ht', hp'] at he
      rw [ht', hpp] at hs
      exact he.trans hs.symm
  · intro i h
    have hloc : front-40+(i : Int)+(-40) = front-80+i := by omega
    simpa [shifted, hloc] using b.2 i h

end Ruliology.CellularAutomata.Rule30CarrierAbsorption.QuarterVerification
end

/- Dependency slice of CampaignQuarterRank.lean -/
section
namespace Ruliology.CellularAutomata.Rule30CarrierAbsorption.QuarterVerification

open OrdinaryEther80 (Row clock clock_0001 evol step ether)

def etherTile : BitVec 80 := 0x29bac460f013fd922dba

def terminalTile : BitVec 67 := 0x256983147050c72f2

/-- A fixed width word (B^mD) followed by an arbitrary right tail.
The least significant bit of each word is nearest the center. -/
def BasinLayer (m : Nat) (r : Row) : Prop :=
  (∀ i, i < 80*m → r i = etherTile.getLsbD (i%80)) ∧
  (∀ i, i < 67 → r (80*m+i) = terminalTile.getLsbD i)

private def CarrierLayer (m : Nat) (r : Row) : Prop :=
  (∀ i : Nat, i < 80*m+3 → r i = ether80 0 (i : Int)) ∧
  (∀ i, i < 64 → r (80*m+3+i) = carrier0.getLsbD i)

private theorem ether_table : ∀ i : Fin 80,
    ether80 0 (i.val : Int) = etherTile.getLsbD i.val := by decide +kernel

private theorem ether_bit (i : Nat) :
    ether80 0 (i : Int) = etherTile.getLsbD (i%80) := by
  have h : (i : Int) = ((i%80 : Nat) : Int)+80*((i/80 : Nat) : Int) := by omega
  calc
    _ = ether80 0 ((i%80 : Nat) : Int) := by rw [h, ether_translate]
    _ = _ := ether_table ⟨i%80, by omega⟩

private theorem first_three : ∀ i : Fin 3,
    terminalTile.getLsbD i.val = etherTile.getLsbD i.val := by decide

private theorem final_carrier_bit (i : Nat) :
    terminalTile.getLsbD (3+i) = carrier0.getLsbD i := by
  have eq : terminalTile = carrier0 ++ (2 : BitVec 3) := rfl
  rw [eq, BitVec.getLsbD_append, ite_eq_right (show ¬3+i < 3 by omega)]
  rw [show 3+i-3 = i by omega]

private theorem basin_layer_iff (m : Nat) (r : Row) : BasinLayer m r ↔ CarrierLayer m r := by
  constructor
  · rintro ⟨tiles, finalWord⟩
    constructor
    · intro i hi
      rw [ether_bit]
      by_cases h : i < 80*m
      · exact tiles i h
      · let j := i-80*m
        have hj : j < 3 := by dsimp [j]; omega
        have hij : 80*m+j = i := by dsimp [j]; omega
        have hmod : i%80 = j := by omega
        rw [hmod, ← hij]
        exact (finalWord j (by omega)).trans (first_three ⟨j, hj⟩)
    · intro i hi
      rw [show 80*m+3+i = 80*m+(3+i) by omega, finalWord _ (by omega), final_carrier_bit]
  · rintro ⟨left, head⟩
    constructor
    · intro i hi
      rw [left _ (by omega), ether_bit]
    · intro i hi
      by_cases h : i < 3
      · rw [left _ (by omega), ether_bit, show (80*m+i)%80=i by omega]
        exact (first_three ⟨i, h⟩).symm
      · have hshift : 80*m+i = 80*m+3+(i-3) := by omega
        rw [hshift, head _ (by omega), ← final_carrier_bit, show 3+(i-3) = i by omega]

private def fullOrbit (initial : Int → Bool) : SpaceTime
  | 0 => initial
  | t+1 => fun p => fullOrbit initial t (p-1) ^^
    (fullOrbit initial t p || fullOrbit initial t (p+1))

private theorem full_law (initial : Int → Bool) : Physical (fullOrbit initial) :=
  fun _ _ => rfl

private def extend (r : Row) (p : Int) : Bool :=
  if p < 0 then ether80 0 p else r p.toNat

private theorem extend_nat (r : Row) (n : Nat) : extend r (n : Int) = r n := by
  simp [extend, show ¬((n : Int) < 0) by omega]

private theorem clamped_matches {x : SpaceTime} (law : Physical x) (T : Nat)
    (hc : ∀ t, t < T → x t (-1) = clock t) :
    ∀ t, t ≤ T → ∀ i : Nat, evol clock t (fun j => x 0 (j : Int)) i = x t (i : Int) := by
  intro t
  induction t with
  | zero => intro _ i; rfl
  | succ t ih =>
    intro ht i
    have hT : t ≤ T := by omega
    cases i with
    | zero =>
      simp only [evol, step, ih hT, Int.natCast_zero]
      rw [law]
      change (clock t ^^ (x t 0 || x t 1)) = (x t (-1) ^^ (x t 0 || x t 1))
      rw [hc t (by omega)]
    | succ i =>
      simp only [evol, step, ih hT]
      rw [law, show ((i+1 : Nat) : Int)-1 = i by omega, show ((i+1 : Nat) : Int)+1 = ((i+2 : Nat) : Int) by omega]

private theorem ether_macro_phase (p : Int) : ether80 200 p = ether80 0 p := by
  simp [ether80, ether]

/-- Every positive-rank layer of the 0001-clamped right half moves to
the preceding layer after 200 ticks, for all finite or infinite wakes. -/
theorem basin_rank_step (m : Nat) (r : Row) (hr : BasinLayer (m+1) r) :
    BasinLayer m (evol clock 200 r) := by
  have hr' := (basin_layer_iff (m+1) r).1 hr
  let f : Int := 80*(m+1 : Nat)+3
  let x := fullOrbit (extend r)
  have law : Physical x := full_law _
  have fmod : f = 3+80*(m+1 : Nat) := by omega
  have fcut : f-80 = ((80*m+3 : Nat) : Int) := by omega
  have xinitial (i : Nat) : x 0 (i : Int) = r i := extend_nat _ _
  have capsule := physical_macro200 law (m+1 : Nat) f fmod
    (by
      intro p hp
      by_cases hl : p < 0
      · show extend r p = _
        simp [extend, hl]
      · have hpos : (p.toNat : Int) = p := by omega
        rw [← hpos, xinitial]
        exact hr'.1 _ (by omega))
    (by
      intro i hi
      have hloc : f+(i : Int) = ((80*(m+1)+3+i : Nat) : Int) := by omega
      rw [hloc, xinitial]
      exact hr'.2 _ hi)
  have hc (t : Nat) (ht : t < 200) : x t (-1) = clock t := by
    have he := capsule.1 t (-1) (by omega) (by omega)
    exact he.trans (show ether80 t (-1) = clock t from rfl)
  have hv := clamped_matches law 200 hc 200 (by omega)
  have hv' (i : Nat) : evol clock 200 r i = x 200 (i : Int) := by
    simpa only [xinitial] using hv i
  apply (basin_layer_iff m _).2
  constructor
  · intro i hi
    rw [hv', capsule.1 200 (i : Int) (by omega) (by omega), ether_macro_phase]
  · intro i hi
    rw [hv']
    have hloc : ((80*m+3+i : Nat) : Int) = f-80+i := by omega
    rw [hloc]
    exact capsule.2 i hi

private theorem clamped_restart (c : Nat → Bool) (t n : Nat) (r : Row) :
    evol c (t+n) r = evol (fun u => c (t+u)) n (evol c t r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show t+(n+1) = (t+n)+1 by omega]
    simp only [evol, ih]

private theorem clamped_clock_shift : (fun u => clock (200+u)) = clock := by
  funext u
  have hm : (200+u)%4 = u%4 := by omega
  simp only [clock_0001, hm]

/-- The rank-(m) regular language reaches the terminal (D)-prefix in
exactly (m) applications of the certified macrostep. -/
theorem basin_reaches_terminal (m : Nat) (r : Row) (hr : BasinLayer m r) :
    BasinLayer 0 (evol clock (200*m) r) := by
  induction m generalizing r with
  | zero => simpa [evol] using hr
  | succ m ih =>
    rw [show 200*(m+1) = 200+200*m by omega, clamped_restart, clamped_clock_shift]
    exact ih _ (basin_rank_step m r hr)

end Ruliology.CellularAutomata.Rule30CarrierAbsorption.QuarterVerification
end

/- Dependency slice of CarrierOnset.lean -/
section
namespace Ruliology.CellularAutomata.Rule30CarrierAbsorption
open OrdinaryEther80 (Row clock clock_0001 evol)

def PeriodFrom {α : Type} (x : Nat → α) (T P : Nat) : Prop :=
  ∀ t, T ≤ t → x (t+P) = x t

def ExactOnset {α : Type} (x : Nat → α) (T : Nat) : Prop :=
  PeriodFrom x T 4 ∧ ∀ S P, 0 < P → PeriodFrom x S P → T ≤ S

theorem period_pump {α : Type} {x : Nat → α} {S P : Nat}
    (h : PeriodFrom x S P) (t : Nat) (ht : S ≤ t) (k : Nat) :
    x (t+k*P) = x t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih]

/-- Any positive period from S transports a later period Q back to S. -/
theorem period_onset_rigidity {α : Type} {x : Nat → α} {S P T Q : Nat}
    (hp : 0 < P) (h : PeriodFrom x S P) (later : PeriodFrom x T Q) :
    PeriodFrom x S Q := by
  intro t ht
  have bound : T ≤ T*P := by simpa using Nat.mul_le_mul_left T hp
  calc
    x (t+Q) = x ((t+Q)+T*P) := (period_pump h _ (by omega) _).symm
    _ = x ((t+T*P)+Q) := by congr 1; omega
    _ = x (t+T*P) := later _ (by omega)
    _ = x t := period_pump h _ ht _

theorem exact_of_last_discrepancy {α : Type} {x : Nat → α} {d : Nat}
    (tail : PeriodFrom x (d+1) 4) (last : x (d+4) ≠ x d) :
    ExactOnset x (d+1) := by
  refine ⟨tail, ?_⟩
  intro S P hp h
  refine Classical.byContradiction fun hle =>
    last (period_onset_rigidity hp h tail d (by omega))

def observed (r : Row) (t : Nat) : Bool := clock t || evol clock t r 0

theorem wordAt_w0001_eq (t : Nat) :
    Rule30Ether.wordAt Rule30Ether.w0001 t = decide (t % 4 = 3) := by
  have h : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [Rule30Ether.wordAt, Rule30Ether.w0001, h]

theorem clock_eq_wordAt (t : Nat) : clock t = Rule30Ether.wordAt Rule30Ether.w0001 t := by
  rw [clock_0001, wordAt_w0001_eq]

/-- The evolution of a right half `r` (site `+1` at index `0`) under the `0001` clock is column
`j + 1` of the kit's driven half `Rule30Ether.drv (wordAt w0001)` started from the same right half. -/
theorem evol_eq_drv (r : Nat → Bool) (t j : Nat) :
    OrdinaryEther80.evol OrdinaryEther80.clock t r j =
      Rule30Ether.drv (Rule30Ether.wordAt Rule30Ether.w0001) (fun p => r (p - 1)) t (j + 1) := by
  induction t generalizing j with
  | zero => simp [OrdinaryEther80.evol, Rule30Ether.drv]
  | succ t ih =>
    have h0 := Rule30Ether.drv_col0 (Rule30Ether.wordAt Rule30Ether.w0001) (fun p => r (p - 1)) t
    cases j with
    | zero =>
      simp only [OrdinaryEther80.evol, OrdinaryEther80.step, Rule30Ether.drv, Rule30Jen.rule,
        ih 0, ih 1, h0, clock_eq_wordAt]
    | succ k =>
      simp only [OrdinaryEther80.evol, OrdinaryEther80.step, Rule30Ether.drv, Rule30Jen.rule,
        ih k, ih (k + 1), ih (k + 2)]

/-- The observed mask is the clock or column `1` of the kit's driven half. -/
theorem observed_eq_drv (r : Nat → Bool) (t : Nat) :
    observed r t = (Rule30Ether.wordAt Rule30Ether.w0001 t ||
      Rule30Ether.drv (Rule30Ether.wordAt Rule30Ether.w0001) (fun p => r (p - 1)) t 1) := by
  rw [observed, evol_eq_drv, clock_eq_wordAt]

theorem restart (c : Nat → Bool) (a t : Nat) (r : Row) :
    evol c (a+t) r = evol (fun u => c (a+u)) t (evol c a r) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show a+(t+1)=a+t+1 by omega]
    simp only [evol, ih]

theorem observed_restart {a : Nat} (phase : a%4=0) (r : Row) (t : Nat) :
    observed r (a+t) = observed (evol clock a r) t := by
  have hc : (fun u => clock (a+u)) = clock := by
    funext u
    simp only [clock_0001, show (a+u)%4=u%4 by omega]
  simp only [observed, restart clock a t, hc, (congrFun hc t : clock (a+t) = clock t)]

end Ruliology.CellularAutomata.Rule30CarrierAbsorption
end

/- Dependency slice of CarrierPacked.lean -/
section
namespace Ruliology.CellularAutomata.Rule30CarrierAbsorption
open OrdinaryEther80 (Row clock clock_0001 step evol)


def packedStep (c : Bool) (s : Nat) : Nat :=
  Nat.bit c s ^^^ (s ||| (s >>> 1))

def packedRun (s : Nat) : Nat → Nat
  | 0 => s
  | t+1 => packedStep (decide (t%4=3)) (packedRun s t)

theorem packed_step_bit (s : Nat) (c : Bool) (i : Nat) :
    (packedStep c s).testBit i = step c s.testBit i := by
  cases i with
  | zero => simp only [packedStep, step, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_bit_zero, Nat.testBit_shiftRight, Nat.add_zero]
  | succ i =>
    simp only [packedStep, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight,
      Nat.testBit_bit_succ, step, Nat.add_comm 1]

/-- Rightmost site in the backward cone is i+t, including site zero. -/
theorem packed_cone {s L : Nat} {r : Row} (initial : ∀ i, i<L → r i = s.testBit i) :
    ∀ t i, i+t<L → evol clock t r i = (packedRun s t).testBit i := by
  intro t
  induction t with
  | zero => intro i h; exact initial i (by omega)
  | succ t ih =>
    intro i h
    rw [packedRun, packed_step_bit, ← clock_0001]
    cases i with
    | zero => simp only [evol, step, ih 0 (by omega), ih 1 (by omega)]
    | succ i => simp only [evol, step, ih i (by omega), ih (i+1) (by omega), ih (i+2) (by omega)]

def WindowAt (r : Row) (a : Nat) : Prop :=
  ∀ i, i<16 → evol clock a r i = (0x4415 : Nat).testBit i

end Ruliology.CellularAutomata.Rule30CarrierAbsorption
end

/- Dependency slice of CompactWall.lean -/
section
namespace Ruliology.CellularAutomata.Rule30CarrierAbsorption.CompactWall
open OrdinaryEther80 (Row evol step clock clock_0001)
open Ruliology.CellularAutomata.Rule30CarrierAbsorption (WindowAt PeriodFrom observed packedStep packed_step_bit)
open QuarterVerification (window window_bit)

def prefix16 (r : Row) : BitVec 16 := window 16 (fun p => r p.toNat) 0

theorem prefix_bit (r : Row) (i : Nat) (hi : i<16) :
    (prefix16 r).getLsbD i = r i := by
  simpa only [prefix16, Int.zero_add, Int.toNat_natCast] using window_bit 16 (fun p : Int => r p.toNat) 0 i hi

def seed17 (w : BitVec 16) (u : Bool) : Nat := (BitVec.ofBool u ++ w).toNat

private theorem read17 (r : Row) (i : Nat) (hi : i<17) :
    r i = (seed17 (prefix16 r) (r 16)).testBit i := by
  rw [seed17, BitVec.testBit_toNat, BitVec.getLsbD_append]
  by_cases h : i<16
  · rw [ite_eq_left h, prefix_bit _ _ h]
  · have e : i=16 := by omega
    subst i; simp

def nextWord (c u : Bool) (w : BitVec 16) : BitVec 16 :=
  BitVec.ofNat 16 (packedStep c (seed17 w u))

theorem next_prefix (r : Row) (c : Bool) :
    prefix16 (step c r) = nextWord c (r 16) (prefix16 r) := by
  apply BitVec.eq_of_getLsbD_eq_iff.2
  intro i hi
  rw [prefix_bit _ i hi, nextWord, BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and, packed_step_bit]
  cases i with
  | zero =>
    simp only [step]
    rw [read17 r 0 (by decide), read17 r 1 (by decide)]
  | succ i =>
    simp only [step]
    rw [read17 r i (by omega), read17 r (i+1) (by omega), read17 r (i+2) (by omega)]

abbrev Node := Nat × BitVec 16

def next (q : Node) (u : Bool) : Node :=
  ((q.1+1)%4, nextWord (decide (q.1=3)) u q.2)

def states : List Node := [(0,1044), (0,1348), (0,3092), (0,3396), (0,5140), (0,9236), (0,9540), (0,13332), (0,13636), (0,17732), (0,21524), (0,27972), (0,28212), (0,29716), (0,33812), (0,34116), (0,35860), (0,36164), (0,37908), (0,42004), (0,42308), (0,46100), (0,46404), (0,50500), (0,52244), (0,52548), (0,54292), (0,58692), (0,60980), (0,62484), (0,62788), (1,3438), (1,3638), (1,5486), (1,5686), (1,9046), (1,9582), (1,13878), (1,15726), (1,21870), (1,22070), (1,28014), (1,30062), (1,30262), (1,32110), (1,32310), (1,36206), (1,36406), (1,38254), (1,38454), (1,41814), (1,42350), (1,46646), (1,48494), (1,48694), (1,52590), (1,52790), (1,54638), (1,54838), (1,60782), (1,63030), (1,64878), (1,65078), (2,851), (2,1315), (2,4947), (2,5411), (2,9507), (2,13139), (2,13603), (2,17699), (2,21331), (2,21795), (2,29523), (2,29987), (2,30035), (2,32035), (2,33619), (2,34083), (2,37715), (2,38179), (2,42275), (2,45907), (2,46371), (2,46419), (2,48419), (2,50467), (2,54099), (2,54563), (2,62291), (2,62755), (2,62803), (2,64803), (3,1373), (3,1525), (3,3573), (3,5469), (3,5621), (3,7517), (3,13813), (3,15709), (3,17429), (3,22005), (3,23901), (3,28149), (3,32245), (3,34141), (3,34293), (3,36341), (3,38237), (3,38389), (3,40285), (3,46581), (3,48477), (3,48629), (3,50525), (3,52725), (3,54773), (3,56669), (3,60917), (3,62965), (3,64861), (3,65013)]

private theorem table : ∀ q ∈ states,
    (decide (q.1=3) || q.2.getLsbD 0) = decide (2≤q.1) ∧
    next q false ∈ states ∧ next q true ∈ states := by
  have h : states.all (fun q => decide (
    (decide (q.1=3) || q.2.getLsbD 0) = decide (2≤q.1) ∧
    next q false ∈ states ∧ next q true ∈ states)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

/-- The 123 reachable nodes are closed under either supplied far-boundary bit. -/
theorem compact_mask_tail (r : Row) (a : Nat) (ha : a%4=3) (w : WindowAt r a) :
    PeriodFrom (observed r) a 4 := by
  let node := fun t : Nat => (t%4, prefix16 (evol clock t r))
  have stepNode (t : Nat) : node (t+1) = next (node t) (evol clock t r 16) := by
    apply Prod.ext
    · change (t+1)%4=(t%4+1)%4; omega
    · change prefix16 (step (clock t) (evol clock t r))=_
      rw [next_prefix, clock_0001]; rfl
  have inv (n : Nat) : node (a+n) ∈ states := by
    induction n with
    | zero =>
      have same : prefix16 (evol clock a r) = (0x4415 : BitVec 16) := by
        apply BitVec.eq_of_getLsbD_eq_iff.2
        intro i hi
        rw [prefix_bit _ _ hi, w i hi]
        change _ = (BitVec.ofNat 16 0x4415).getLsbD i
        rw [BitVec.getLsbD_ofNat]
        simp only [hi, decide_true, Bool.true_and]
      change (a%4, prefix16 (evol clock a r)) ∈ states
      rw [ha,same]
      decide +kernel
    | succ n ih =>
      change node ((a+n)+1) ∈ states
      rw [stepNode]
      have closed := (table _ ih).2
      cases evol clock (a+n) r 16
      · exact closed.1
      · exact closed.2
  have value (t : Nat) (ht : a≤t) : observed r t = decide (2≤t%4) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht
    have h := (table _ (inv n)).1
    simpa only [node, prefix_bit _ 0 (by decide), observed, clock_0001] using h
  intro t ht
  rw [value _ (by omega), value _ ht, show (t+4)%4=t%4 by omega]

end Ruliology.CellularAutomata.Rule30CarrierAbsorption.CompactWall
end

/- Dependency slice of CompactRegular.lean -/
section
namespace Ruliology.CellularAutomata.Rule30CarrierAbsorption
open OrdinaryEther80 (Row clock evol clock_0001)
open QuarterVerification (BasinLayer etherTile terminalTile window window_bit basin_reaches_terminal)

def CollisionData (s d : Nat) : Prop :=
  packedRun s (d+2) % 65536 = 0x4415 ∧
  (packedRun s d).testBit 0 = true ∧
  (packedRun s (d+4)).testBit 0 = false ∧
  (packedRun s (d+1)).testBit 0 = true ∧
  (packedRun s (d+5)).testBit 0 = true

instance (s d : Nat) : Decidable (CollisionData s d) := by unfold CollisionData; infer_instance

theorem collision_data_exact {s d L : Nat} {r : Row}
    (hinit : ∀ i, i<L → r i = s.testBit i)
    (hL : d+17<L) (phase : d%4=1) (data : CollisionData s d) :
    ExactOnset (observed r) (d+1) := by
  have w : WindowAt r (d+2) := by
    intro i hi
    rw [packed_cone hinit _ _ (by omega), ← data.1]
    change _ = (packedRun s (d+2) % 2^16).testBit i
    rw [Nat.testBit_mod_two_pow]; simp only [hi, decide_true, Bool.true_and]
  have lock := CompactWall.compact_mask_tail r (d+2) (by omega) w
  have cell (u : Nat) (hu : u≤d+5) (hclock : u%4≠3) :
      observed r u = (packedRun s u).testBit 0 := by
    simp only [observed, clock_0001, decide_eq_false hclock, Bool.false_or]
    exact packed_cone hinit u 0 (by omega)
  have last : observed r (d+4) ≠ observed r d := by
    rw [cell _ (by omega) (by omega), cell _ (by omega) (by omega), data.2.1, data.2.2.1]
    decide
  apply exact_of_last_discrepancy _ last
  intro t ht
  by_cases h : t=d+1
  · subst t
    rw [show d+1+4 = d+5 by omega, cell _ (by omega) (by omega),
      cell _ (by omega) (by omega), data.2.2.2.1, data.2.2.2.2]
  · exact lock t (by omega)

private def terminalSeed (b : BitVec 4) : Nat := (b ++ terminalTile).toNat

set_option maxRecDepth 20000 in
private theorem terminal_data : ∀ b : Fin 16, CollisionData (terminalSeed (BitVec.ofNat 4 b.val)) 53 := by
  decide +kernel

/-- Every physical row with this 67-bit prefix converts at age 54, even
when the remaining infinitely many sites are unconstrained. -/
theorem terminal_exact (r : Row) (layer : BasinLayer 0 r) :
    ExactOnset (observed r) 54 := by
  let b := window 4 (fun p => r p.toNat) 67
  have matching (i : Nat) (hi : i<71) : r i = (terminalSeed b).testBit i := by
    simp only [terminalSeed, BitVec.testBit_toNat, BitVec.getLsbD_append]
    by_cases small : i<67
    · rw [ite_eq_left small]
      simpa using layer.2 i small
    · rw [ite_eq_right small, show b.getLsbD (i-67) = r (67+((i-67 : Nat) : Int)).toNat from
        window_bit _ _ _ _ (by omega)]
      congr 1
      omega
  have cert := terminal_data b.toFin
  have eqb : BitVec.ofNat 4 b.toFin.val = b := by simp
  rw [eqb] at cert
  exact collision_data_exact matching (by decide) (by decide) cert

theorem prepend_exact {α : Type} {x y : Nat → α} {a d : Nat}
    (agree : ∀ t, x (a+t) = y t) (pos : 0<d) (endExact : ExactOnset y d) :
    ExactOnset x (a+d) := by
  constructor
  · intro t ht
    let u := t-a
    have tu : t=a+u := by dsimp [u]; omega
    rw [tu, Nat.add_assoc, agree, agree, endExact.1 u (by omega)]
  · intro S P hp h
    have later : PeriodFrom y (S-a) P := by
      intro t ht
      rw [← agree, ← agree, ← Nat.add_assoc]
      exact h _ (by omega)
    have bound := endExact.2 _ _ hp later
    omega

/-- Exact earliest onset among every positive eventual period in the regular basin. -/
theorem regular_exact (m : Nat) (r : Row) (layer : BasinLayer m r) :
    ExactOnset (observed r) (200*m+54) :=
  prepend_exact (observed_restart (a:=200*m) (by omega) r) (by decide)
    (terminal_exact _ (basin_reaches_terminal m r layer))

end Ruliology.CellularAutomata.Rule30CarrierAbsorption
end

/- Dependency slice of CarrierVacuum.lean -/
section
namespace Ruliology.CellularAutomata.Rule30CarrierAbsorption
open OrdinaryEther80 (Row clock evol step)
open QuarterVerification (BasinLayer etherTile terminalTile)

def VacuumLayer (k : Nat) (r : Row) : Prop :=
  (∀ i, i<80*k → r i = etherTile.getLsbD (i%80)) ∧
  (∀ i, i<307 → r (80*k+i) = false)

def tileRun : Nat → Nat
  | 0 => 0
  | k+1 => etherTile.toNat ||| (tileRun k <<< 80)

theorem tileRun_bit (k i : Nat) :
    (tileRun k).testBit i = if i<80*k then etherTile.getLsbD (i%80) else false := by
  induction k generalizing i with
  | zero => simp [tileRun]
  | succ k ih =>
    rw [tileRun, Nat.testBit_or, Nat.testBit_shiftLeft, BitVec.testBit_toNat]
    by_cases hi : i<80
    · have hge : ¬ (80 ≤ i) := by omega
      simp [hge, Nat.mod_eq_of_lt hi, show i<80*(k+1) by omega]
    · have hge : 80 ≤ i := by omega
      rw [BitVec.getLsbD_of_ge etherTile i hge]
      simp only [hge, decide_true, Bool.true_and, Bool.false_or, ih]
      rw [show (i-80)%80=i%80 by omega]
      split <;> split <;> first | rfl | omega

theorem vacuum_matches (k : Nat) (r : Row) (v : VacuumLayer k r) :
    ∀ i, i<80*k+307 → r i = (tileRun k).testBit i := by
  intro i hi
  rw [tileRun_bit]
  split
  · exact v.1 _ ‹_›
  · have he : 80*k+(i-80*k)=i := by omega
    simpa only [he] using v.2 (i-80*k) (by omega)

private theorem single_collision : CollisionData (tileRun 1) 253 := by
  set_option maxRecDepth 10000 in decide +kernel

theorem single_vacuum_exact (r : Row) (v : VacuumLayer 1 r) :
    ExactOnset (observed r) 254 :=
  collision_data_exact (vacuum_matches 1 r v) (by decide) (by decide) single_collision

def basinWord (m : Nat) := tileRun m ||| (terminalTile.toNat <<< (80*m))

def CornerCheck (m : Nat) : Prop :=
  packedRun (tileRun (m+2)) 400 % 2^(80*m+67) = basinWord m

instance (m : Nat) : Decidable (CornerCheck m) := inferInstanceAs (Decidable (_ = _))

set_option maxRecDepth 10000 in
private theorem small_corner_table : ∀ m : Fin 9, CornerCheck m.val := by decide +kernel

theorem small_bootstrap (m : Nat) (hm : m<9) (r : Row) (v : VacuumLayer (m+2) r) :
    BasinLayer m (evol clock 400 r) := by
  have cert := small_corner_table ⟨m, hm⟩
  have read (i : Nat) (hi : i < 80*m+67) :
      evol clock 400 r i = (basinWord m).testBit i := by
    rw [packed_cone (vacuum_matches _ _ v) _ _ (by omega), ← cert]
    rw [Nat.testBit_mod_two_pow]
    simp only [hi, decide_true, Bool.true_and]
  constructor
  · intro i hi
    rw [read i (by omega), basinWord, Nat.testBit_or, Nat.testBit_shiftLeft, tileRun_bit]
    simp [hi, show ¬ (80*m ≤ i) by omega]
  · intro i hi
    rw [read _ (by omega), basinWord, Nat.testBit_or, Nat.testBit_shiftLeft, tileRun_bit]
    simp [show ¬ (80*m+i < 80*m) by omega, BitVec.testBit_toNat]

/-- A spatial translation commutes with the driven evolution wherever the
backward light cone lies strictly to the east of the driven site. -/
theorem shift_cone (r : Row) (a : Nat) :
    ∀ t j, t≤j → evol clock t r (a+j) = evol clock t (fun i => r (a+i)) j := by
  intro t
  induction t with
  | zero => intro _ _; rfl
  | succ t ih =>
    intro j hj
    obtain ⟨n, rfl⟩ : ∃ n, j=n+1 := ⟨j-1, by omega⟩
    rw [← Nat.add_assoc a n 1]
    simp only [evol, step]
    rw [ih n (by omega), show a+n+1=a+(n+1) by omega, ih (n+1) (by omega),
      show a+n+2=a+(n+2) by omega, ih (n+2) (by omega)]

private theorem ether_table : ∀ i : Fin 80, OrdinaryEther80.ether 0 (i.val+1) =
    etherTile.getLsbD i.val := by decide +kernel

theorem ether_at_tile (i : Nat) :
    OrdinaryEther80.ether 0 (i+1) = etherTile.getLsbD (i%80) := by
  have h := ether_table ⟨i%80, by omega⟩
  have hh : (i%80+1)%80=(i+1)%80 := by omega
  simpa only [OrdinaryEther80.ether, hh] using h

theorem ether_prefix_400 (k : Nat) (r : Row) (v : VacuumLayer k r) (i : Nat)
    (hi : i+400<80*k) : evol clock 400 r i = etherTile.getLsbD (i%80) := by
  let ref := OrdinaryEther80.truncation (80*k)
  have common (j : Nat) (hj : j<80*k) : ref j = (tileRun k).testBit j := by
    simp only [ref, OrdinaryEther80.truncation, hj, ite_true, ether_at_tile, tileRun_bit]
  have e := packed_cone common 400 i hi
  have full := OrdinaryEther80.finite_shadow (80*k) 400 i hi
  have phase : OrdinaryEther80.ether 400 (i+1) = OrdinaryEther80.ether 0 (i+1) := by rfl
  rw [packed_cone (vacuum_matches k r v) 400 i (by omega), ← e]
  exact full.trans (phase.trans (ether_at_tile i))

/-- The 400-tick ether/vacuum corner leaves one terminal tile after consuming
two 80-cell tiles. Site 80*k+306 is the largest initial index used. -/
theorem vacuum_bootstrap (m : Nat) (r : Row) (v : VacuumLayer (m+2) r) :
    BasinLayer m (evol clock 400 r) := by
  by_cases h : m<9
  · exact small_bootstrap m h r v
  let b := 80*(m-8)
  have splitAt : b+80*10=80*(m+2) := by dsimp [b]; omega
  have start : b+80*8=80*m := by dsimp [b]; omega
  let y : Row := fun i => r (b+i)
  have v' : VacuumLayer 10 y := by
    constructor
    · intro i hi
      change r (b+i) = _
      rw [v.1 _ (by omega), show (b+i)%80=i%80 by dsimp [b]; omega]
    · intro i hi
      change r (b+(80*10+i)) = _
      rw [← Nat.add_assoc, splitAt]
      exact v.2 _ hi
  have base := small_bootstrap 8 (by decide) y v'
  constructor
  · intro i hi
    by_cases left : i<b+400
    · exact ether_prefix_400 _ _ v _ (by omega)
    · let j := i-b
      have hij : b+j=i := by dsimp [j]; omega
      have same := shift_cone r b 400 j (by dsimp [j]; omega)
      rw [hij] at same
      rw [same, base.1 j (by dsimp [j]; omega)]
      congr 1
      dsimp [j,b]
      omega
  · intro i hi
    have same := shift_cone r b 400 (80*8+i) (by omega)
    rw [← Nat.add_assoc, start] at same
    exact same.trans (base.2 i hi)

theorem vacuum_exact (k : Nat) (hk : 0<k) (r : Row) (v : VacuumLayer k r) :
    ExactOnset (observed r) (200*k+54) := by
  cases k with
  | zero => omega
  | succ j =>
    cases j with
    | zero => exact single_vacuum_exact r v
    | succ m =>
      have h := regular_exact m _ (vacuum_bootstrap m r v)
      have result := prepend_exact (observed_restart (a:=400) (by decide) r) (by omega) h
      exact Eq.mp (congrArg (ExactOnset (observed r)) (by omega)) result

end Ruliology.CellularAutomata.Rule30CarrierAbsorption
end

/- Dependency slice of CarrierConsequences.lean -/
section
namespace Ruliology.CellularAutomata.Rule30CarrierAbsorption
open OrdinaryEther80 (Row clock evol ether ether_rule truncation finite_shadow)
open QuarterVerification (etherTile)

def SupportWidth (r : Row) (W : Nat) : Prop :=
  0<W ∧ r (W-1) = true ∧ ∀ i, W ≤ i → r i = false

def vacuumRow (k : Nat) : Row := (tileRun k).testBit

theorem all_white_tail (k : Nat) : VacuumLayer k (vacuumRow k) := by
  constructor
  · intro i hi; simp [vacuumRow, tileRun_bit, hi]
  · intro i hi
    simp [vacuumRow, tileRun_bit, show ¬(80 * k + i < 80 * k) by omega]

theorem vacuum_width (k : Nat) (hk : 0<k) : SupportWidth (vacuumRow k) (80*k-2) := by
  refine ⟨by omega, ?_, ?_⟩
  · simp only [vacuumRow, tileRun_bit, show 80*k-2-1<80*k by omega, ite_true,
      show (80*k-2-1)%80=77 by omega]
    decide
  · intro i hi
    rw [vacuumRow, tileRun_bit]
    split
    · have h : i%80=78 ∨ i%80=79 := by omega
      rcases h with h | h <;> rw [h] <;> decide
    · rfl

/-- Integer form of T=(5/2)W+59, with exact support width and exact ANY-period onset. -/
theorem quantitative_delay (k : Nat) (hk : 0<k) :
    SupportWidth (vacuumRow k) (80*k-2) ∧ ExactOnset (observed (vacuumRow k)) (200*k+54) ∧
      2*(200*k+54)=5*(80*k-2)+118 :=
  ⟨vacuum_width k hk, vacuum_exact k hk _ (all_white_tail k), by omega⟩

def limitRow : Row := fun i => ether 0 (i+1)

theorem limit_evol (t j : Nat) : evol clock t limitRow j = ether t (j+1) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    cases j with
    | zero =>
      simp only [evol, OrdinaryEther80.step, ih, clock]
      exact (ether_rule t 0).symm
    | succ j =>
      simp only [evol, OrdinaryEther80.step, ih]
      exact (ether_rule t (j+1)).symm

theorem vacuum_is_truncation (k : Nat) : vacuumRow k = truncation (80*k) := by
  funext i
  simp only [vacuumRow, tileRun_bit, truncation, ether_at_tile]

theorem mask_window (k t : Nat) (ht : t<80*k) :
    observed (vacuumRow k) t = observed limitRow t := by
  simp only [observed, vacuum_is_truncation, finite_shadow (80*k) t 0 (by omega), limit_evol]

theorem limit_period_eight : PeriodFrom (observed limitRow) 0 8 := by
  intro t _
  simp only [observed, limit_evol, clock, OrdinaryEther80.ether_eight_period]

/-- On each fixed finite observation window the finite masks agree eventually
with a purely periodic limit, although their earliest onsets are unbounded. -/
theorem periodic_limit_with_unbounded_delays :
    PeriodFrom (observed limitRow) 0 8 ∧
    (∀ H, ∃ K, ∀ k, K≤k → ∀ t, t≤H → observed (vacuumRow k) t=observed limitRow t) ∧
    (∀ N, ∃ k, 0<k ∧ N<200*k+54 ∧ ExactOnset (observed (vacuumRow k)) (200*k+54)) := by
  refine ⟨limit_period_eight, ?_, ?_⟩
  · intro H
    exact ⟨H+1, fun k hk t ht => mask_window _ _ (by omega)⟩
  · intro N
    exact ⟨N+1, by omega, by omega, (quantitative_delay (N+1) (by omega)).2.1⟩

end Ruliology.CellularAutomata.Rule30CarrierAbsorption
end


namespace Ruliology.CellularAutomata.Rule30CarrierAbsorption.StatementAudit
open OrdinaryEther80
open Ruliology.CellularAutomata.Rule30CarrierAbsorption (observed)

def center (t : Nat) := decide (t%4=3)

def update (c : Bool) (r : Nat → Bool) : Nat → Bool
  | 0 => c ^^ (r 0 || r 1)
  | p+1 => r p ^^ (r (p+1) || r (p+2))

def driven (r : Nat → Bool) : Nat → Nat → Bool
  | 0 => r
  | t+1 => update (center t) (driven r t)

def measured (r : Nat → Bool) (t : Nat) : Bool := center t || driven r t 0

theorem independent_dynamics (r : Nat → Bool) (t : Nat) :
    driven r t = OrdinaryEther80.evol OrdinaryEther80.clock t r := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [driven, ih, OrdinaryEther80.evol, OrdinaryEther80.clock_0001]
    funext j
    cases j <;> rfl

theorem independent_mask (r : Nat → Bool) (t : Nat) : measured r t = observed r t := by
  rw [measured, observed, independent_dynamics, OrdinaryEther80.clock_0001]
  rfl

def statement (r : Nat → Bool) (T : Nat) : Prop :=
  (∀ t, T≤t → measured r (t+4)=measured r t) ∧
  (∀ s p, 0<p → (∀ t, s≤t → measured r (t+p)=measured r t) → T≤s)

theorem regular_statement (m : Nat) (r : Nat → Bool)
    (tiles : ∀ i, i<80*m → r i=(0x29bac460f013fd922dba : BitVec 80).getLsbD (i%80))
    (endWord : ∀ j, j<67 → r (80*m+j)=(0x256983147050c72f2 : BitVec 67).getLsbD j) :
    statement r (200*m+54) := by
  have proof := Ruliology.CellularAutomata.Rule30CarrierAbsorption.regular_exact m r ⟨tiles,endWord⟩
  simpa only [statement, independent_mask, ExactOnset, PeriodFrom] using proof

theorem vacuum_statement (k : Nat) (hk : 0<k) (r : Nat → Bool)
    (tiles : ∀ i, i<80*k → r i=(0x29bac460f013fd922dba : BitVec 80).getLsbD (i%80))
    (white : ∀ j, j<307 → r (80*k+j)=false) :
    statement r (200*k+54) := by
  have proof := Ruliology.CellularAutomata.Rule30CarrierAbsorption.vacuum_exact k hk r ⟨tiles,white⟩
  simpa only [statement, independent_mask, ExactOnset, PeriodFrom] using proof

end Ruliology.CellularAutomata.Rule30CarrierAbsorption.StatementAudit

namespace Ruliology.CellularAutomata.Rule30CarrierAbsorption
open Ruliology.CellularAutomata.Rule30CarrierAbsorption.StatementAudit

/-- **Literal regular statement.** Prescribe the center to be black exactly at the times
`t ≡ 3 (mod 4)`. Let the eastern half evolve by Rule 30 from `r`, with `r 0` at site `+1`, and
observe `center t || r_t 0`. If `r` begins with `m` copies of the 80-bit word `B`, then the 67-bit
word `D`, with any continuation, the observation has period four from `200m+54`, and every
positive period from any `s` forces `200m+54 ≤ s`. -/
theorem regular_literal (m : Nat) (r : Nat → Bool)
    (tiles : ∀ i, i<80*m → r i=(0x29bac460f013fd922dba : BitVec 80).getLsbD (i%80))
    (endWord : ∀ j, j<67 → r (80*m+j)=(0x256983147050c72f2 : BitVec 67).getLsbD j) :
    statement r (200*m+54) :=
  Ruliology.CellularAutomata.Rule30CarrierAbsorption.StatementAudit.regular_statement m r tiles endWord

/-- **Literal vacuum statement.** The same observation, for a row beginning with `k ≥ 1` copies of
`B` followed by at least 307 white cells and any continuation, has exact onset `200k+54`. -/
theorem vacuum_literal (k : Nat) (hk : 0<k) (r : Nat → Bool)
    (tiles : ∀ i, i<80*k → r i=(0x29bac460f013fd922dba : BitVec 80).getLsbD (i%80))
    (white : ∀ j, j<307 → r (80*k+j)=false) :
    statement r (200*k+54) :=
  Ruliology.CellularAutomata.Rule30CarrierAbsorption.StatementAudit.vacuum_statement k hk r tiles white

end Ruliology.CellularAutomata.Rule30CarrierAbsorption
