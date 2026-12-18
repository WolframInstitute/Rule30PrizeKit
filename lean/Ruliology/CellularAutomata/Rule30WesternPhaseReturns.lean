module

public import Ruliology.CellularAutomata.Rule30WesternReferences
public import Ruliology.CellularAutomata.Rule30PeriodThreeCoupledEntry
public import Ruliology.CellularAutomata.Rule30FiniteStrips
public import Ruliology.CellularAutomata.Rule30FastImage
public import Ruliology.CellularAutomata.Rule30FiniteClockCertificate
public import Ruliology.CellularAutomata.Rule30ZeroBoundaryLanes

/-!
# Western return lags for short center clocks

For any full-line history, take two 20-date windows of a center clock
of primitive period 2 through 8. If the 19 sites strictly west of zero
agree on the two starting rows, their lag is divisible by a fixed
divisor greater than one of the period (`western_return_divisor`).
For 63 necklaces the divisor is the period. For 000111 it is 2,
and for 00000101, 00011101, 00011111, 00100101 and 00111101 it is 4.

For eight specified clocks, 16 western cells and 17 dates determine
the full phase (`western_return_phase`). An eastern strip with a free
outer input covers the possible center OR masks. Running the local
rule sideways recovers the strict west from each mask and the clock.
All phase comparisons use fresh strips, without a transient.

If after every cutoff the positive lags of equal 19-cell western
prefixes of the singleton have gcd one, there is no eventual center
period of length 2 through 8 (`no_short_period_of_returns`).
The return hypothesis is open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WesternPhaseReturns

open Rule30Jen Rule30Realization Rule30WesternReferences
open Rule30CoincidentForks (IsR30)
open Rule30PeriodThreeCoupledEntry (evol_left evol_cell)
open Rule30FiniteClockCertificate (pat periodic_mod)
open Rule30ZeroBoundaryLanes (pack pack_lt testBit_pack)
open Rule30FiniteStrips (Enc enc_step enc_encRow)
open Rule30StripCertificates (allBelow allBelow_spec fullSet testBit_one_shiftLeft)
open Rule30FastImage (bm fimage testBit_bm testBit_fullSet fimage_mem)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

/-! ## Sideways reconstruction -/

private theorem run_from {F : Nat → Int → Bool} (h : IsR30 F) (s : Nat) :
    ∀ j p, evol (F s) j p = F (s+j) p := by
  intro j
  induction j with
  | zero => intro p; rfl
  | succ j ih =>
    intro p
    rw [← Nat.add_assoc, h (s+j) p]
    simp only [evol, ih]

private def gate (x : Int → Bool) (t : Nat) := evol x t 0 || evol x t 1

/-- At index j, the second component represents column −(j+1).
Only the low d−j bits of that component matter. -/
private def pair (c m : Nat) : Nat → Nat × Nat
  | 0 => (c, (c >>> 1) ^^^ m)
  | j+1 =>
    let v := pair c m j
    (v.2, (v.2 >>> 1) ^^^ (v.2 ||| v.1))

private theorem pair_ok {x : Int → Bool} {c d : Nat}
    (hc : ∀ t ≤ d, c.testBit t = evol x t 0) :
    ∀ j t : Nat, j+t < d →
      ((pair c (pack (gate x) d) j).1.testBit t = evol x t (-(j:Int))) ∧
      ((pair c (pack (gate x) d) j).2.testBit t = evol x t (-(j:Int)-1)) := by
  intro j
  induction j with
  | zero =>
    intro t ht
    have lt : t < d := by omega
    constructor
    · exact hc t (by omega)
    · change ((c >>> 1) ^^^ pack (gate x) d).testBit t = evol x t (0-1)
      rw [Nat.testBit_xor, Nat.testBit_shiftRight, show 1+t=t+1 by omega,
        hc (t+1) (by omega), testBit_pack, evol_left x t 0]
      simp [lt, gate]
  | succ j ih =>
    intro t ht
    have a := ih t (by omega)
    have b := ih (t+1) (by omega)
    have ep : -((j+1 : Nat) : Int) = -(j:Int)-1 := by omega
    rw [ep]
    constructor
    · exact a.2
    · let v := pair c (pack (gate x) d) j
      change ((v.2 >>> 1) ^^^ (v.2 ||| v.1)).testBit t = _
      unfold v
      rw [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_or,
        show 1+t=t+1 by omega, b.2, a.2, a.1, evol_left x t (-(j:Int)-1),
        show -(j:Int)-1+1 = -(j:Int) by omega]

private def recover (d c m : Nat) : Nat :=
  pack (fun j => (pair c m j).2.testBit 0) d

private def westCode (x : Int → Bool) (d : Nat) : Nat :=
  pack (fun j => x (-(j:Int)-1)) d

private theorem recover_ok {x : Int → Bool} {c d : Nat}
    (hc : ∀ t ≤ d, c.testBit t = evol x t 0) :
    recover d c (pack (gate x) d) = westCode x d := by
  apply Nat.eq_of_testBit_eq
  intro j
  unfold recover westCode
  rw [testBit_pack, testBit_pack]
  by_cases hj : j < d
  · rw [(pair_ok hc j 0 (by omega)).2] <;> rfl
  · simp [hj]

/-! ## The mask tree. Bit r of S denotes the strip with packed state r. -/

private def selectMask (K : Nat) (a b : Bool) (S : Nat) : Nat :=
  if a then (if b then S else 0)
  else S &&& (if b then bm 0 K else fullSet K ^^^ bm 0 K)

private theorem selected {K r S : Nat} (a : Bool) (hr : r < 2^K)
    (hs : S.testBit r = true) :
    (selectMask K a (a || r.testBit 0) S).testBit r = true := by
  cases a <;> cases h : r.testBit 0 <;>
    simp [selectMask, h, hs, Nat.testBit_and, Nat.testBit_xor,
      testBit_bm, testBit_fullSet, hr]

/-- Every surviving leaf contributes a single bit indexed by the recovered west. -/
private def scan (K d c : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, S, m => if S = 0 then 0 else 1 <<< recover d c m
  | n+1, i, S, m =>
    if S = 0 then 0 else
    let a := c.testBit i
    let child := fun (b : Bool) =>
      let U := selectMask K a b S
      if U = 0 then 0 else
      scan K d c n (i+1) (fimage K a U) (m ||| (if b then 2^i else 0))
    child false ||| child true

private theorem scan_ok {x : Int → Bool} {K d c : Nat} (hk : 0 < K)
    (hc : ∀ t ≤ d, c.testBit t = evol x t 0) :
    ∀ n i S r : Nat, i+n=d → Enc x K i 0 r → S.testBit r = true →
      (scan K d c n i S (pack (gate x) i)).testBit (westCode x d) = true := by
  intro n
  induction n with
  | zero =>
    intro i S r hi _ hs
    have ne : S ≠ 0 := by intro e; rw [e, Nat.zero_testBit] at hs; contradiction
    rw [show i=d by omega, scan, if_neg ne, recover_ok hc, testBit_one_shiftLeft]
    simp
  | succ n ih =>
    intro i S r hi enc hs
    have ne : S ≠ 0 := by intro e; rw [e, Nat.zero_testBit] at hs; contradiction
    have ha := hc i (by omega)
    have hg : gate x i = (c.testBit i || r.testBit 0) := by
      rw [ha, enc.2 0 hk] <;> rfl
    let U := selectMask K (c.testBit i) (gate x i) S
    have hit : U.testBit r = true := by
      unfold U
      rw [hg]
      exact selected _ enc.1 hs
    have nz : U ≠ 0 := by intro e; rw [e, Nat.zero_testBit] at hit; contradiction
    have step := enc_step enc
    rw [← ha] at step
    have tail := ih (i+1) _ _ (by omega) step
      (fimage_mem (a := c.testBit i) enc.1 hit (evol x i (0+1+(K:Int))))
    let branch := fun b : Bool =>
      let V := selectMask K (c.testBit i) b S
      if V = 0 then 0 else
        scan K d c n (i+1) (fimage K (c.testBit i) V)
          (pack (gate x) i ||| (if b then 2^i else 0))
    have yes : (branch (gate x i)).testBit (westCode x d) = true := by
      change (if U = 0 then 0 else scan K d c n (i+1) (fimage K (c.testBit i) U)
        (pack (gate x) i ||| (if gate x i then 2^i else 0))).testBit _ = true
      rw [if_neg nz]
      exact tail
    rw [scan, if_neg ne]
    change (branch false ||| branch true).testBit (westCode x d) = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    cases h : gate x i <;> rw [h] at yes
    · exact Or.inl yes
    · exact Or.inr yes


/-! ## Packed certificate

From the low end a row uses eight bits for the clock (first date in bit
zero), four for its length, four for the divisor and the rest for the
depth checked. The phase loop enumerates every rotation of a row.
-/

def bits (r : Nat) := r % 256
def period (r : Nat) := (r >>> 8) % 16
def divisor (r : Nat) := (r >>> 12) % 16
def depth (r : Nat) := r >>> 16

private def codes (K r i : Nat) : Nat :=
  let d := depth r
  let c := pack (fun j => pat (period r) (bits r) (i+j)) (d+1)
  scan K d c d 0 (fullSet K) 0

private def check (K D r : Nat) : Bool :=
  decide (2 ≤ period r ∧ period r ≤ 8 ∧ 1 < divisor r ∧ divisor r ∣ period r ∧
    depth r ≤ D) &&
  allBelow (fun i => allBelow (fun j =>
    (i % divisor r == j % divisor r) || ((codes K r i &&& codes K r j) == 0))
    (period r)) (period r)

private theorem covers {F : Film} (h : IsR30 F) {K D r s u : Nat}
    (hk : 0 < K) (hd : depth r ≤ D)
    (clock : ∀ j ≤ D, F (s+j) 0 = pat (period r) (bits r) (u+j)) :
    (codes K r (u % period r)).testBit (westCode (F s) (depth r)) = true := by
  let c := pack (fun j => pat (period r) (bits r) (u % period r + j)) (depth r + 1)
  have hc : ∀ j ≤ depth r, c.testBit j = evol (F s) j 0 := by
    intro j hj
    unfold c
    rw [testBit_pack, run_from h, clock j (by omega)]
    simp only [decide_eq_true (show j < depth r + 1 by omega), Bool.true_and,
      pat, Nat.mod_add_mod]
  have e := enc_encRow (x := F s) K 0 0
  exact scan_ok hk hc (depth r) 0 (fullSet K) _ (by omega) e
    (by rw [testBit_fullSet]; exact decide_eq_true e.1)

private theorem same_code {x y : Int → Bool} {d D : Nat} (hd : d ≤ D)
    (h : ∀ j : Nat, j < D → x (-(j:Int)-1) = y (-(j:Int)-1)) :
    westCode x d = westCode y d := by
  apply Nat.eq_of_testBit_eq
  intro j
  unfold westCode
  rw [testBit_pack, testBit_pack]
  by_cases hj : j < d
  · rw [h j (by omega)]
  · simp [hj]

private theorem separate {K D r : Nat} (hk : 0 < K) (ok : check K D r = true)
    {F : Film} (hf : IsR30 F) {s t a : Nat}
    (hs : ∀ j ≤ D, F (s+j) 0 = pat (period r) (bits r) (a+s+j))
    (ht : ∀ j ≤ D, F (t+j) 0 = pat (period r) (bits r) (a+t+j))
    (hw : Recurrent.Prefix (Visibility.west (shift F s)) (Visibility.west (shift F t)) D) :
    1 < divisor r ∧ divisor r ∣ period r ∧
      (a+s) % divisor r = (a+t) % divisor r ∧ divisor r ∣ t-s := by
  unfold check at ok
  obtain ⟨hb, hc⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hp, _, hg, dvd, hd⟩ := of_decide_eq_true hb
  have pos : 0 < period r := by omega
  have left := covers (K := K) (r := r) (u := a+s) hf hk hd hs
  have right := covers (K := K) (r := r) (u := a+t) hf hk hd ht
  have eq := same_code (x := F s) (y := F t) hd hw
  rw [eq] at left
  have test := allBelow_spec (allBelow_spec hc _ (Nat.mod_lt (a+s) pos)) _
    (Nat.mod_lt (a+t) pos)
  have phase : (a+s) % divisor r = (a+t) % divisor r := by
    rcases Bool.or_eq_true_iff.mp test with he | he
    · rw [← Nat.mod_mod_of_dvd (a+s) dvd, ← Nat.mod_mod_of_dvd (a+t) dvd]
      exact beq_iff_eq.mp he
    · have hzero := beq_iff_eq.mp he
      have impossible := congrArg (fun z : Nat => z.testBit (westCode (F t) (depth r))) hzero
      simp [Nat.testBit_and, left, right] at impossible
  refine ⟨hg, dvd, phase, ?_⟩
  have hsub := Nat.dvd_sub (Nat.dvd_mul_right (divisor r) ((a+t)/divisor r))
    (Nat.dvd_mul_right (divisor r) ((a+s)/divisor r))
  have hs' := Nat.mod_add_div (a+s) (divisor r)
  have ht' := Nat.mod_add_div (a+t) (divisor r)
  rwa [show divisor r * ((a+t)/divisor r) - divisor r * ((a+s)/divisor r) = t-s by
    omega] at hsub

def batch0 : List Nat := [0x092202, 0x053304, 0x063306, 0x084408, 0x07440c]
private theorem batch0_ok : batch0.all (check 6 19) = true := by decide +kernel

def batch1 : List Nat := [0x05440e, 0x065510, 0x095518]
private theorem batch1_ok : batch1.all (check 6 19) = true := by decide +kernel

def batch2 : List Nat := [0x135514]
private theorem batch2_ok : batch2.all (check 6 19) = true := by decide +kernel

def batch3 : List Nat := [0x05551c, 0x09551a, 0x04551e, 0x076620, 0x0a6630]
private theorem batch3_ok : batch3.all (check 6 19) = true := by decide +kernel

def batch4 : List Nat := [0x076628, 0x052638, 0x0b6634, 0x09662c, 0x05663c]
private theorem batch4_ok : batch4.all (check 6 19) = true := by decide +kernel

def batch5 : List Nat := [0x06663a, 0x04663e, 0x087740, 0x0d7760, 0x087750]
private theorem batch5_ok : batch5.all (check 6 19) = true := by decide +kernel

def batch6 : List Nat := [0x087770, 0x097748, 0x0a7768, 0x0b7758, 0x087778]
private theorem batch6_ok : batch6.all (check 6 19) = true := by decide +kernel

def batch7 : List Nat := [0x0c7764]
private theorem batch7_ok : batch7.all (check 6 19) = true := by decide +kernel

def batch8 : List Nat := [0x127754]
private theorem batch8_ok : batch8.all (check 6 19) = true := by decide +kernel

def batch9 : List Nat := [0x0c7774]
private theorem batch9_ok : batch9.all (check 6 19) = true := by decide +kernel

def batch10 : List Nat := [0x0f776c]
private theorem batch10_ok : batch10.all (check 6 19) = true := by decide +kernel

def batch11 : List Nat := [0x09775c, 0x06777c]
private theorem batch11_ok : batch11.all (check 6 19) = true := by decide +kernel

def batch12 : List Nat := [0x13776a]
private theorem batch12_ok : batch12.all (check 6 19) = true := by decide +kernel

def batch13 : List Nat := [0x07777a, 0x0a7776, 0x05777e, 0x098880, 0x0d88c0]
private theorem batch13_ok : batch13.all (check 6 19) = true := by decide +kernel

def batch14 : List Nat := [0x0948a0, 0x0988e0, 0x0b8890, 0x0c88d0, 0x0c88b0]
private theorem batch14_ok : batch14.all (check 6 19) = true := by decide +kernel

def batch15 : List Nat := [0x0e88f0, 0x0a88c8, 0x0b88a8, 0x0a88e8, 0x0d8898]
private theorem batch15_ok : batch15.all (check 6 19) = true := by decide +kernel

def batch16 : List Nat := [0x0b88d8, 0x0748b8, 0x0b48f8, 0x0a48a4, 0x0a88e4]
private theorem batch16_ok : batch16.all (check 6 19) = true := by decide +kernel

def batch17 : List Nat := [0x0c88d4, 0x0e88b4, 0x0888f4, 0x0a88ac]
private theorem batch17_ok : batch17.all (check 6 19) = true := by decide +kernel

def batch18 : List Nat := [0x1088ec]
private theorem batch18_ok : batch18.all (check 6 19) = true := by decide +kernel

def batch19 : List Nat := [0x0988dc, 0x0748bc, 0x0788fc, 0x0888ea]
private theorem batch19_ok : batch19.all (check 6 19) = true := by decide +kernel

def batch20 : List Nat := [0x1088da]
private theorem batch20_ok : batch20.all (check 6 19) = true := by decide +kernel

def batch21 : List Nat := [0x0588fa, 0x0788f6, 0x0688fe]
private theorem batch21_ok : batch21.all (check 6 19) = true := by decide +kernel

/-- All primitive nonconstant binary necklaces of length at most eight. -/
def table : List Nat :=
  batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++ batch7 ++ batch8 ++ batch9 ++ batch10 ++ batch11 ++ batch12 ++ batch13 ++ batch14 ++ batch15 ++ batch16 ++ batch17 ++ batch18 ++ batch19 ++ batch20 ++ batch21

private theorem checked : table.all (check 6 19) = true := by
  simp only [table, List.all_append, batch0_ok, batch1_ok, batch2_ok, batch3_ok, batch4_ok, batch5_ok, batch6_ok, batch7_ok, batch8_ok, batch9_ok, batch10_ok, batch11_ok, batch12_ok, batch13_ok, batch14_ok, batch15_ok, batch16_ok, batch17_ok, batch18_ok, batch19_ok, batch20_ok, batch21_ok, Bool.and_true]

/-- The clocks 001011, 001101, 00010111, 00011101, 00100111, 00101011, 00101101, 00110101. -/
def sharpTable : List Nat := [0x0b6634, 0x09662c, 0x0a88e8, 0x1088b8, 0x0a88e4, 0x0c88d4, 0x0e88b4, 0x0a88ac]

private theorem sharp_checked :
    sharpTable.all (fun r => check 7 16 r && (divisor r == period r)) = true := by
  decide +kernel

/-- At address 2^P + a, a 24-bit record gives a row and a three-bit starting phase.
The coverage test below checks each record against the original P letters. -/
private def addresses : List Nat := [
  0x319830319832299820319831299821299822000000000000491010491011000000000000000000000000000000,
  0x2a20702a20733a20602a20724910103a20634220402a20713a20614910114220413a2062422042422043000000,
  0x22a8f12aa8e14aa8d14aa8c14aa8d39aa8a19aa8a432a8812aa8e24aa8c29aa8a232a8824aa8c332a88332a884000000,
  0x22a8f022a8f42aa8e022a8f34aa8d02aa8e44aa8c022a8f24aa8d24aa8d49aa8a02aa8e39aa8a34aa8c432a880,
  0x2b31e22931c25b31a25331824b31623b31422998223b31022931c35331833b31433b31035331843b31043b3105000000,
  0x2331f12b31e13331d12931c13198315b31a14b31655331813331d34b31614910113b31415b31a42998213b31453b3101,
  0x2331f23331d23198324b31603331d44910105b31a53b31402b31e35b31a34b31632998202931c43b31445331853b3100,
  0x2331f02331f52b31e02331f43331d02b31e52931c02331f33198303331d55b31a02b31e44b31642931c5533180,
  0x43bbc343bb8353bb436bbb035bbac343ba834bba4343ba0343bb846bbb0443ba8443ba046bbb0543ba0543ba06000000,
  0x33bbe243bbc263bba243bb827bbb6253bb4263bb226bbb024bbae25bbac293baa243ba8263bb254bba424bba4643ba02,
  0x3bbbd34bbae19bbb535bbac19bbb5593baa193baa643ba8163bba463bb2493baa44bba4153bb454bba4543ba8643ba01,
  0x2bbbf133bbe13bbbd143bbc153bbb163bba14bbae643bb8153bbb47bbb619bbb5153bb417bbb6563bb215bbac66bbb01,
  0x33bbe363bba37bbb6363bb234bbae393baa363bb264bba4043bbc453bb445bbac44bba4443bb8543ba856bbb0643ba00,
  0x2bbbf23bbbd253bbb24bbae053bbb59bbb527bbb665bbac03bbbd49bbb549bbb5693baa063bba593baa553bb4643ba80,
  0x2bbbf353bbb353bbb67bbb603bbbd59bbb5063bba653bb4033bbe47bbb644bbae463bb2043bbc55bbac543bb866bbb00,
  0x2bbbf02bbbf633bbe02bbbf53bbbd033bbe643bbc02bbbf453bbb03bbbd663bba033bbe54bbae543bbc643bb80,
  0x7447844c47046446846c46046445844a45045c44844c44044c47056c46054a45054c44056c46064c44064c4407000000,
  0x5a47c37447835447434c47035c46c36446835446436c46033a45c36445835c45434a45036c44c35c44834220434c4403,
  0x3a45e23a45c27445a26445825445625c45425245224a45025447256c44c25245255c44825446464220425c44874c4402,
  0x3c47e25a47c24447a27447828447625447425447224c47024c46e25c46c26446a26446823a20625446426c44c76c4602,
  0x4447a45447246446a46c44c17445a45245245245275c44815447455446455c45454220416446865c44864a45074c4401,
  0x2c47d33a45e14447533a45c18446d37445a15445676445814447555445614910115c45416446a65245215c45474a4501,
  0x3c47b44c46e18446d15c46c18446d66446a17445a76446818447653a20615445655446415c46c66c44c66445876c4601,
  0x3447f13c47e12c47d15a47c13c47b14447a13a45e77447812a20718447614447515447414c46e65447213a45c74c4701,
  0x5a47c45447445c46c45446443a45c45c45446c44c44220407447856446856445855c44854c47064a45066c46074c4400,
  0x3c47e34447a38447635447234c46e36446a33a20636c44c03a45e37445a35445635245235447265245265446475c4480,
  0x2c47d44447548446d45445604447564910106446a75c45404447a56446a57445a55245205447465c45466446874a4500,
  0x3447f22c47d23c47b23a45e02a20724447524c46e73a45c03c47b58446d28446d77445a08447665445665c46c7644580,
  0x3c47e48447644c46e43a20603a45e45445645447275446405a47c55c46c53a45c56c44c57447866445864c47076c4600,
  0x3447f33c47b32a20734c46e03c47b68446d08447675c46c02c47d58446d54447576446a04447a67445a6544747644680,
  0x3447f42a20703c47b78447602c47d64447504447a75447403c47e54c46e53a45e55447205a47c63a45c67447874c4700,
  0x3447f03447f73c47e03447f62c47d03c47e75a47c03447f53c47b02c47d74447a03c47e63a45e65a47c7744780]

/-- For every clock in `table`, equal strict western prefixes of length 19
force a return lag divisible by the listed divisor of the period. The two
center windows may overlap. The offset `a` sets the phase at time zero. -/
theorem western_return_divisor {r : Nat} (hr : r ∈ table)
    {F : Film} (hf : IsR30 F) {s t a : Nat}
    (hs : ∀ j ≤ 19, F (s+j) 0 = pat (period r) (bits r) (a+s+j))
    (ht : ∀ j ≤ 19, F (t+j) 0 = pat (period r) (bits r) (a+t+j))
    (hw : Recurrent.Prefix (Visibility.west (shift F s)) (Visibility.west (shift F t)) 19) :
    1 < divisor r ∧ divisor r ∣ period r ∧ divisor r ∣ t-s := by
  have ok := separate (by decide : 0 < 6) (List.all_eq_true.mp checked r hr) hf hs ht hw
  exact ⟨ok.1, ok.2.1, ok.2.2.2⟩

/-- For the eight clocks in `sharpTable`, 16 western sites suffice
to force the full period to divide the return lag. -/
theorem western_return_phase {r : Nat} (hr : r ∈ sharpTable)
    {F : Film} (hf : IsR30 F) {s t a : Nat}
    (hs : ∀ j ≤ 16, F (s+j) 0 = pat (period r) (bits r) (a+s+j))
    (ht : ∀ j ≤ 16, F (t+j) 0 = pat (period r) (bits r) (a+t+j))
    (hw : Recurrent.Prefix (Visibility.west (shift F s)) (Visibility.west (shift F t)) 16) :
    (a+s) % period r = (a+t) % period r ∧ period r ∣ t-s := by
  have ok := List.all_eq_true.mp sharp_checked r hr
  change (check 7 16 r && (divisor r == period r)) = true at ok
  obtain ⟨hc, he⟩ := Bool.and_eq_true_iff.mp ok
  rw [← beq_iff_eq.mp he]
  exact (separate (by decide : 0 < 7) hc hf hs ht hw).2.2

/-! ## All short periods, including powers and rotations -/

private def address (P a : Nat) : Nat :=
  let z := 2^P + a
  (addresses.getD (z / 16) 0 >>> (24 * (z % 16))) % 2^24

private def classified (P a : Nat) : Bool :=
  let r := address P a / 8
  let i := address P a % 8
  allBelow (fun j => a.testBit j == a.testBit 0) P ||
    (table.contains r && (decide (period r ∣ P) &&
      allBelow (fun j => a.testBit j == pat (period r) (bits r) (i+j)) P))

private theorem coverage :
    allBelow (fun P => decide (P < 2) || allBelow (classified P) (2^P)) 9 = true := by
  decide +kernel

private theorem normalize {f : Nat → Bool} {P : Nat} (lo : 2 ≤ P) (hi : P ≤ 8)
    (per : ∀ j, f (j+P) = f j) :
    (∀ j, f j = f 0) ∨ ∃ r ∈ table, ∃ i : Nat, ∀ j,
      f j = pat (period r) (bits r) (i+j) := by
  let a := pack f P
  have read : ∀ j < P, a.testBit j = f j := by
    intro j hj
    simp [a, testBit_pack, hj]
  have pos : 0 < P := by omega
  have h := allBelow_spec coverage P (by omega)
  have hc : allBelow (classified P) (2^P) = true := by
    simpa only [decide_eq_false (show ¬ P < 2 by omega), Bool.false_or] using h
  have ok : classified P a = true := allBelow_spec hc a (pack_lt _ _)
  let r := address P a / 8
  let i := address P a % 8
  change (allBelow (fun j => a.testBit j == a.testBit 0) P ||
    (table.contains r && (decide (period r ∣ P) &&
      allBelow (fun j => a.testBit j == pat (period r) (bits r) (i+j)) P))) = true at ok
  rcases Bool.or_eq_true_iff.mp ok with con | hit
  · left
    intro j
    have hj := Nat.mod_lt j pos
    have eq := beq_iff_eq.mp (allBelow_spec con _ hj)
    rw [periodic_mod per j, ← read _ hj, eq, read 0 pos]
  · right
    obtain ⟨mem, rest⟩ := Bool.and_eq_true_iff.mp hit
    obtain ⟨hd, letters⟩ := Bool.and_eq_true_iff.mp rest
    have dvd : period r ∣ P := of_decide_eq_true hd
    refine ⟨r, List.contains_iff_mem.mp mem, i, ?_⟩
    intro j
    have hj := Nat.mod_lt j pos
    have eq := beq_iff_eq.mp (allBelow_spec letters _ hj)
    rw [periodic_mod per j, ← read _ hj, eq]
    unfold pat
    rw [Nat.add_mod i (j%P), Nat.mod_mod_of_dvd j dvd, ← Nat.add_mod]

/-- At each cutoff no integer g > 1 divides every positive return lag
of equal strict western words of length 19. -/
def CoprimeReturns : Prop :=
  ∀ T g : Nat, 1 < g → ∃ s t : Nat, T ≤ s ∧ s < t ∧
    Recurrent.Prefix (Recurrent.west s) (Recurrent.west t) 19 ∧ ¬ g ∣ t-s

/-- Coprime western returns on every tail exclude every eventual center
period of length 2 through 8, whether or not the proposed period is least. -/
theorem no_short_period_of_returns (ret : CoprimeReturns) (P : Nat)
    (lo : 2 ≤ P) (hi : P ≤ 8) :
    ¬ ∃ T : Nat, ∀ t, T ≤ t → Rule30Prize.center (t+P) = Rule30Prize.center t := by
  rintro ⟨T, per⟩
  let f := fun j => cell (T+j) 0
  have hp : ∀ j, f (j+P) = f j := by
    intro j
    unfold f
    rw [← Nat.add_assoc]
    exact per (T+j) (by omega)
  rcases normalize lo hi hp with con | ⟨r, hr, i, clk⟩
  · have zero : ∀ q : Int, q < 0 → cell 0 q = false :=
      fun q h => cell_eq_false_of_lt 0 q (by omega)
    apply Rule30FiniteConfigs.no_column_eventually_constant
      (x := cell 0) (lo := 0) (by rfl) zero 0
    refine ⟨T, f 0, ?_⟩
    intro t ht
    rw [evol_cell 0 t 0, Nat.zero_add]
    have e := con (t-T)
    unfold f at e
    rwa [show T+(t-T) = t by omega] at e
  · have valid := List.all_eq_true.mp checked r hr
    unfold check at valid
    have good : 1 < divisor r := (of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1).2.2.1
    obtain ⟨s,t,hs,st,west,miss⟩ := ret T (divisor r) good
    have reads : ∀ u : Nat, ∀ j ≤ 19,
        shift cell T (u+j) 0 = pat (period r) (bits r) (i+u+j) := by
      intro u j _
      rw [Nat.add_assoc i u j]
      exact clk (u+j)
    have agree : Recurrent.Prefix (Visibility.west (shift (shift cell T) (s-T)))
        (Visibility.west (shift (shift cell T) (t-T))) 19 := by
      intro j hj
      change cell (T+(s-T)) (-(j:Int)-1) = cell (T+(t-T)) (-(j:Int)-1)
      rw [show T+(s-T)=s by omega, show T+(t-T)=t by omega]
      exact west j hj
    have div := (western_return_divisor hr (shift_rule SeedFamilies.physical T)
      (s := s-T) (t := t-T) (a := i) (reads _) (reads _) agree).2.2
    exact miss (by rwa [show t-T-(s-T)=t-s by omega] at div)

end Ruliology.CellularAutomata.Rule30WesternPhaseReturns
