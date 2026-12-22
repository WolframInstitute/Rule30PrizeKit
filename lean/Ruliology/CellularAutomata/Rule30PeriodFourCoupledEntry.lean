module

public import Ruliology.CellularAutomata.Rule30FiniteStrips
public import Ruliology.CellularAutomata.Rule30DrivenLeft

/-!
# Finite coupled entry for the period-four word `0001`

Suppose the center follows `0001` through a block start N, the initial
row is white below -W, and the east is arbitrary. Write the two cells
at +1,+2 in that order. Then `10` is impossible at N ≥ W+7. The additive
constant is sharp since all four pairs occur at W=26, N=32.
At N ≥ W + 2(max 12 (W+7) + 12)
only `00` and `01` remain. This gives a finite bound for the phase-zero
column-1 conclusion of `Rule30PeriodFourSkeleton.skeleton_0001`.
It does not settle `C3 w0001` or exclude a periodic center.

The pair alone has no persistent proper subset. Nine eastern cells suffice
to read a periodic center/right OR backwards from a terminal pair. For
`10` it has period eight after five ticks. Reconstruct the west on a
five-tick prefix and an eight-tick cycle. Each relevant seven-cell window
in its initial row contains black. For `11` the OR has period twelve
after warmup on any suffix without `10`. Apply the moving-edge window bound
on that suffix. The finite checks use single steps with a free outside
bit. No assumption about an infinite
continuation of the observed center is needed.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodFourCoupledEntry

open Rule30Jen Rule30Realization Rule30FiniteStrips Rule30FiniteMaskedJen
open Rule30StripCertificates (stripStep)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def Reads0001 (c : Int → Bool) (N : Nat) : Prop :=
  ∀ t, t ≤ N → evol c t 0 = decide (t%4 = 3)

def Pair (c : Int → Bool) (N : Nat) (b : Bool) : Prop :=
  evol c N 1 = true ∧ evol c N 2 = b

/-! ### Forward and backward sets of nine-cell strips

Bit r represents strip r with the first site in its low bit. Forward
index i counts ticks from any aligned start. Backward index j counts
remaining ticks modulo the indicated period, with index zero including
the final pair. The twelve-tick table omits `10` at block starts.
-/

private def forwardSet : Nat → Nat
  | 0 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 1 => 0xfbebfaebbb6afaebebeb9a6abb6afaebfaebfaeba96a9a6aebeb9a6abb6afaebbb6afaebbb6afaeb6aa99a6aa96a9a6afaebfaeba96a9a6aebeb9a6abb6afaeb
  | 2 => 0xaa6aba6aab6aba2a2a29926aab6aaa6baa6aaa6b292a926a2a29926aab6aba6baa6aba6aaa6a3a2b2a29826a292a926aaa6aaa6b292a926a2a29926aab6aba6b
  | 3 => 0xa86aba6aa962ba2828299222ab6aaa2baa6aa86b2928922228299262aa6aaa2ba86aba2aaa623a292829826229288222aa6aa06b2928922228289262aa6aaa2b
  | 4 => 0x54957195521131141416411157155117559550971414611114164191551551175495711551113116141640911614411155955093141461111414419155151117
  | 5 => 0xd269d84998484841c3491848994a58c95269508981401848c3c91868914258c99168d849904848c942091048894218485261508881409848c3c11868914248c9
  | 6 => 0x2a6a1a62234a982a0a28104a23688a692a680a61210a904a0a29124a23289a6b2a4a1a6202481a230a2002482128904a2a280a61210a924a0829124a23289a6b
  | 7 => 0xa86a986829629a2828219220a262aa298a6aa8692928922028299260aa6aaa29a06a9828aa42382928298240202082208a6aa0692928922028289260aa6aaa29
  | 8 => 0x54915091521131101416411157155113559150931414611114164191551551134495501151113112141240911614411155915093141461111414419155151113
  | 9 => 0xd269d84998484841c3491848194a58495269500981401848c3491848914258499168d8499048484942091048894218485261500881409848c341184891424849
  | 10 => 0xa6a1a622348982a0828104a236888690a680a612108904a0829124a2328986b2a4a1a6202481823082002482128904a0a280a612108924a0829124a2328986b
  | 11 => 0xa86a986821621a28282192202262aa290a6aa86921289220282992602a6aaa29a06a98282242382928298240202082000a6aa06921289220282892602a6aaa29
  | 12 => 0x54915091521121101416411157155112559150931414611014164191551551134495501051113012141240911614411055905093141461101414419155151113
  | 13 => 0xd269d84898484840c3491848184a58495269500881401848c3491848914258499168d8489048484842091048884218485261500881409848c341184891424849
  | 14 => 0xa6a0a622348982a0828104a236888690a680a602108904a0828124a2328986b2a4a0a6202481823082002482128904a0a280a602108924a0828124a2328986b
  | 15 => 0xa86a986820621a28282092202262aa290a6aa86920289220282892202a6aaa29a06a98282242382928288240202082000a6aa06920289220282892202a6aaa29
  | _ => 0

private def back8 : Nat → Nat
  | 0 => 0x22222262222226222222226222222622222222622222222222222222222222262222226222222622222222622222262222222262222222222222226222222226
  | 1 => 0x41010101010101050501010101010141410101010101010505010101010101414101010101010105050101010101014105010101050101050101010101010103
  | 2 => 0x80010001000100011001000100010001100100010001000100010011000100019001000100010001100100010001000110010001000100010001001100010001
  | 3 => 0x1000001010000000100040001000000010000010100000001000000010000000100000101000000010004000100000001000003010000000100000001
  | 4 => 0x80000010000000000000001000000000000000100000000000000010000000008000001000000000000000100000000000000010800000000000001
  | 5 => 0x80000000800000008000000000000000800000008000000080000000000000008000000080000000800000000000000080000000800000008000000000000000
  | 6 => 0x402000000000000040200000000000004020000040000000400000000000000040200000000000004020000000000000402000004000000040000
  | 7 => 0x80000000800000000000080000000000800000008000000000000800000000008000000080000000000008008000000080000000800000000000000
  | _ => 0

private def back12 : Nat → Nat
  | 0 => 0x88888888888888888889888888888888888888888888888888888888888888888888888888888888888988888888888888898888888888888888888888888888
  | 1 => 0x10101010101090101010101010101010101010101010101010101010109010101010101010109010101010101010101010101010101010101010101010101010
  | 2 => 0x1000100010001000100010001000100010001000100010003000100010001000100010001000100010001000100010001000100030001000100010001000100
  | 3 => 0x10000000100000001000000010000000100800001000000010000000100000001008000010000000100000001000000010000000100000001000000010000
  | 4 => 0x1000000000000000100000000000000010000000400000001000000000000000100000004000000010000000000000001000000040000000100000000
  | 5 => 0x8000400000000000800080000002000080004000000000008000800000000000800040000000000080008000000200008000400000004000800080000000
  | 6 => 0x40210000000008004020002000000000402000000000000000200020002000004021000000000800402000200000080040200000000000000020002000200
  | 7 => 0x8000800000002800000080008000000080008000000008000000800080408000800080000000280000008000800000000000800000000800000080008000880
  | 8 => 0x4000400000000400000040004000084040004000000044008000440040004000400040000000440000004000400008400000400080004400000044004000444
  | 9 => 0x44020400040000405002040004020044040204000400044000000440040004024402040004000440500204000402004450020400040004400400044004000446
  | 10 => 0x90001000100081001080001000800000800010001000800010000010008080009000100010008100108000100080000010800010100080001000001010000000
  | 11 => 0x20001000000000401040100020000000200020002000100000000000200000002000300000000040104010000000004020003000200010400000100
  | _ => 0

private def per (b : Bool) : Nat := if b then 12 else 8
private def warm (b : Bool) : Nat := if b then 12 else 5
private def back (b : Bool) := if b then back12 else back8
private def tone (b : Bool) (j : Nat) : Bool :=
  decide (j = 0 ∨ j = 1 ∨ (5 ≤ j ∧ (b = false ∨ j ≠ 8)))

private theorem forward_zero : ∀ r : Fin 512, (forwardSet 0).testBit r.val = true := by
  decide +kernel

private theorem forward_step : ∀ i : Fin 15, ∀ r : Fin 512, ∀ z : Bool,
    (forwardSet i.val).testBit r.val = true →
    (forwardSet (i.val+1)).testBit (stripStep 9 (decide (i.val%4 = 3)) z r.val) = true := by
  decide +kernel

private theorem back_zero : ∀ b : Bool, ∀ r : Fin 512,
    r.val.testBit 0 = true → r.val.testBit 1 = b → (back b 0).testBit r.val = true := by
  decide +kernel

private theorem back_step : ∀ b : Bool, ∀ j : Fin 12, j.val < per b →
    ∀ r : Fin 512, ∀ z : Bool,
    (b = true → j.val%4 = 0 → r.val.testBit 0 = true → r.val.testBit 1 = false → False) →
    (back b ((j.val + per b - 1) % per b)).testBit
      (stripStep 9 (decide (j.val%4 = 1)) z r.val) = true →
    (back b j.val).testBit r.val = true := by
  decide +kernel

private theorem read_table : ∀ b : Bool, ∀ i : Fin 16, warm b ≤ i.val → i.val < warm b + 4 →
    ∀ j : Fin 12, j.val < per b → (i.val+j.val)%4 = 0 →
    ∀ r : Fin 512, (forwardSet i.val).testBit r.val = true →
    (back b j.val).testBit r.val = true →
    (decide (i.val%4 = 3) || r.val.testBit 0) = tone b j.val := by
  decide +kernel

private theorem forward {c : Int → Bool} {N : Nat} (clk : Reads0001 c N) :
    ∀ i, i ≤ 15 → ∀ t, i ≤ t → t ≤ N → t%4 = i%4 →
    ∃ r, Enc c 9 t 0 r ∧ (forwardSet i).testBit r = true := by
  intro i
  induction i with
  | zero =>
    intro _ t _ _ _
    obtain ⟨r, hr⟩ : ∃ r, Enc c 9 t 0 r := ⟨_, enc_encRow 9 t 0⟩
    exact ⟨r, hr, forward_zero ⟨r, hr.1⟩⟩
  | succ i ih =>
    intro hi t ht endIn ph
    obtain ⟨r,hr,ok⟩ := ih (by omega) (t-1) (by omega) (by omega) (by omega)
    have step := enc_step hr
    rw [clk (t-1) (by omega), show (t-1)%4 = i%4 by omega, show t-1+1 = t by omega] at step
    exact ⟨_, step, forward_step ⟨i, by omega⟩ ⟨r, hr.1⟩ _ ok⟩

private theorem backward {c : Int → Bool} {N : Nat} {b : Bool}
    (clk : Reads0001 c N) (aligned : N%4 = 0) (last : Pair c N b) :
    ∀ d t, t+d = N →
    (b = true → ∀ u, t ≤ u → u < N → u%4 = 0 → ¬ Pair c u false) →
    ∀ r, Enc c 9 t 0 r → (back b (d % per b)).testBit r = true := by
  intro d
  induction d with
  | zero =>
    intro t ht _ r hr
    have e : t = N := by omega
    subst t
    rw [Nat.zero_mod]
    exact back_zero b ⟨r, hr.1⟩ ((hr.2 0 (by decide)).trans last.1)
      ((hr.2 1 (by decide)).trans last.2)
  | succ d ih =>
    intro t ht avoid r hr
    let j := (d+1) % per b
    have hj : j < per b := Nat.mod_lt _ (by cases b <;> decide)
    have bound : j < 12 := by
      have : per b ≤ 12 := by cases b <;> decide
      omega
    have ph : (j+t)%4 = 0 := by unfold j per; cases b <;> simp <;> omega
    have e : (j + per b - 1) % per b = d % per b := by
      unfold j per
      cases b <;> simp <;> omega
    have step := enc_step hr
    have a := ih (t+1) (by omega) (fun hb u lo => avoid hb u (by omega)) _ step
    have ec : evol c t 0 = decide (j%4 = 1) := by
      rw [clk t (by omega)]
      by_cases h : t%4 = 3
      · simp [h, show j%4 = 1 by omega]
      · simp [h, show j%4 ≠ 1 by omega]
    rw [ec, ← e] at a
    refine back_step b ⟨j,bound⟩ hj ⟨r,hr.1⟩ (evol c t (0+1+(9 : Nat))) ?_ a
    intro hb h0 h1 h2
    change j%4 = 0 at h0
    exact avoid hb t (by omega) (by omega) (by omega)
      ⟨(hr.2 0 (by decide)).symm.trans h1, (hr.2 1 (by decide)).symm.trans h2⟩

private theorem mask_of_pair {c : Int → Bool} {N t : Nat} {b : Bool}
    (clk : Reads0001 c N) (aligned : N%4 = 0) (last : Pair c N b)
    (lo : warm b ≤ t) (hi : t ≤ N)
    (avoid : b = true → ∀ u, t ≤ u → u < N → u%4 = 0 → ¬ Pair c u false) :
    orCol c 0 t = tone b ((N-t)%per b) := by
  let i := warm b + (t-warm b)%4
  let j := (N-t)%per b
  have h1 : warm b ≤ i := by unfold i; omega
  have h2 : i < warm b + 4 := by unfold i; omega
  have h3 : i < 16 := by
    have : warm b ≤ 12 := by cases b <;> decide
    omega
  have h4 : t%4 = i%4 := by unfold i; omega
  have h5 : i ≤ t := by unfold i; omega
  have hj : j < per b := Nat.mod_lt _ (by cases b <;> decide)
  have hj' : j < 12 := by
    have : per b ≤ 12 := by cases b <;> decide
    omega
  have ph : (i+j)%4 = 0 := by unfold j per; cases b <;> simp <;> omega
  obtain ⟨r,hr,ok⟩ := forward clk i (by omega) t h5 hi h4
  have lastBit := backward clk aligned last (N-t) t (by omega) avoid r hr
  have out := read_table b ⟨i,h3⟩ h1 h2 ⟨j,hj'⟩ hj ph ⟨r,hr.1⟩ ok lastBit
  have one : r.testBit 0 = evol c t 1 := hr.2 0 (by decide)
  show (evol c t 0 || evol c t 1) = _
  rw [clk t hi, h4, ← one]
  exact out

/-! ### Reconstructing the initial west for a final `10`

A state stores the column and its OR with the right neighbor. Each
coordinate stores ticks 0 through 12, repeating ticks 5 through 12.
The step is left XOR followed by the new OR.
-/

private abbrev State := Nat × Nat
private def ix (t : Nat) := if t < 5 then t else 5 + (t-5)%8
private def rotate (x : Nat) :=
  ((x >>> 1) &&& 4095) ||| (if x.testBit 5 then 4096 else 0)

private theorem rotate_bit (x t : Nat) :
    (rotate x).testBit (ix t) = x.testBit (ix (t+1)) := by
  have mask : ∀ i : Fin 13,
      Nat.testBit 4095 i.val = decide (i.val < 12) ∧
      Nat.testBit 4096 i.val = decide (i.val = 12) := by decide
  have lt : ix t < 13 := by unfold ix; split <;> omega
  have a : Nat.testBit 4095 (ix t) = decide (ix t < 12) := (mask ⟨_,lt⟩).1
  have b : Nat.testBit 4096 (ix t) = decide (ix t = 12) := (mask ⟨_,lt⟩).2
  rw [rotate, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, a]
  by_cases e : ix t = 12
  · have eq : ix (t+1) = 5 := by
      unfold ix at e ⊢
      split at e <;> split <;> omega
    rw [eq]
    have a0 : decide (ix t < 12) = false := by simp [e]
    have b1 : Nat.testBit 4096 (ix t) = true := by rw [b]; simp [e]
    rw [a0]
    cases h : x.testBit 5 <;> simp [b1]
  · have eq : ix (t+1) = ix t + 1 := by
      by_cases u : t < 5
      · by_cases v : t+1 < 5 <;> simp [ix,u,v] <;> omega
      · have v : ¬ t+1 < 5 := by omega
        simp [ix,u,v] at e ⊢ <;> omega
    have low : ix t < 12 := by omega
    cases h : x.testBit 5 <;> simp [b, e, low, eq, Nat.add_comm]

private def nextWest (s : State) : State :=
  let v := rotate s.1 ^^^ s.2
  (v, v ||| s.1)

private def walk (s : State) : Nat → State
  | 0 => s
  | j+1 => nextWest (walk s j)

private def initial (a b c d side : Bool) : State :=
  (2184, a.toNat + 2*b.toNat + 4*c.toNat + 8 + 16*d.toNat +
    (if side then 0x18e0 else 0xf80))

private theorem initial_bits : ∀ a b c d side : Bool, ∀ i : Fin 13,
    (initial a b c d side).1.testBit i.val = decide (i.val%4 = 3) ∧
    (initial a b c d side).2.testBit i.val =
      (if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c
       else if i.val = 3 then true else if i.val = 4 then d else
       tone false (((if side then 4 else 0) + 16 - i.val)%8)) := by
  decide +kernel

private def Models (c : Int → Bool) (N j : Nat) (s : State) : Prop :=
  (∀ t, t+j ≤ N → s.1.testBit (ix t) = evol c t (0-(j : Int))) ∧
  (∀ t, t+j < N → s.2.testBit (ix t) = orCol c (0-(j : Int)) t)

private theorem init_ok {c : Int → Bool} {N : Nat}
    (clk : Reads0001 c N) (aligned : N%4 = 0) (last : Pair c N false) :
    Models c N 0 (initial (orCol c 0 0) (orCol c 0 1) (orCol c 0 2)
      (orCol c 0 4) (decide (N%8 = 4))) := by
  let s := initial (orCol c 0 0) (orCol c 0 1) (orCol c 0 2)
    (orCol c 0 4) (decide (N%8 = 4))
  have small (t : Nat) : ix t < 13 := by unfold ix; split <;> omega
  have bits (t : Nat) := initial_bits (orCol c 0 0) (orCol c 0 1) (orCol c 0 2)
    (orCol c 0 4) (decide (N%8 = 4)) ⟨ix t, small t⟩
  constructor
  · intro t ht
    have eq : ix t % 4 = t%4 := by unfold ix; split <;> omega
    show s.1.testBit (ix t) = evol c t 0
    exact (bits t).1.trans (by change decide (ix t%4 = 3) = _; rw [eq, clk t (by omega)])
  · intro t ht
    show s.2.testBit (ix t) = orCol c 0 t
    have e := (bits t).2
    change s.2.testBit (ix t) =
      (if ix t = 0 then orCol c 0 0 else if ix t = 1 then orCol c 0 1
       else if ix t = 2 then orCol c 0 2 else if ix t = 3 then true
       else if ix t = 4 then orCol c 0 4 else
       tone false (((if decide (N%8 = 4) then 4 else 0) + 16 - ix t)%8)) at e
    rw [e]
    by_cases smallT : t < 5
    · have h3 : orCol c 0 3 = true := by
        unfold orCol
        rw [clk 3 (by omega)] <;> rfl
      rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
        simp [ix, h3]
    · have large : 5 ≤ ix t := by unfold ix; split <;> omega
      have m := mask_of_pair (t := t) clk aligned last (by change 5 ≤ t; omega)
        (by omega) (by intro h; contradiction)
      change orCol c 0 t = tone false ((N-t)%8) at m
      rw [m, if_neg (by omega : ix t ≠ 0), if_neg (by omega : ix t ≠ 1),
          if_neg (by omega : ix t ≠ 2), if_neg (by omega : ix t ≠ 3),
          if_neg (by omega : ix t ≠ 4)]
      congr 1
      by_cases h : N%8 = 4 <;> simp [h, ix, smallT] <;> omega

private theorem west_step {c : Int → Bool} {N j : Nat} {s : State}
    (h : Models c N j s) : Models c N (j+1) (nextWest s) := by
  have e : (0 : Int)-((j+1 : Nat) : Int) = 0-(j : Int)-1 := by omega
  have col (t : Nat) (ht : t+(j+1) ≤ N) :
      (rotate s.1 ^^^ s.2).testBit (ix t) = evol c t (0-((j+1 : Nat) : Int)) := by
    rw [Nat.testBit_xor, rotate_bit, h.1 (t+1) (by omega), h.2 t (by omega),
        e, Rule30FiniteMaskedJen.evol_left']
  refine ⟨col, ?_⟩
  intro t ht
  change ((rotate s.1 ^^^ s.2) ||| s.1).testBit (ix t) = _
  rw [Nat.testBit_or, col t (by omega), h.1 t (by omega), orCol,
      show (0 : Int)-((j+1 : Nat) : Int)+1 = 0-(j : Int) by omega]

private theorem walk_ok {c : Int → Bool} {N : Nat} {s : State}
    (h : Models c N 0 s) (j : Nat) : Models c N j (walk s j) := by
  induction j with
  | zero => exact h
  | succ j ih => exact west_step ih

private def HasBlack (s : State) : Prop :=
  ∃ i : Fin 7, (walk s i.val).1.testBit 0 = true

private instance (s : State) : Decidable (HasBlack s) := by
  unfold HasBlack
  infer_instance

private theorem west_table : ∀ a b c d side : Bool,
    let s := initial a b c d side
    walk s 52 = walk s 38 ∧
    ∀ j : Fin 52, 1 ≤ j.val → (38 ≤ j.val ∨ (j.val+6)%4 = 0) →
      HasBlack (walk s j.val) := by
  decide +kernel

private theorem walk_add (s : State) (m k : Nat) :
    walk (walk s m) k = walk s (m+k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [walk, ih, Nat.add_succ, walk]

private theorem black_window (a b c d side : Bool) (j : Nat)
    (lo : 1 ≤ j) (phase : 38 ≤ j ∨ (j+6)%4 = 0) :
    HasBlack (walk (initial a b c d side) j) := by
  let s := initial a b c d side
  obtain ⟨loop, short⟩ := west_table a b c d side
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases small : j < 52
    · exact short ⟨j, small⟩ lo phase
    have e : walk s j = walk s (j-14) := by
      calc
        walk s j = walk (walk s 52) (j-52) := by
          rw [walk_add, show 52+(j-52) = j by omega]
        _ = walk (walk s 38) (j-52) := by rw [loop]
        _ = walk s (j-14) := by rw [walk_add, show 38+(j-52) = j-14 by omega]
    change HasBlack (walk s j)
    rw [e]
    exact ih (j-14) (by omega) (by omega) (Or.inl (by omega))

/-- A terminal `10` forces an initial black within six sites of the
west light-cone endpoint. -/
theorem ten_forces_black {c : Int → Bool} {N : Nat}
    (clk : Reads0001 c N) (aligned : N%4 = 0) (last : Pair c N false) (hn : 7 ≤ N) :
    ∃ k, N-6 ≤ k ∧ k ≤ N ∧ c (-(k : Int)) = true := by
  obtain ⟨i,hi⟩ := black_window (orCol c 0 0) (orCol c 0 1) (orCol c 0 2)
    (orCol c 0 4) (decide (N%8 = 4)) (N-6) (by omega) (Or.inr (by omega))
  rw [walk_add] at hi
  have e := (walk_ok (init_ok clk aligned last) (N-6+i.val)).1 0 (by omega)
  rw [show ix 0 = 0 by decide, hi, Int.zero_sub] at e
  exact ⟨N-6+i.val, by omega, by omega, e.symm⟩

theorem no_ten_0001 {c : Int → Bool} {W N : Nat}
    (west : ∀ p : Int, p < -(W : Int) → c p = false)
    (clk : Reads0001 c N) (aligned : N%4 = 0) (late : W+7 ≤ N) :
    ¬ Pair c N false := by
  intro last
  obtain ⟨k,lo,_,on⟩ := ten_forces_black clk aligned last (by omega)
  rw [west (-(k : Int)) (by omega)] at on
  contradiction

/-! ### The other black-headed pair -/

private theorem has_edge {c : Int → Bool} {W N : Nat}
    (west : ∀ p : Int, p < -(W : Int) → c p = false)
    (clk : Reads0001 c N) (hn : 4 ≤ N) :
    ∃ m : Nat, m ≤ W ∧ c (-(m : Int)) = true ∧
      ∀ p : Int, p < -(m : Int) → c p = false := by
  rcases Rule30DrivenLeft.bounded_all_white_or_has_edge c W west with white | ⟨m,_,le,z,h⟩
  · have off : ∀ t, t ≤ 3 → ∀ p : Int, p < 0 → evol c t p = false := by
      intro t
      induction t with
      | zero => intro _ p hp; exact white p hp
      | succ t ih =>
        intro ht p hp
        have right : evol c t (p+1) = false := by
          by_cases eq : p+1 = 0
          · rw [eq, clk t (by omega)]
            simp [show t%4 ≠ 3 by omega]
          · exact ih (by omega) _ (by omega)
        show rule (evol c t (p-1)) (evol c t p) (evol c t (p+1)) = false
        rw [ih (by omega) (p-1) (by omega), ih (by omega) p hp, right] <;> rfl
    have step : evol c 4 0 = rule (evol c 3 (-1)) (evol c 3 0) (evol c 3 1) := rfl
    rw [clk 4 hn, off 3 (by decide) (-1) (by decide), clk 3 (by omega)] at step
    have bad : false = true := step
    contradiction
  · exact ⟨m,le,h,z⟩

def deadline0001 (W : Nat) := W + 2 * (max 12 (W+7) + 12)

/-- At every sufficiently late block start the pair belongs to `{00,01}`. -/
theorem coupled_enters_0001 {c : Int → Bool} {W N : Nat}
    (west : ∀ p : Int, p < -(W : Int) → c p = false)
    (clk : Reads0001 c N) (aligned : N%4 = 0) (late : deadline0001 W ≤ N) :
    evol c N 1 = false := by
  unfold deadline0001 at late
  cases h : evol c N 1 with
  | false => rfl
  | true =>
    have last : Pair c N true := by
      refine ⟨h, ?_⟩
      cases y : evol c N 2 with
      | true => rfl
      | false => exact False.elim (no_ten_0001 west clk aligned (by omega) ⟨h,y⟩)
    let s := max 12 (W+7)
    have budget : W+2*(s+12) ≤ N := late
    have low : 12 ≤ s := Nat.le_max_left _ _
    have far : W+7 ≤ s := Nat.le_max_right _ _
    have mask (t : Nat) (lo : s ≤ t) (hi : t ≤ N) :
        orCol c 0 t = tone true ((N-t)%12) := by
      apply mask_of_pair clk aligned last (by change 12 ≤ t; omega) hi
      intro _ u hu hu' phase
      exact no_ten_0001 (N := u) west (fun j hj => clk j (by omega)) phase (by omega)
    obtain ⟨m,le,on,zero⟩ := has_edge west clk (by omega)
    apply False.elim
    apply window_jen_col on zero (i := 0) (t₁ := s) (t₂ := s+12) (m+(s+12))
      (by omega) (by omega)
    · intro u hu
      rw [clk (s+u) (by omega), clk (s+12+u) (by omega),
          show (s+12+u)%4 = (s+u)%4 by omega]
    · intro u hu
      rw [mask (s+u) (by omega) (by omega), mask (s+12+u) (by omega) (by omega),
          show (N-(s+12+u))%12 = (N-(s+u))%12 by omega]

/-! ### Equality example at N = W + 6

The row uses positions -32 through 34, with bit 32 at the center.
Only entries in the shrinking cone are used.
-/

private def frame00 : Nat → Nat
  | 0 => 0x1f288a604c0
  | 1 => 0x21eddbb0f60
  | 2 => 0x72244899130
  | 3 => 0x9f7efdefbd8
  | 4 => 0x1e102042084c
  | 5 => 0x233870e71cf6
  | 6 => 0x75cc9939a713
  | 7 => 0x9477efceb9bd
  | 8 => 0x1f69020728e85
  | 9 => 0x212f8709ed2cd
  | 10 => 0x73e0c99e25e75
  | 11 => 0x9c317ee37c395
  | 12 => 0x1e65b0235064f5
  | 13 => 0x23bc987558bf15
  | 14 => 0x7487ec954d81b5
  | 15 => 0x97c827f574c295
  | 16 => 0x1f07c78151766f5
  | 17 => 0x218868c35b13a15
  | 18 => 0x72dcad6549bcb35
  | 19 => 0x9e47a53d7e879d5
  | 20 => 0x1e3e8bdc502c8e55
  | 21 => 0x2342d846d867d3d5
  | 22 => 0x75664cea4cb85c55
  | 23 => 0x953bf72bf78cc6d5
  | 24 => 0x1f5c811e810d76a55
  | 25 => 0x2147c3a2c39512bd5
  | 26 => 0x736864b664f5be855
  | 27 => 0x1d2cbf93bf1482cd5
  | 28 => 0x25e780fc81b7c6755
  | 29 => 0x7c38c107c2906b955
  | 30 => 0x64d638866f8a8f55
  | 31 => 0xbf534dcba0dad155
  | 32 => 0x1815d7478b14a5b55
  | _ => 0

private def frame10 : Nat → Nat
  | 0 => 0x46288102040
  | 1 => 0xeb6dc3870e0
  | 2 => 0x1292464c9930
  | 3 => 0x3effebf7efd8
  | 4 => 0x42002810204c
  | 5 => 0xe7006c3870f6
  | 6 => 0x13980a64c9913
  | 7 => 0x3cec1bbf7efbd
  | 8 => 0x4726288102085
  | 9 => 0xe9fb6dc3871cd
  | 10 => 0x12e092464c9a75
  | 11 => 0x3e31ffebf7eb95
  | 12 => 0x435a00281028f5
  | 13 => 0xe54b006c386d15
  | 14 => 0x13d7980a64ca5b5
  | 15 => 0x3c50ec1bbf7bc95
  | 16 => 0x46d9262881087f5
  | 17 => 0xea4ffb6dc39c815
  | 18 => 0x12bf0092464e7c35
  | 19 => 0x3e8181ffebf38655
  | 20 => 0x42c2c200281ccbd5
  | 21 => 0xe66667006c277855
  | 22 => 0x13bbbb980a6790cd5
  | 23 => 0x3c8888ec1bb8f9755
  | 24 => 0x47dddd26288d0f155
  | 25 => 0x684445fb6dd591b55
  | 26 => 0x2ceeec092454fa955
  | 27 => 0x6722261ffed70af55
  | 28 => 0x39f77b2002519a155
  | 29 => 0x4e1109f007daeb355
  | 30 => 0x733b9e18084a29d55
  | 31 => 0x1dc8e32c1cfb6e555
  | 32 => 0x247d35e6270923d55
  | _ => 0

private def frame01 : Nat → Nat
  | 0 => 0x7a0028102040
  | 1 => 0x8b006c3870e0
  | 2 => 0x1d980a64c9930
  | 3 => 0x24ec1bbf7efd8
  | 4 => 0x7f2628810204c
  | 5 => 0x81fb6dc3870f6
  | 6 => 0x1c2092464c9913
  | 7 => 0x2671ffebf7efbd
  | 8 => 0x7b9a0028102085
  | 9 => 0x88eb006c3871cd
  | 10 => 0x1dd2980a64c9a75
  | 11 => 0x245eec1bbf7eb95
  | 12 => 0x7ec2262881028f5
  | 13 => 0x82677b6dc386d15
  | 14 => 0x1c7b9092464ca5b5
  | 15 => 0x2688f9ffebf7bc95
  | 16 => 0x7add0e00281087f5
  | 17 => 0x8a4593006c39c815
  | 18 => 0x1dbecfd80a64e7c35
  | 19 => 0x2482704c1bbf38655
  | 20 => 0x7fc798f62881ccbd5
  | 21 => 0x68ed136dc277855
  | 22 => 0xad25bd246790cd5
  | 23 => 0x1a5fc85feb8f9755
  | 24 => 0x2bc07cc028d0f155
  | 25 => 0x686087606d591b55
  | 26 => 0xacb1c930a54fa955
  | 27 => 0x1a79a7fd9bd70af55
  | 28 => 0x2b8eb804e8519a155
  | 29 => 0x68d28c0f2cdaeb355
  | 30 => 0x2d5ed611e74a29d55
  | 31 => 0x6542533a397b6e555
  | 32 => 0x3d67ddcb4f0923d55
  | _ => 0

private def frame11 : Nat → Nat
  | 0 => 0x40a288102040
  | 1 => 0xe1b6dc3870e0
  | 2 => 0x13292464c9930
  | 3 => 0x3deffebf7efd8
  | 4 => 0x442002810204c
  | 5 => 0xee7006c3870f6
  | 6 => 0x123980a64c9913
  | 7 => 0x3f4ec1bbf7efbd
  | 8 => 0x41726288102085
  | 9 => 0xe31fb6dc3871cd
  | 10 => 0x135a092464c9a75
  | 11 => 0x3d4b1ffebf7eb95
  | 12 => 0x4579a00281028f5
  | 13 => 0xed0eb006c386d15
  | 14 => 0x12592980a64ca5b5
  | 15 => 0x3fcfeec1bbf7bc95
  | 16 => 0x40702262881087f5
  | 17 => 0xe09877b6dc39c815
  | 18 => 0x131ec9092464e7c35
  | 19 => 0x3da27f9ffebf38655
  | 20 => 0x44b780e00281ccbd5
  | 21 => 0x6f90c13006c277855
  | 22 => 0x20f963d80a6790cd5
  | 23 => 0x710f344c1bb8f9755
  | 24 => 0x1b91d6f6288d0f155
  | 25 => 0x28fa52136dd591b55
  | 26 => 0x6d0bdf3d2454fa955
  | 27 => 0x259841c5fed70af55
  | 28 => 0x7cece26c02519a155
  | 29 => 0x72737a607daeb355
  | 30 => 0x9f9d0bb084a29d55
  | 31 => 0x1e0e59899cfb6e555
  | 32 => 0x2313cedee70923d55
  | _ => 0

private def frame (x y : Bool) : Nat → Nat :=
  if x then (if y then frame11 else frame10) else (if y then frame01 else frame00)

private def atSite (x y : Bool) (t : Nat) (p : Int) : Bool :=
  if p < -32 then false else (frame x y t).testBit (p+32).toNat

private theorem frame_step : ∀ x y : Bool, ∀ t : Fin 32, ∀ i : Fin 65,
    let p := (i.val : Int) - 31
    atSite x y (t.val+1) p = rule (atSite x y t.val (p-1)) (atSite x y t.val p) (atSite x y t.val (p+1)) := by
  decide +kernel

private theorem cone (x y : Bool) : ∀ t : Nat, t ≤ 32 → ∀ p : Int,
    (t : Int)-32 ≤ p → p ≤ 34-(t : Int) →
    evol (atSite x y 0) t p = atSite x y t p := by
  intro t
  induction t with
  | zero => intro _ p _ _; rfl
  | succ t ih =>
    intro ht p lo hi
    show rule (evol (atSite x y 0) t (p-1)) (evol (atSite x y 0) t p)
      (evol (atSite x y 0) t (p+1)) = _
    rw [ih (by omega) (p-1) (by omega) (by omega), ih (by omega) p (by omega) (by omega),
        ih (by omega) (p+1) (by omega) (by omega)]
    have tab := frame_step x y ⟨t,by omega⟩ ⟨(p+31).toNat,by omega⟩
    let q := ((p+31).toNat : Int) - 31
    have e : atSite x y (t+1) q = rule (atSite x y t (q-1)) (atSite x y t q) (atSite x y t (q+1)) := tab
    rw [show q = p by unfold q; omega] at e
    exact e.symm

/-- At W+6 all four pairs occur for the same W. This rules out
a smaller uniform additive threshold for any proper set. -/
theorem sharp_all_pairs (x y : Bool) :
    ∃ c : Int → Bool, (∀ p : Int, p < -26 → c p = false) ∧ c (-26) = true ∧
      Reads0001 c 32 ∧ evol c 32 1 = x ∧ evol c 32 2 = y := by
  refine ⟨atSite x y 0, ?_, ?_, ?_, ?_⟩
  · intro p hp
    by_cases h : p < -32
    · simp [atSite, h]
    have low : ∀ a b : Bool, ∀ i : Fin 6, (frame a b 0).testBit i.val = false := by decide
    rw [atSite, if_neg h]
    exact low x y ⟨(p+32).toNat, by omega⟩
  · cases x <;> cases y <;> decide
  · intro t ht
    have tab : ∀ a b : Bool, ∀ i : Fin 33, atSite a b i.val 0 = decide (i.val%4 = 3) := by
      decide +kernel
    rw [cone x y t ht 0 (by omega) (by omega)]
    exact tab x y ⟨t,by omega⟩
  · rw [cone x y 32 (by decide) 1 (by decide) (by decide),
        cone x y 32 (by decide) 2 (by decide) (by decide)]
    cases x <;> cases y <;> decide

/-! ### Why pair persistence alone does not work

Use w = false for `0001` and w = true for `0111`. Each nonzero pair
can reach `00` and be reached from `00`, using actual coupled rows
white below -4. The rows for the two directions may differ.
-/

def letter (w : Bool) (t : Nat) : Bool :=
  if w then decide (1 ≤ t%4) else decide (t%4 = 3)

private def smallRow (k : Nat) (p : Int) : Bool :=
  if p < -4 then false else k.testBit (p+4).toNat

private def code (w intoZero x y : Bool) : Nat :=
  if intoZero then
    if w then (if x then (if y then 98 else 34) else 76)
    else (if x then (if y then 104 else 40) else 69)
  else
    if w then (if x then (if y then 524 else 268) else 12)
    else (if x then (if y then 1026 else 2) else 514)

private theorem local_edges : ∀ w intoZero x y : Bool, (x || y) = true →
    let c := smallRow (code w intoZero x y)
    (∀ i : Fin 5, evol c i.val 0 = letter w i.val) ∧
    c 1 = (if intoZero then x else false) ∧
    c 2 = (if intoZero then y else false) ∧
    evol c 4 1 = (if intoZero then false else x) ∧
    evol c 4 2 = (if intoZero then false else y) := by
  decide +kernel

/-- Neither word admits a nonempty proper set of eastern pairs preserved
by every coupled block. This concerns a one-block invariant only. -/
theorem no_pair_invariant (w : Bool) (S : Bool → Bool → Prop)
    (nonempty : ∃ x y, S x y)
    (closed : ∀ c : Int → Bool, (∀ p : Int, p < -4 → c p = false) →
      (∀ i, i ≤ 4 → evol c i 0 = letter w i) → S (c 1) (c 2) →
      S (evol c 4 1) (evol c 4 2)) : ∀ x y, S x y := by
  have move (d x y : Bool) (nz : (x || y) = true) :
      S (if d then x else false) (if d then y else false) →
      S (if d then false else x) (if d then false else y) := by
    obtain ⟨clock,a,b,u,v⟩ := local_edges w d x y nz
    have act := closed (smallRow (code w d x y)) (fun p hp => by simp [smallRow,hp])
      (fun i hi => clock ⟨i, by omega⟩)
    rw [a,b,u,v] at act
    exact act
  have zero : S false false := by
    obtain ⟨x,y,h⟩ := nonempty
    by_cases nz : (x || y) = true
    · exact move true x y nz h
    · cases x <;> cases y <;> simp_all
  intro x y
  by_cases nz : (x || y) = true
  · exact move false x y nz zero
  · cases x <;> cases y <;> simp_all

end Ruliology.CellularAutomata.Rule30PeriodFourCoupledEntry
