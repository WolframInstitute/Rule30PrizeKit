module

public import Ruliology.CellularAutomata.Rule30FastImage
public meta import Lean.Elab.Term

/-!
# Sets of strips for the gap test

The gap tables of `Rule30Readiness` and their finite checks, on strips of seventeen cells with a free
cell beyond them. `ready` and `fully` are the strips of levels 1 and 2, given by the first four and
the first eight cells. `zone w` holds the strips after `w` wide runs in a row. The checks: which gaps lead
from each level to the next (`gaps_checked`, `seven_more`, `seven_seven`), the neighbor during a run
(`known_checked`), and six wide runs lead into `fully` (`zone_step`, `zone_fully`).

The elaborator only supplies the six numbers `zone1` to `zone6`. The kernel checks every property of
them that is used.
-/

@[expose] public section

-- The kernel checks run one after another, so that their memory does not add up.
set_option Elab.async false

namespace Ruliology.CellularAutomata.Rule30Readiness
open Rule30FastImage
open Rule30StripCertificates (fullSet)

/-! ## The gap tables -/

/-- White ticks from level `l` through `r` black ticks to level 1. `0` means never. -/
def gap (l r : Nat) : Nat :=
  if 9 ≤ r then 9 else
  match l with
  | 0 => [0, 0, 0, 0, 0, 0, 11, 11, 9].getD r 0
  | 1 => [0, 10, 8, 0, 7, 9, 9, 11, 9].getD r 0
  | _ => [0, 2, 6, 8, 7, 1, 7, 1, 9].getD r 0

/-- White ticks from level `l` through `r` black ticks to level 2, when `gap l r ≠ 0`. -/
def gap2 (l r : Nat) : Nat := if l = 2 ∧ r = 7 then 7 else gap l r + 7

/-- From level `l`, the neighbor is known through a run of `r` black ticks. -/
def known (l r : Nat) : Bool :=
  decide (9 ≤ r) || (l == 1 && (r == 1 || r == 2 || r == 4)) || (l == 2 && decide (1 ≤ r))

/-- White gap of a wide run of `r` black ticks. -/
def wideGap (r : Nat) : Nat := [0, 16, 13, 18, 14, 15, 14, 16].getD r 0

/-- The white tick, counted from 0, at which the neighbor turns black. -/
def delay (r : Nat) : Nat := if 5 ≤ r then 1 else [0, 2, 0, 4, 0].getD r 0

/-! ## The sets -/

def ready : Nat := 0x2028 * ((2 ^ 131072 - 1) / (2 ^ 16 - 1))
def fully : Nat := 0x2020000800202000202000080020202020200008002020000020000800202028 * ((2 ^ 131072 - 1) / (2 ^ 256 - 1))

def level : Nat → Nat
  | 0 => fullSet 17
  | 1 => ready
  | _ => fully

/-- The image of a set of strips while the column reads `u`. -/
def run (u : List Bool) (S : Nat) : Nat := u.foldl (fun A a => fimage 17 a A) S

/-- `A` is contained in `B`. (`A` occurs once, so the kernel computes it once.) -/
def incl (A B : Nat) : Bool := A ||| B == B

/-- The strips after `r < n` black ticks from `S`, for the `r` with `g r = k`. -/
def entrants (S : Nat) (g : Nat → Nat) (k : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => if g r = k then entrants S g k r ||| run (List.replicate r true) S
      else entrants S g k r

/-- `k` white ticks from `A`, where the strips `e j` join when `j ≥ 1` ticks remain. One pass serves
all black runs at once. -/
def merge (e : Nat → Nat) : Nat → Nat → Nat
  | 0, A => A
  | k + 1, A => merge e k (run [false] (A ||| e (k + 1)))

/-- The strips after every run of `r < n` black and `g r ≥ 1` white ticks from `S`. -/
def through (S : Nat) (g : Nat → Nat) (n : Nat) : Nat := merge (fun k => entrants S g k n) 18 0

open Lean Meta Elab Term in
/-- The value of a closed number expression, computed by the kernel. -/
local elab "value% " t:term : term => do
  let e ← instantiateMVars (← elabTermEnsuringType t (mkConst ``Nat))
  let v ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)
  unless v.isRawNatLit do throwError "not a number"
  return v

/-- `B` and what eight more white ticks make of it. -/
def settled (B : Nat) : Nat := B ||| merge (fun _ => B) 8 0

def zone1 : Nat := value% (settled (value% (through (fullSet 17) wideGap 8)))
def zone2 : Nat := value% (settled (value% (through zone1 wideGap 8)))
def zone3 : Nat := value% (settled (value% (through zone2 wideGap 8)))
def zone4 : Nat := value% (settled (value% (through zone3 wideGap 8)))
def zone5 : Nat := value% (settled (value% (through zone4 wideGap 8)))
def zone6 : Nat := value% (settled (value% (through zone5 wideGap 8)))

/-- Strips after `w` wide runs in a row. -/
def zone : Nat → Nat
  | 0 => fullSet 17
  | 1 => zone1
  | 2 => zone2
  | 3 => zone3
  | 4 => zone4
  | 5 => zone5
  | _ => zone6

/-- No strip of `A` has a black nearest cell. -/
def white (A : Nat) : Bool := A &&& bm 0 17 == 0

/-- After `r` black ticks from `S`, the neighbor is white for `delay r` white ticks, then black. -/
def turns (S r : Nat) : Bool :=
  (List.range (delay r)).all (fun s =>
    white (run (List.replicate r true ++ List.replicate s false) S)) &&
  incl (run (List.replicate r true ++ List.replicate (delay r) false) S) (bm 0 17)

/-! ## The finite checks -/

set_option maxRecDepth 100000

theorem gaps_checked : ∀ l, l < 3 → incl (through (level l) (gap l) 10) ready = true := by
  decide +kernel
theorem seven_more : incl (run (List.replicate 7 false) ready) fully = true := by decide +kernel
theorem seven_seven :
    incl (run (List.replicate 7 true ++ List.replicate 7 false) fully) fully = true := by
  decide +kernel

theorem gap_bound : ∀ l, l < 3 → ∀ r, r < 10 → gap l r ≤ 18 := by decide
theorem wideGap_bound : ∀ r, r < 8 → 1 ≤ r → 1 ≤ wideGap r ∧ wideGap r ≤ 18 := by decide

theorem known_checked : ∀ l, l < 3 → ∀ r, r < 10 → known l r = true → turns (level l) r = true := by
  decide +kernel

theorem ready_closed : incl (run [false] ready) ready = true := by decide +kernel
theorem fully_closed : incl (run [false] fully) fully = true := by decide +kernel
theorem fully_ready : incl fully ready = true := by decide +kernel

theorem zone_step : ∀ w, w < 7 →
    incl (through (zone w) wideGap 8) (zone (min (w + 1) 6)) = true := by decide +kernel
theorem zone_closed : ∀ w, w < 7 → incl (run [false] (zone w)) (zone w) = true := by decide +kernel
theorem zone_down : ∀ w, w < 6 → incl (zone (w + 1)) (zone w) = true := by decide +kernel
theorem zone_fully : incl (zone 6) fully = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Readiness
