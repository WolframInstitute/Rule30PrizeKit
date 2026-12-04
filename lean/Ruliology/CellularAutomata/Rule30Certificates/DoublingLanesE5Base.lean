module

/-! # Rule 30: e = 5 (L = 64) doubling-lane packed Kogge-Stone base definitions & range helpers -/

@[expose] public section

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

namespace Ruliology.CellularAutomata.Rule30Certificates.DoublingLanesE5

/-- Strict boolean conjunction implemented via `Bool.rec` for fast kernel reduction. -/
noncomputable def band (a b : Bool) : Bool := Bool.rec false b a

/-- Iterative-squaring bitmask helper for `patFast`. -/
noncomputable def patFastLoop (s : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun acc => acc)
    (fun k ih acc =>
      let shift := Nat.pow 2 (Nat.add s (Nat.add 1 k))
      ih (Nat.lor acc (Nat.shiftLeft acc shift)))

/-- `2^n`-bit lane pattern whose bit `lane` equals `lane.testBit s` for `s < n`, `lane < 2^n`. -/
noncomputable def patFast (n s : Nat) : Nat :=
  let block := Nat.pow 2 s
  let base := Nat.shiftLeft (Nat.sub (Nat.pow 2 block) 1) block
  patFastLoop s (Nat.sub (Nat.sub n 1) s) base

/-- Cyclic left rotation of a `(64 * W)`-bit packed column by `d` ticks (`d * W` bits). -/
noncomputable def rotL (W all64 d x : Nat) : Nat :=
  let s1 := Nat.mul d W
  let s2 := Nat.mul (Nat.sub 64 d) W
  Nat.lor (Nat.land (Nat.shiftLeft x s1) all64) (Nat.shiftRight x s2)

/-- Bitwise AND reduction of all 64 ticks into the lowest `W` bits (6 doubling rounds). -/
noncomputable def andAll64 (W : Nat) (x : Nat) : Nat :=
  let x1 := Nat.land x (Nat.shiftRight x (Nat.mul 32 W))
  let x2 := Nat.land x1 (Nat.shiftRight x1 (Nat.mul 16 W))
  let x3 := Nat.land x2 (Nat.shiftRight x2 (Nat.mul 8 W))
  let x4 := Nat.land x3 (Nat.shiftRight x3 (Nat.mul 4 W))
  let x5 := Nat.land x4 (Nat.shiftRight x4 (Nat.mul 2 W))
  Nat.land x5 (Nat.shiftRight x5 W)

/-- Exact 6-round cyclic Kogge-Stone parallel-prefix next-column step for all 64 ticks × `W` lanes.
Returns `(p64, g64)` where `p64` has bit `lane = 0` iff column `p1` is non-white in `lane`,
and `g64` holds the unique `64`-periodic next column `d'(i + 2)` on every non-white lane. -/
noncomputable def nextCol64 (W all64 p2 p1 : Nat) : Nat × Nat :=
  let p0 := rotL W all64 1 (Nat.xor all64 p1)
  let g0 := rotL W all64 1 (Nat.xor p2 p1)
  let p1r := rotL W all64 1 p0; let g1r := rotL W all64 1 g0
  let g1 := Nat.xor (Nat.land p0 g1r) g0; let p1' := Nat.land p0 p1r
  let p2r := rotL W all64 2 p1'; let g2r := rotL W all64 2 g1
  let g2 := Nat.xor (Nat.land p1' g2r) g1; let p2' := Nat.land p1' p2r
  let p4r := rotL W all64 4 p2'; let g4r := rotL W all64 4 g2
  let g4 := Nat.xor (Nat.land p2' g4r) g2; let p4' := Nat.land p2' p4r
  let p8r := rotL W all64 8 p4'; let g8r := rotL W all64 8 g4
  let g8 := Nat.xor (Nat.land p4' g8r) g4; let p8' := Nat.land p4' p8r
  let p16r := rotL W all64 16 p8'; let g16r := rotL W all64 16 g8
  let g16 := Nat.xor (Nat.land p8' g16r) g8; let p16' := Nat.land p8' p16r
  let p32r := rotL W all64 32 p16'; let g32r := rotL W all64 32 g16
  let g32 := Nat.xor (Nat.land p16' g32r) g16; let p32' := Nat.land p16' p32r
  (p32', g32)

/-- Packed 64-tick × `W`-lane doubling-lane runner (list-free, active-free via `rem &&& p64 == 0`). -/
noncomputable def runPacked (W all1 all64 : Nat) (fuel : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec
    (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (fun _ _ _ _ _ _ _ => false)
    (fun _ ih p2 p1 z0 m1 m2 m0 caught =>
      let nz := Nat.xor all64 p1
      let caught' := Nat.lor caught (Nat.land m1 nz)
      let allCaught := Nat.land all1 (andAll64 W caught')
      Bool.rec
        (let rem := Nat.xor all1 allCaught
         let nxt := nextCol64 W all64 p2 p1
         Bool.rec
           false
           (let m1' := Nat.land (Nat.lor z0 m0) p1
            let m2' := Nat.land m1 p1
            let m0' := Nat.land m2 p1
            ih p1 nxt.2 nz m1' m2' m0' caught')
           (Nat.beq (Nat.land rem nxt.1) 0))
        true
        (Nat.beq allCaught all1))
    fuel

/-- Packs the 14 free bits `patFast 14 s` into ticks `17 + s` (`s = 0..13`) of the lower half. -/
noncomputable def buildFree14 (W : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun acc => acc)
    (fun s ih acc =>
      ih (Nat.lor acc (Nat.shiftLeft (patFast 14 s) (Nat.mul (Nat.add 17 s) W))))

/-- Places MSB-first 17-bit prefix `p` into ticks `0..16` (tick `t` gets bit `16 - t` of `p`). -/
noncomputable def placePrefix17 (W all1 p : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun acc => acc)
    (fun t ih acc =>
      let acc' := Bool.rec acc (Nat.lor acc (Nat.shiftLeft all1 (Nat.mul t W)))
        (Nat.testBit p (Nat.sub 16 t))
      ih acc')

/-- Verifies all `2^14 = 16,384` anti-periodic `L = 64` columns with MSB-first prefix `p`
on ticks `0..16`, `f(31) = false`, and arbitrary bits on ticks `17..30`. -/
noncomputable def checkPrefix17 (p fuel : Nat) : Bool :=
  let W := 16384
  let all1 := Nat.sub (Nat.pow 2 W) 1
  let all32 := Nat.sub (Nat.pow 2 (Nat.mul 32 W)) 1
  let all64 := Nat.sub (Nat.pow 2 (Nat.mul 64 W)) 1
  let lo := Nat.lor (buildFree14 W 14 0) (placePrefix17 W all1 p 17 0)
  let f := Nat.lor lo (Nat.shiftLeft (Nat.xor all32 lo) (Nat.mul 32 W))
  let nf := Nat.xor all64 f
  let col3 := rotL W all64 1 nf
  runPacked W all1 all64 fuel all64 col3 0 nf f 0 0

/-- Checks internal shifts `u ∈ 1..16` for MSB-first 17-bit rotation minimality. -/
def checkShiftU (p : Nat) : Nat → Bool
  | 0 => true
  | u + 1 =>
    let len := 17 - (u + 1)
    let mask := (1 <<< len) - 1
    decide ((p >>> (u + 1)) ≤ (p &&& mask)) && checkShiftU p u

/-- Checks anti-periodic complement shifts `32 + v` (`v ∈ 0..16`) for 17-bit rotation minimality. -/
def checkShiftV (p comp : Nat) : Nat → Bool
  | 0 => true
  | v + 1 =>
    let len := 17 - v
    let mask := (1 <<< len) - 1
    decide ((p >>> v) ≤ (comp &&& mask)) && checkShiftV p comp v

/-- Necessary condition for `p < 2^17` to be the top 17 MSB-first bits of a minimal rotation. -/
def canBeMinimal17 (p : Nat) : Bool :=
  decide (p < 65536) && checkShiftU p 16 && checkShiftV p (131071 ^^^ p) 17

theorem canBeMinimal17_lt_65536 {p : Nat} (h : canBeMinimal17 p = true) : p < 65536 := by
  unfold canBeMinimal17 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

/-- Range predicate certifying every minimal-rotation 17-bit prefix in `[lo, lo + cnt)`. -/
def RangeOK (fuel lo cnt : Nat) : Prop :=
  ∀ p, lo ≤ p → p < lo + cnt → canBeMinimal17 p = true → checkPrefix17 p fuel = true

/-- Decides that `ls` is the exact sorted list of `p ∈ [lo, lo + cnt)` with `canBeMinimal17 p = true`. -/
def allFilteredInRange : Nat → Nat → List Nat → Bool
  | _, 0, _ => true
  | lo, cnt + 1, ls =>
    if canBeMinimal17 lo then
      match ls with
      | [] => false
      | h :: t => (h == lo) && allFilteredInRange (lo + 1) cnt t
    else
      allFilteredInRange (lo + 1) cnt ls

theorem rangeOK_of_filtered {fuel : Nat} :
    ∀ (lo cnt : Nat) (ls : List Nat),
      allFilteredInRange lo cnt ls = true →
      (∀ p, p ∈ ls → checkPrefix17 p fuel = true) →
      RangeOK fuel lo cnt
  | _, 0, _, _, _ => fun _ hlo hhi _ => by omega
  | lo, cnt + 1, ls, hfilt, hmem => by
    intro p hlo hhi hmin
    unfold allFilteredInRange at hfilt
    cases hlo_min : canBeMinimal17 lo
    · rw [hlo_min] at hfilt
      simp only [Bool.false_eq_true, ↓reduceIte] at hfilt
      have hne : p ≠ lo := fun heq => by rw [heq, hlo_min] at hmin; exact Bool.noConfusion hmin
      exact rangeOK_of_filtered (lo + 1) cnt ls hfilt hmem p (by omega) (by omega) hmin
    · rw [hlo_min] at hfilt
      simp only [↓reduceIte] at hfilt
      cases ls with
      | nil => exact Bool.noConfusion hfilt
      | cons h t =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hfilt
        by_cases heq : p = lo
        · subst heq; rw [← hfilt.1]; exact hmem h (List.Mem.head t)
        · exact rangeOK_of_filtered (lo + 1) cnt t hfilt.2
            (fun q hq => hmem q (List.Mem.tail h hq)) p (by omega) (by omega) hmin

theorem rangeOK_append {fuel lo a b : Nat}
    (h1 : RangeOK fuel lo a) (h2 : RangeOK fuel (lo + a) b) :
    RangeOK fuel lo (a + b) := fun p hlo hhi hmin => by
  rcases Nat.lt_or_ge p (lo + a) with h | h
  · exact h1 p hlo h hmin
  · exact h2 p h (by omega) hmin

theorem forall_mem_nil {P : Nat → Prop} : ∀ p, p ∈ ([] : List Nat) → P p :=
  fun _ h => nomatch h

theorem forall_mem_cons {P : Nat → Prop} {x : Nat} {xs : List Nat}
    (hx : P x) (hxs : ∀ p, p ∈ xs → P p) : ∀ p, p ∈ x :: xs → P p := by
  intro p hp
  cases hp with
  | head => exact hx
  | tail _ hmem => exact hxs p hmem

end Ruliology.CellularAutomata.Rule30Certificates.DoublingLanesE5
