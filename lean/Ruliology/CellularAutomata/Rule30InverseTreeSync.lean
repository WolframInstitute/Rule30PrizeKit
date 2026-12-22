module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30AlternatingPreimageSync

/-!
# Universal Multi-Step Inverse-Tree Synchronization and Subadditivity for Rule 30

In `Rule30AlternatingPreimageSync`, reading a Rule 30 row westward from any site `-d` determines the
preceding row via the 4-state carry recurrence `carry (a, b) bit = (b, bit ^^ (a || b))` on
`west x t d = evol x t (-d)`. Because the two black-head states `(false, true)` and `(true, true)`
transition identically on every input bit, the 4-state carry quotients onto a 3-state minimal Mealy
transducer `invStep` on `{0, 1, 2}` (`0 = (false, false)`, `1 = (true, false)`, `2 = (_, true)`).
Composing `k` layers of `invStep` (`runStack`) reconstructs `west x t` directly from `west x (t + k)`
across `k` generations simultaneously.

## Relation to existing catalog modules

- `Rule30AlternatingPreimageSync` defines `west`, `carry`, `scan`, and proves `rewind`, showing an
  alternating band at generation `age + T` rewinds to an alternating band at generation `age` with a
  westward shift of `4 * T` cells (`lo + 4 * T ≤ m`).
- `Rule30IntegerFormImage` (`stripe_sync_all_t`, `omni_trace_of_stripe`) proves universal all-`t`
  synchronization of all 4 full carry states of the integer-form inverse stack via the `4t`-bit word
  `(01)^(2t)`.
- `Rule30PreimageResetLanguage` characterizes the exact 1-layer synchronizing language of the 4-state
  carry (`0 1^(3k+1) 0 b`), `Rule30SynchronizingCarrier` gives a reusable periodic-carrier criterion
  for finite inverse histories from per-phase synchronizing cycles, `Rule30InverseCascade` proves
  finite inverse-stack heights close under recurrent synchronizing segments without quantitative
  word-length bounds, and `Rule30ChiralVacuumDuality` uses the same 4-state inverse recurrence in a
  one-sided vacuum frame.

This module passes to the 3-state minimal Mealy quotient `invStep` (directly bridged to
`Rule30AlternatingPreimageSync.carry` and `west`), constructs its exact forward right-inverse
`fwdStack`, and proves:

1. **General subadditivity (`sync_subadditive`):** if `w₁` synchronizes `k₁` layers and `w₂`
   synchronizes `k₂` layers, then `w₁ ++ fwdStack t₁ w₂` synchronizes `k₁ + k₂` layers in length
   `|w₁| + |w₂|`, i.e. `c(k₁ + k₂) ≤ c(k₁) + c(k₂)` for all `k₁, k₂ : Nat`.
2. **All-`k` alternating bound `c(k) ≤ 3k` (`all_k_alternating_sync_bound`,
   `physical_all_k_alternating_preimage_agree`):** for every `k : Nat`, the length-`3k` word
   `altWord (3 * k) false` collapses all `3^k` quotient states of the `k`-layer stack to
   `targetStack k`. Synchronizing the 3-state quotient is strictly weaker than synchronizing all 4
   full carries as in `Rule30IntegerFormImage.stripe_sync_all_t` (`4t` bits), yet already suffices
   for physical preimage agreement, transferring arbitrary (not only alternating) continuations
   across `k` generations at westward shift `4k`.
3. **Asymptotic sub-`3k` rate `19/7` for all `k` (`all_k_19_7_sync`, `all_k_rate_19_7_bound`,
   `physical_19_7_preimage_agree`):** combining `sync_subadditive` with the verified depth-7
   length-19 synchronizing word `w19 = 0100101010110000011` (`w19_isSyncWord`, all `3^7 = 2,187`
   states checked via a `Trit` layer tree) constructs, for every `q, r : Nat`, an explicit word
   `sub3kWord q r` of length `19 * q + 3 * r` synchronizing all `3^(7 * q + r)` states of the
   `(7 * q + r)`-layer stack (`7 * w.length ≤ 19 * k + 12`, `w.length + 2 * (k / 7) = 3 * k`). On
   physical Rule 30 orbits, any two evolutions sharing `sub3kWord q r` at generation `t₀ + 7q + r`
   and agreeing on the next `m` cells agree identically at generation `t₀` starting at west shift
   `26 * q + 4 * r` (slope `26/7 < 4`), strictly improving the `4k = 28q + 4r` shift of
   `physical_all_k_alternating_preimage_agree` for every `q ≥ 1`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30InverseTreeSync
open Ruliology.CellularAutomata Rule30Realization
open Ruliology.CellularAutomata.Rule30AlternatingPreimageSync (west carry inverse)

-- ============================================================================
-- Part 1: 3-State Minimal Mealy Quotient of `carry` and Physical Bridge
-- ============================================================================

/-- 3-state minimal Mealy quotient of `Rule30AlternatingPreimageSync.carry`:
    `0 = (false, false)`, `1 = (true, false)`, `2 = (_, true)`. -/
def quotState (a b : Bool) : Nat :=
  if b then 2 else if a then 1 else 0

/-- Single-layer 3-state Rule 30 inverse transducer step `(state, imageBit) ↦ (preimageBit, nextState)`. -/
def invStep (s : Nat) (d : Bool) : Bool × Nat :=
  match s, d with
  | 0, false => (false, 0) | 0, true => (true, 2)
  | 1, false => (true, 2)  | 1, true => (false, 0)
  | 2, false => (true, 2)  | 2, true => (false, 1)
  | _, _ => (false, 0)

/-- Run one 3-state inverse transducer layer across a westward input word. -/
def runLayer (s : Nat) : List Bool → List Bool × Nat
  | [] => ([], s)
  | d :: ds =>
    let (u, s') := invStep s d
    let (us, sf) := runLayer s' ds
    (u :: us, sf)

/-- Compose `k` inverse transducer layers from generation `t + k` down to generation `t`. -/
def runStack : List Nat → List Bool → List Bool × List Nat
  | [], w => (w, [])
  | s :: rest, w =>
    let (w', sf) := runLayer s w
    let (wOut, restF) := runStack rest w'
    (wOut, sf :: restF)

/-- Westward length-`n` window of row `t` starting at west depth `d` (`west x t (d + i)`). -/
def westWindow (x : Int → Bool) (t : Nat) (d : Int) (n : Nat) : List Bool :=
  (List.range n).map fun (i : Nat) => west x t (d + (i : Int))

/-- Physical `k`-layer quotient state vector for rewinding from generation `t + k` to `t` at west depth `d`. -/
def stackState (x : Int → Bool) (t : Nat) : Nat → Int → List Nat
  | 0, _ => []
  | k + 1, d =>
    quotState (west x (t + k) (d - 1)) (west x (t + k) d) :: stackState x t k (d + 1)

private theorem quotState_lt (a b : Bool) : quotState a b < 3 := by
  cases a <;> cases b <;> decide

private theorem stackState_length (x : Int → Bool) (t k : Nat) (d : Int) :
    (stackState x t k d).length = k := by
  induction k generalizing d with
  | zero => rfl
  | succ m ih => simp [stackState, ih]

private theorem stackState_valid (x : Int → Bool) (t k : Nat) (d : Int) :
    ∀ s ∈ stackState x t k d, s < 3 := by
  induction k generalizing d with
  | zero => intro s hs; cases hs
  | succ m ih =>
    intro s hs
    simp only [stackState, List.mem_cons] at hs
    rcases hs with rfl | hmem
    · exact quotState_lt _ _
    · exact ih (d + 1) s hmem

/-- Exact Myhill-Nerode quotient bridge: `invStep` on `quotState` factors `Rule30AlternatingPreimageSync.carry`. -/
theorem invStep_carry (v : Bool × Bool) (d : Bool) :
    invStep (quotState v.1 v.2) d = ((carry v d).2, quotState (carry v d).1 (carry v d).2) := by
  rcases v with ⟨a, b⟩
  cases a <;> cases b <;> cases d <;> rfl

/-- Exact single-cell physical bridge: `invStep` on `quotState` recovers `west x t (d + 1)`
    and advances the quotient state on any Rule 30 evolution `evol x`. -/
theorem invStep_physical (x : Int → Bool) (t : Nat) (d : Int) :
    invStep (quotState (west x t (d - 1)) (west x t d)) (west x (t + 1) d) =
      (west x t (d + 1), quotState (west x t d) (west x t (d + 1))) := by
  have hcarry : carry (west x t (d - 1), west x t d) (west x (t + 1) d) =
      (west x t d, west x t (d + 1)) := by
    unfold carry
    rw [Bool.or_comm (west x t (d - 1)) (west x t d), ← inverse x t d]
  have hq := invStep_carry (west x t (d - 1), west x t d) (west x (t + 1) d)
  rw [hcarry] at hq
  exact hq

private theorem westWindow_succ (x : Int → Bool) (t : Nat) (d : Int) (n : Nat) :
    westWindow x t d (n + 1) = west x t d :: westWindow x t (d + 1) n := by
  unfold westWindow
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · congr 1; omega
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    congr 1
    omega

/-- Exact single-layer physical bridge: `runLayer` maps a length-`n` westward window of row `t + 1`
    to the shifted westward window of row `t` and advances the quotient state by `n` sites. -/
theorem runLayer_physical (x : Int → Bool) (t : Nat) (d : Int) (n : Nat) :
    runLayer (quotState (west x t (d - 1)) (west x t d)) (westWindow x (t + 1) d n) =
      (westWindow x t (d + 1) n,
       quotState (west x t (d + (n : Int) - 1)) (west x t (d + (n : Int)))) := by
  induction n generalizing d with
  | zero =>
    simp [westWindow, runLayer]
  | succ m ih =>
    rw [westWindow_succ, runLayer, invStep_physical]
    dsimp only
    have hnext := ih (d + 1)
    rw [show d + 1 - 1 = d by omega] at hnext
    rw [hnext]
    apply Prod.ext
    · rw [westWindow_succ]
    · have h1 : d + 1 + (m : Int) - 1 = d + ((m + 1 : Nat) : Int) - 1 := by omega
      have h2 : d + 1 + (m : Int) = d + ((m + 1 : Nat) : Int) := by omega
      rw [h1, h2]

/-- Exact `k`-layer physical bridge: `runStack` on `stackState x t k d` maps the length-`n` westward
    window of generation `t + k` to the `k`-shifted westward window of generation `t` and advances
    every layer's quotient state by `n` sites. -/
theorem runStack_physical (x : Int → Bool) (t k : Nat) (d : Int) (n : Nat) :
    runStack (stackState x t k d) (westWindow x (t + k) d n) =
      (westWindow x t (d + (k : Int)) n, stackState x t k (d + (n : Int))) := by
  induction k generalizing d with
  | zero =>
    simp [stackState, runStack]
  | succ m ih =>
    simp only [stackState, runStack]
    have hlay := runLayer_physical x (t + m) d n
    rw [show t + m + 1 = t + (m + 1) by omega] at hlay
    rw [hlay]
    dsimp only
    have htail := ih (d + 1)
    rw [htail]
    apply Prod.ext
    · have h1 : d + 1 + (m : Int) = d + ((m + 1 : Nat) : Int) := by omega
      rw [h1]
    · have h2 : d + 1 + (n : Int) = d + (n : Int) + 1 := by omega
      rw [h2]

-- ============================================================================
-- Part 2: Forward Right-Inverse `fwdStack` and Universal Subadditivity
-- ============================================================================

/-- Forward Rule 30 single-step right-inverse of `invStep s`: given state `s < 3` and desired
    preimage bit `u`, emits the unique image bit `d` and next state `s'` such that
    `invStep s d = (u, s')`. -/
def fwdStep (s : Nat) (u : Bool) : Bool × Nat :=
  match s, u with
  | 0, false => (false, 0) | 0, true => (true, 2)
  | 1, false => (true, 0)  | 1, true => (false, 2)
  | 2, false => (true, 1)  | 2, true => (false, 2)
  | _, _ => (false, 0)

/-- Single-layer constructive right-inverse of `runLayer s`. -/
def fwdLayer (s : Nat) : List Bool → List Bool
  | [] => []
  | u :: us =>
    let (d, s') := fwdStep s u
    d :: fwdLayer s' us

/-- `k`-layer constructive right-inverse of `runStack st`: computes the unique length-`|u|` word `w`
    such that running `runStack st w` emits `u`. -/
def fwdStack : List Nat → List Bool → List Bool
  | [], u => u
  | s :: rest, u => fwdLayer s (fwdStack rest u)

private theorem invStep_fwdStep (s : Nat) (hs : s < 3) (u : Bool) :
    invStep s (fwdStep s u).1 = (u, (fwdStep s u).2) ∧ (fwdStep s u).2 < 3 := by
  match s, hs, u with
  | 0, _, false => exact ⟨rfl, by decide⟩
  | 0, _, true  => exact ⟨rfl, by decide⟩
  | 1, _, false => exact ⟨rfl, by decide⟩
  | 1, _, true  => exact ⟨rfl, by decide⟩
  | 2, _, false => exact ⟨rfl, by decide⟩
  | 2, _, true  => exact ⟨rfl, by decide⟩
  | _ + 3, h, _ => omega

private theorem runLayer_fwdLayer (s : Nat) (hs : s < 3) (u : List Bool) :
    (runLayer s (fwdLayer s u)).1 = u ∧ (fwdLayer s u).length = u.length := by
  induction u generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    have hstep := invStep_fwdStep s hs b
    have hrec := ih (fwdStep s b).2 hstep.2
    simp only [fwdLayer, runLayer, List.length_cons]
    rw [hstep.1]
    exact ⟨congrArg (List.cons b) hrec.1, congrArg Nat.succ hrec.2⟩

/-- Exact right-inverse property of `fwdStack`: for every valid state stack `st` and target output
    word `u`, `fwdStack st u` has length `u.length` and drives `runStack st` to emit `u`. -/
theorem runStack_fwdStack (st : List Nat) (hvalid : ∀ s ∈ st, s < 3) (u : List Bool) :
    (runStack st (fwdStack st u)).1 = u ∧ (fwdStack st u).length = u.length := by
  induction st generalizing u with
  | nil => exact ⟨rfl, rfl⟩
  | cons s rest ih =>
    have hs : s < 3 := hvalid s List.mem_cons_self
    have hrest : ∀ x ∈ rest, x < 3 := fun x hx => hvalid x (List.mem_cons_of_mem s hx)
    have h1 := ih hrest u
    have h2 := runLayer_fwdLayer s hs (fwdStack rest u)
    simp only [fwdStack, runStack]
    rw [h2.1]
    exact ⟨h1.1, h2.2.trans h1.2⟩

private theorem invStep_valid (s : Nat) (hs : s < 3) (d : Bool) : (invStep s d).2 < 3 := by
  match s, hs, d with
  | 0, _, false => decide | 0, _, true => decide
  | 1, _, false => decide | 1, _, true => decide
  | 2, _, false => decide | 2, _, true => decide
  | _ + 3, h, _ => omega

private theorem runLayer_valid (s : Nat) (hs : s < 3) (w : List Bool) : (runLayer s w).2 < 3 := by
  induction w generalizing s with
  | nil => exact hs
  | cons d ds ih =>
    simp only [runLayer]
    exact ih (invStep s d).2 (invStep_valid s hs d)

private theorem runLayer_append (s : Nat) (w1 w2 : List Bool) :
    runLayer s (w1 ++ w2) =
      let (u1, s1) := runLayer s w1
      let (u2, s2) := runLayer s1 w2
      (u1 ++ u2, s2) := by
  induction w1 generalizing s with
  | nil => simp [runLayer]
  | cons d ds ih =>
    simp only [List.cons_append, runLayer]
    rw [ih (invStep s d).2]

private theorem runStack_valid (st : List Nat) (hvalid : ∀ s ∈ st, s < 3) (w : List Bool) :
    ∀ s ∈ (runStack st w).2, s < 3 := by
  induction st generalizing w with
  | nil => intro s hs; cases hs
  | cons s rest ih =>
    have hs : s < 3 := hvalid s List.mem_cons_self
    have hrest : ∀ x ∈ rest, x < 3 := fun x hx => hvalid x (List.mem_cons_of_mem s hx)
    simp only [runStack, List.mem_cons]
    intro x hx
    rcases hx with rfl | hmem
    · exact runLayer_valid s hs w
    · exact ih hrest (runLayer s w).1 x hmem

private theorem runStack_length (st : List Nat) (w : List Bool) :
    (runStack st w).2.length = st.length := by
  induction st generalizing w with
  | nil => rfl
  | cons s rest ih =>
    simp only [runStack, List.length_cons]
    rw [ih]

private theorem runStack_append_word (st : List Nat) (w1 w2 : List Bool) :
    runStack st (w1 ++ w2) =
      let (u1, st1) := runStack st w1
      let (u2, st2) := runStack st1 w2
      (u1 ++ u2, st2) := by
  induction st generalizing w1 w2 with
  | nil => simp [runStack]
  | cons s rest ih =>
    simp only [runStack]
    rw [runLayer_append s w1 w2]
    dsimp only
    rw [ih (runLayer s w1).1 (runLayer (runLayer s w1).2 w2).1]

private theorem runStack_append_stack (st1 st2 : List Nat) (w : List Bool) :
    runStack (st1 ++ st2) w =
      let (w1, f1) := runStack st1 w
      let (w2, f2) := runStack st2 w1
      (w2, f1 ++ f2) := by
  induction st1 generalizing w with
  | nil => simp [runStack]
  | cons s rest ih =>
    simp only [List.cons_append, runStack]
    rw [ih (runLayer s w).1]

/-- `w` universally synchronizes all `3^k` valid initial states of the `k`-layer stack to `t`. -/
def IsSyncWord (k : Nat) (w : List Bool) (t : List Nat) : Prop :=
  t.length = k ∧ (∀ s ∈ t, s < 3) ∧
  ∀ st : List Nat, st.length = k → (∀ s ∈ st, s < 3) → (runStack st w).2 = t

/-- Prefix invariance: prepending any word `p` to a synchronizing word `w` still synchronizes
    every `k`-layer state to the same target `t`. -/
theorem isSyncWord_append_prefix {k : Nat} {w : List Bool} {t : List Nat}
    (h : IsSyncWord k w t) (p : List Bool) :
    IsSyncWord k (p ++ w) t := by
  rcases h with ⟨htlen, htval, hsync⟩
  refine ⟨htlen, htval, ?_⟩
  intro st hlen hval
  rw [runStack_append_word]
  exact hsync (runStack st p).2 ((runStack_length st p).trans hlen) (runStack_valid st hval p)

/-- **Universal Subadditivity (`c(k₁ + k₂) ≤ c(k₁) + c(k₂)`):**
    if `w₁` synchronizes `k₁` layers to `t₁` and `w₂` synchronizes `k₂` layers to `t₂`,
    then `w₁ ++ fwdStack t₁ w₂` (of length `w₁.length + w₂.length`) synchronizes all
    `3^(k₁ + k₂)` states of the `(k₁ + k₂)`-layer inverse stack. -/
theorem sync_subadditive {k1 k2 : Nat} {w1 w2 : List Bool} {t1 t2 : List Nat}
    (h1 : IsSyncWord k1 w1 t1) (h2 : IsSyncWord k2 w2 t2) :
    IsSyncWord (k1 + k2) (w1 ++ fwdStack t1 w2) ((runStack t1 (fwdStack t1 w2)).2 ++ t2) ∧
    (w1 ++ fwdStack t1 w2).length = w1.length + w2.length := by
  rcases h1 with ⟨ht1len, ht1val, hsync1⟩
  rcases h2 with ⟨ht2len, ht2val, hsync2⟩
  have hfwd := runStack_fwdStack t1 ht1val w2
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · rw [List.length_append, runStack_length, ht1len, ht2len]
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hxa | hxb
      · exact runStack_valid t1 ht1val (fwdStack t1 w2) x hxa
      · exact ht2val x hxb
    · intro st hlen hval
      have hsplit : st = st.take k1 ++ st.drop k1 := (List.take_append_drop k1 st).symm
      have hlen1 : (st.take k1).length = k1 := by rw [List.length_take]; omega
      have hlen2 : (st.drop k1).length = k2 := by rw [List.length_drop]; omega
      have hval1 : ∀ x ∈ st.take k1, x < 3 := fun x hx => hval x (List.mem_of_mem_take hx)
      have hval2 : ∀ x ∈ st.drop k1, x < 3 := fun x hx => hval x (List.mem_of_mem_drop hx)
      rw [hsplit, runStack_append_word]
      dsimp only
      rw [runStack_append_stack (st.take k1) (st.drop k1) w1]
      dsimp only
      have hf1 : (runStack (st.take k1) w1).2 = t1 := hsync1 (st.take k1) hlen1 hval1
      rw [hf1]
      let st2' := (runStack (st.drop k1) (runStack (st.take k1) w1).1).2
      have hst2'_len : st2'.length = k2 :=
        (runStack_length (st.drop k1) (runStack (st.take k1) w1).1).trans hlen2
      have hst2'_val : ∀ x ∈ st2', x < 3 :=
        runStack_valid (st.drop k1) hval2 (runStack (st.take k1) w1).1
      rw [runStack_append_stack t1 st2' (fwdStack t1 w2)]
      dsimp only
      rw [hfwd.1, hsync2 st2' hst2'_len hst2'_val]
  · rw [List.length_append, hfwd.2]

/-- General physical preimage agreement from any synchronizing word `w`:
    if `IsSyncWord k w t` and two Rule 30 evolutions `x, y` both exhibit `w` at generation `t₀ + k`
    on `[d, d + |w|)` and agree on the next `r` cells `[d + |w|, d + |w| + r)`, then their
    `k`-step-earlier rows `west x t₀` and `west y t₀` agree identically on
    `[d + |w| + k, d + |w| + k + r)`. -/
theorem physical_preimage_agree_of_sync {k : Nat} {w : List Bool} {t : List Nat}
    (hsync : IsSyncWord k w t) (x y : Int → Bool) (t0 r : Nat) (d : Int)
    (hx : westWindow x (t0 + k) d w.length = w)
    (hy : westWindow y (t0 + k) d w.length = w)
    (hagree : westWindow x (t0 + k) (d + (w.length : Int)) r =
              westWindow y (t0 + k) (d + (w.length : Int)) r) :
    westWindow x t0 (d + ((w.length + k : Nat) : Int)) r =
      westWindow y t0 (d + ((w.length + k : Nat) : Int)) r := by
  have hsx : stackState x t0 k (d + (w.length : Int)) = t := by
    have h := congrArg Prod.snd (runStack_physical x t0 k d w.length)
    rw [hx] at h
    exact h.symm.trans (hsync.2.2 (stackState x t0 k d) (stackState_length x t0 k d)
      (stackState_valid x t0 k d))
  have hsy : stackState y t0 k (d + (w.length : Int)) = t := by
    have h := congrArg Prod.snd (runStack_physical y t0 k d w.length)
    rw [hy] at h
    exact h.symm.trans (hsync.2.2 (stackState y t0 k d) (stackState_length y t0 k d)
      (stackState_valid y t0 k d))
  have hshift : d + (w.length : Int) + (k : Int) = d + ((w.length + k : Nat) : Int) := by omega
  have hpx : (runStack (stackState x t0 k (d + (w.length : Int)))
      (westWindow x (t0 + k) (d + (w.length : Int)) r)).1 =
      westWindow x t0 (d + ((w.length + k : Nat) : Int)) r := by
    have h := congrArg Prod.fst (runStack_physical x t0 k (d + (w.length : Int)) r)
    rw [hshift] at h
    exact h
  have hpy : (runStack (stackState y t0 k (d + (w.length : Int)))
      (westWindow y (t0 + k) (d + (w.length : Int)) r)).1 =
      westWindow y t0 (d + ((w.length + k : Nat) : Int)) r := by
    have h := congrArg Prod.fst (runStack_physical y t0 k (d + (w.length : Int)) r)
    rw [hshift] at h
    exact h
  rw [← hpx, ← hpy, hsx, hsy, hagree]

-- ============================================================================
-- Part 3: Universal All-k Alternating Synchronization (c(k) ≤ 3k)
-- ============================================================================

/-- Alternating binary word of length `n` starting with `b`. -/
def altWord : Nat → Bool → List Bool
  | 0, _ => []
  | n + 1, b => b :: altWord n (!b)

/-- Target state of layer `k` after synchronizing with `altWord (3 * k) false`. -/
def targetState (k : Nat) : Nat := if k % 2 = 0 then 2 else 1

/-- Unique final state vector of the `k`-layer stack after `altWord (3 * k) false`. -/
def targetStack : Nat → List Nat
  | 0 => []
  | k + 1 => targetState k :: targetStack k

private theorem altWord_length (n : Nat) (b : Bool) : (altWord n b).length = n := by
  induction n generalizing b with
  | zero => rfl
  | succ m ih => simp [altWord, ih]

private theorem targetStack_length (k : Nat) : (targetStack k).length = k := by
  induction k with
  | zero => rfl
  | succ m ih => simp [targetStack, ih]

private theorem targetStack_valid (k : Nat) : ∀ s ∈ targetStack k, s < 3 := by
  induction k with
  | zero => intro s hs; cases hs
  | succ m ih =>
    intro s hs
    simp only [targetStack, List.mem_cons] at hs
    rcases hs with rfl | hmem
    · unfold targetState; split <;> decide
    · exact ih s hmem

private theorem altWord_add (a b : Nat) (c : Bool) :
    altWord (a + b) c = altWord a c ++ altWord b (if a % 2 = 0 then c else !c) := by
  induction a generalizing c with
  | zero => simp [altWord]
  | succ m ih =>
    rw [Nat.succ_add, altWord, altWord, List.cons_append, ih (!c)]
    congr 2
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      simp [hm, hm1]
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp [hm, hm1]

private theorem runLayer_010 (s : Nat) (hs : s < 3) :
    (runLayer s [false, true, false]).2 = 2 := by
  match s, hs with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | _ + 3, h => omega

private theorem runLayer_2_alt (m : Nat) :
    runLayer 2 (altWord m true) = (altWord m false, targetState m) ∧
    runLayer 1 (altWord m false) = (altWord m true, targetState (m + 1)) := by
  induction m with
  | zero => simp [altWord, runLayer, targetState]
  | succ n ih =>
    constructor
    · simp only [altWord, Bool.not_true, Bool.not_false, runLayer, invStep, ih.2]
    · simp only [altWord, Bool.not_false, runLayer, invStep, ih.1]
      congr 1
      unfold targetState
      have : (n + 1 + 1) % 2 = n % 2 := by omega
      rw [this]

private theorem runLayer_suffix_alt (s m : Nat) (hs : s < 3) :
    (runLayer s (altWord (3 + m) false)).1.drop 3 = altWord m false ∧
    (runLayer s (altWord (3 + m) false)).2 = targetState m := by
  have hsplit : altWord (3 + m) false = [false, true, false] ++ altWord m true := by
    rw [altWord_add 3 m false]; rfl
  rw [hsplit, runLayer_append]
  have h3 := runLayer_010 s hs
  have hlen : (runLayer s [false, true, false]).1.length = 3 := by
    match s, hs with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | _ + 3, h => omega
  dsimp only
  rw [h3, (runLayer_2_alt m).1]
  refine ⟨?_, rfl⟩
  rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]

private theorem runLayer_any_prefix (s : Nat) (p w : List Bool) :
    ∃ s1, (runLayer s (p ++ w)).1.drop p.length = (runLayer s1 w).1 ∧
          (runLayer s (p ++ w)).2 = (runLayer s1 w).2 ∧
          (s < 3 → s1 < 3) := by
  induction p generalizing s with
  | nil => exact ⟨s, by simp, rfl, id⟩
  | cons d ds ih =>
    simp only [List.cons_append, List.length_cons, runLayer]
    obtain ⟨s1, h1, h2, h3⟩ := ih (invStep s d).2
    refine ⟨s1, ?_, h2, fun hs => h3 (invStep_valid s hs d)⟩
    simpa [List.drop_succ_cons] using h1

/-- **Universal All-`k` Alternating Synchronization Bound (`c(k) ≤ 3k`):**
    for every `k : Nat`, every prefix `p`, and every valid `k`-layer stack `st`,
    `p ++ altWord (3 * k) false` collapses all `3^k` initial states to `targetStack k`. -/
theorem all_k_alternating_sync_bound (k : Nat) :
    ∀ (st : List Nat) (p : List Bool),
      st.length = k → (∀ s ∈ st, s < 3) →
      (runStack st (p ++ altWord (3 * k) false)).2 = targetStack k := by
  induction k with
  | zero =>
    intro st p hlen _
    cases st with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro st p hlen hvalid
    cases st with
    | nil => simp at hlen
    | cons s rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hs : s < 3 := hvalid s List.mem_cons_self
      have hrest : ∀ x ∈ rest, x < 3 := fun x hx => hvalid x (List.mem_cons_of_mem s hx)
      simp only [runStack]
      obtain ⟨s1, hdrop1, hfin1, hs1_lt⟩ := runLayer_any_prefix s p (altWord (3 * (m + 1)) false)
      have hs1 : s1 < 3 := hs1_lt hs
      have h3m : 3 * (m + 1) = 3 + 3 * m := by omega
      have hlay := runLayer_suffix_alt s1 (3 * m) hs1
      rw [← h3m] at hlay
      have hsf : (runLayer s (p ++ altWord (3 * (m + 1)) false)).2 = targetState m := by
        rw [hfin1, hlay.2]
        unfold targetState
        have : (3 * m) % 2 = m % 2 := by omega
        rw [this]
      let w1 := (runLayer s (p ++ altWord (3 * (m + 1)) false)).1
      have hw1_drop : w1.drop (p.length + 3) = altWord (3 * m) false := by
        have : w1.drop (p.length + 3) = (w1.drop p.length).drop 3 := by rw [List.drop_drop, Nat.add_comm]
        rw [this, show w1.drop p.length = (runLayer s1 (altWord (3 * (m + 1)) false)).1 from hdrop1, hlay.1]
      have hw1_eq : w1 = w1.take (p.length + 3) ++ altWord (3 * m) false := by
        rw [← hw1_drop, List.take_append_drop]
      have htail : (runStack rest w1).2 = targetStack m := by
        rw [hw1_eq]
        exact ih rest (w1.take (p.length + 3)) hlen hrest
      show (runLayer s (p ++ altWord (3 * (m + 1)) false)).2 :: (runStack rest w1).2 =
        targetState m :: targetStack m
      rw [hsf, htail]

/-- `altWord (3 * k) false` is an `IsSyncWord` for `k` layers with target `targetStack k`. -/
theorem altWord_isSyncWord (k : Nat) :
    IsSyncWord k (altWord (3 * k) false) (targetStack k) :=
  ⟨targetStack_length k, targetStack_valid k, fun st hlen hval => by
    simpa using all_k_alternating_sync_bound k st [] hlen hval⟩

/-- Physical `k`-generation preimage agreement after a `3k`-cell alternating word:
    synchronizing the 3-state quotient in `3k` bits (a strictly weaker condition than full 4-state
    carry synchronization) suffices to transfer arbitrary length-`r` continuations across `k`
    generations with westward shift `4k`. -/
theorem physical_all_k_alternating_preimage_agree (x y : Int → Bool) (t0 k r : Nat) (d : Int)
    (hx : westWindow x (t0 + k) d (3 * k) = altWord (3 * k) false)
    (hy : westWindow y (t0 + k) d (3 * k) = altWord (3 * k) false)
    (hagree : westWindow x (t0 + k) (d + ((3 * k : Nat) : Int)) r =
              westWindow y (t0 + k) (d + ((3 * k : Nat) : Int)) r) :
    westWindow x t0 (d + ((4 * k : Nat) : Int)) r =
      westWindow y t0 (d + ((4 * k : Nat) : Int)) r := by
  have hlen : (altWord (3 * k) false).length = 3 * k := altWord_length (3 * k) false
  have h := physical_preimage_agree_of_sync (altWord_isSyncWord k) x y t0 r d
    (by rwa [hlen]) (by rwa [hlen]) (by rwa [hlen])
  rw [hlen, show 3 * k + k = 4 * k by omega] at h
  exact h

-- ============================================================================
-- Part 4: Constructive All-k Sub-3k Synchronization at Rate 19/7 (Slope 26/7 < 4)
-- ============================================================================

/-- Length-19 depth-7 universal synchronizing word `0100101010110000011`, beating `3 * 7 = 21`. -/
def w19 : List Bool :=
  [false, true, false, false, true, false, true, false, true, false,
   true, true, false, false, false, false, false, true, true]

private inductive Trit where
  | t0 | t1 | t2
  deriving DecidableEq

private def Trit.toNat : Trit → Nat
  | .t0 => 0
  | .t1 => 1
  | .t2 => 2

private def Trit.fromNat (n : Nat) : Trit :=
  match n % 3 with
  | 0 => .t0
  | 1 => .t1
  | _ => .t2

private theorem Trit.toNat_fromNat_lt (n : Nat) (hn : n < 3) : (Trit.fromNat n).toNat = n := by
  match n, hn with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | _ + 3, h => omega

private def invStepT : Trit → Bool → Bool × Trit
  | .t0, false => (false, .t0) | .t0, true => (true, .t2)
  | .t1, false => (true, .t2)  | .t1, true => (false, .t0)
  | .t2, false => (true, .t2)  | .t2, true => (false, .t1)

private theorem invStepT_toNat (t : Trit) (d : Bool) :
    invStep t.toNat d = ((invStepT t d).1, (invStepT t d).2.toNat) := by
  cases t <;> cases d <;> rfl

private def runLayerT (s : Trit) : List Bool → List Bool × Trit
  | [] => ([], s)
  | d :: ds =>
    let (u, s') := invStepT s d
    let (us, sf) := runLayerT s' ds
    (u :: us, sf)

private theorem runLayerT_toNat (s : Trit) (w : List Bool) :
    runLayer s.toNat w = ((runLayerT s w).1, (runLayerT s w).2.toNat) := by
  induction w generalizing s with
  | nil => rfl
  | cons d ds ih =>
    simp only [runLayer, runLayerT, invStepT_toNat, ih]

private def runStackT : List Trit → List Bool → List Bool × List Trit
  | [], w => (w, [])
  | s :: rest, w =>
    let (w', sf) := runLayerT s w
    let (wOut, restF) := runStackT rest w'
    (wOut, sf :: restF)

private theorem runStackT_toNat (st : List Trit) (w : List Bool) :
    runStack (st.map Trit.toNat) w = ((runStackT st w).1, (runStackT st w).2.map Trit.toNat) := by
  induction st generalizing w with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.map_cons, runStack, runStackT, runLayerT_toNat, ih]

private def allTrits : List Trit := [.t0, .t1, .t2]

private def w19TargetT : List Trit :=
  (runStackT [.t0, .t0, .t0, .t0, .t0, .t0, .t0] w19).2

/-- Target 7-layer state reached from every initial state after `w19`. -/
def w19Target : List Nat := (runStack [0, 0, 0, 0, 0, 0, 0] w19).2

private theorem w19Target_eq : w19Target = w19TargetT.map Trit.toNat := by
  have h := congrArg Prod.snd (runStackT_toNat [.t0, .t0, .t0, .t0, .t0, .t0, .t0] w19)
  simpa [w19Target, w19TargetT, Trit.toNat] using h

private def checkW19Trit : Bool :=
  allTrits.all fun q0 =>
    let (w1, f0) := runLayerT q0 w19
    allTrits.all fun q1 =>
      let (w2, f1) := runLayerT q1 w1
      allTrits.all fun q2 =>
        let (w3, f2) := runLayerT q2 w2
        allTrits.all fun q3 =>
          let (w4, f3) := runLayerT q3 w3
          allTrits.all fun q4 =>
            let (w5, f4) := runLayerT q4 w4
            allTrits.all fun q5 =>
              let (w6, f5) := runLayerT q5 w5
              allTrits.all fun q6 =>
                let (_, f6) := runLayerT q6 w6
                [f0, f1, f2, f3, f4, f5, f6] == w19TargetT

private theorem w19_trit_ok : checkW19Trit = true := by decide +kernel

private theorem mem_allTrits (t : Trit) : t ∈ allTrits := by
  cases t <;> decide

private theorem w19_runStackT_const (q0 q1 q2 q3 q4 q5 q6 : Trit) :
    (runStackT [q0, q1, q2, q3, q4, q5, q6] w19).2 = w19TargetT := by
  have h0 := List.all_eq_true.mp w19_trit_ok q0 (mem_allTrits q0)
  have h1 := List.all_eq_true.mp h0 q1 (mem_allTrits q1)
  have h2 := List.all_eq_true.mp h1 q2 (mem_allTrits q2)
  have h3 := List.all_eq_true.mp h2 q3 (mem_allTrits q3)
  have h4 := List.all_eq_true.mp h3 q4 (mem_allTrits q4)
  have h5 := List.all_eq_true.mp h4 q5 (mem_allTrits q5)
  have h6 := List.all_eq_true.mp h5 q6 (mem_allTrits q6)
  exact beq_iff_eq.mp h6

/-- Base depth-7 synchronizing certificate: the length-19 word `w19` synchronizes all `3^7 = 2,187`
    states of the 7-layer inverse stack to `w19Target`. -/
theorem w19_isSyncWord : IsSyncWord 7 w19 w19Target := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · intro s hs
    exact runStack_valid [0, 0, 0, 0, 0, 0, 0] (by intro x hx; simp at hx; omega) w19 s hs
  · intro st hlen hval
    match st, hlen with
    | [a0, a1, a2, a3, a4, a5, a6], _ =>
      have h0 : a0 < 3 := hval a0 (by simp)
      have h1 : a1 < 3 := hval a1 (by simp)
      have h2 : a2 < 3 := hval a2 (by simp)
      have h3 : a3 < 3 := hval a3 (by simp)
      have h4 : a4 < 3 := hval a4 (by simp)
      have h5 : a5 < 3 := hval a5 (by simp)
      have h6 : a6 < 3 := hval a6 (by simp)
      have hmap : [a0, a1, a2, a3, a4, a5, a6] =
          ([Trit.fromNat a0, Trit.fromNat a1, Trit.fromNat a2, Trit.fromNat a3,
            Trit.fromNat a4, Trit.fromNat a5, Trit.fromNat a6]).map Trit.toNat := by
        simp only [List.map_cons, List.map_nil,
          Trit.toNat_fromNat_lt a0 h0, Trit.toNat_fromNat_lt a1 h1,
          Trit.toNat_fromNat_lt a2 h2, Trit.toNat_fromNat_lt a3 h3,
          Trit.toNat_fromNat_lt a4 h4, Trit.toNat_fromNat_lt a5 h5,
          Trit.toNat_fromNat_lt a6 h6]
      rw [hmap, runStackT_toNat, w19_runStackT_const, w19Target_eq]

/-- Constructive pair `(word, target)` of length `19 * q + 3 * r` synchronizing all
    `3^(7 * q + r)` states of the `(7 * q + r)`-layer inverse stack. -/
def sub3kWordTarget : Nat → Nat → List Bool × List Nat
  | 0, r => (altWord (3 * r) false, targetStack r)
  | q + 1, r =>
    let (wPrev, tPrev) := sub3kWordTarget q r
    let wLift := fwdStack w19Target wPrev
    (w19 ++ wLift, (runStack w19Target wLift).2 ++ tPrev)

/-- Explicit length-`(19 * q + 3 * r)` synchronizing word for `7 * q + r` inverse layers. -/
def sub3kWord (q r : Nat) : List Bool := (sub3kWordTarget q r).1

/-- Unique final state vector reached by `sub3kWord q r` on `7 * q + r` inverse layers. -/
def sub3kTarget (q r : Nat) : List Nat := (sub3kWordTarget q r).2

/-- **Constructive All-`k` `19/7` Synchronization Theorem (`c(7q + r) ≤ 19q + 3r`):**
    for every `q, r : Nat`, the explicit word `sub3kWord q r` has length `19 * q + 3 * r` and
    universally synchronizes all `3^(7 * q + r)` states of the `(7 * q + r)`-layer stack. -/
theorem all_k_19_7_sync (q r : Nat) :
    IsSyncWord (7 * q + r) (sub3kWord q r) (sub3kTarget q r) ∧
    (sub3kWord q r).length = 19 * q + 3 * r := by
  induction q with
  | zero =>
    simpa [sub3kWord, sub3kTarget, sub3kWordTarget, altWord_length] using altWord_isSyncWord r
  | succ m ih =>
    have hsub := sync_subadditive w19_isSyncWord ih.1
    have hdepth : 7 + (7 * m + r) = 7 * (m + 1) + r := by omega
    have hlen19 : w19.length = 19 := rfl
    have hlen : (sub3kWord (m + 1) r).length = 19 * (m + 1) + 3 * r := by
      change (w19 ++ fwdStack w19Target (sub3kWord m r)).length = 19 * (m + 1) + 3 * r
      rw [hsub.2, hlen19, ih.2]
      omega
    refine ⟨?_, hlen⟩
    rw [← hdepth]
    exact hsub.1

/-- **Asymptotic `19/7` Linear Rate Bound for All `k : Nat`:**
    for every depth `k : Nat`, there exists a universal synchronizing word `w` for all `3^k` states
    with exact length `3 * k - 2 * (k / 7)` (hence `7 * w.length ≤ 19 * k + 12`, strictly beating
    `3 * k` for every `k ≥ 7` and achieving asymptotic rate `≤ 19/7 ≈ 2.7143`). -/
theorem all_k_rate_19_7_bound (k : Nat) :
    ∃ (w : List Bool) (t : List Nat),
      IsSyncWord k w t ∧ w.length + 2 * (k / 7) = 3 * k ∧ 7 * w.length ≤ 19 * k + 12 := by
  let q := k / 7
  let r := k % 7
  have hk : 7 * q + r = k := Nat.div_add_mod k 7
  have hr : r < 7 := Nat.mod_lt k (by decide)
  have h := all_k_19_7_sync q r
  refine ⟨sub3kWord q r, sub3kTarget q r, ?_, ?_, ?_⟩
  · rw [hk] at h
    exact h.1
  · rw [h.2]; omega
  · rw [h.2]; omega

/-- **Physical Sub-`4k` Spacetime Preimage-Agreement Theorem (Slope `26/7 < 4`):**
    for every `q, r, m : Nat` and any two Rule 30 evolutions `x, y : Int → Bool` that both exhibit
    `sub3kWord q r` (length `19q + 3r`) at generation `t₀ + 7q + r` and agree on the next `m` cells,
    their `(7q + r)`-step-earlier rows `west x t₀` and `west y t₀` agree identically on
    `[d + 26q + 4r, d + 26q + 4r + m)`. For every `q ≥ 1`, this strictly improves the `4k = 28q + 4r`
    westward shift of `physical_all_k_alternating_preimage_agree`. -/
theorem physical_19_7_preimage_agree (q r m : Nat) (x y : Int → Bool) (t0 : Nat) (d : Int)
    (hx : westWindow x (t0 + (7 * q + r)) d (19 * q + 3 * r) = sub3kWord q r)
    (hy : westWindow y (t0 + (7 * q + r)) d (19 * q + 3 * r) = sub3kWord q r)
    (hagree : westWindow x (t0 + (7 * q + r)) (d + ((19 * q + 3 * r : Nat) : Int)) m =
              westWindow y (t0 + (7 * q + r)) (d + ((19 * q + 3 * r : Nat) : Int)) m) :
    westWindow x t0 (d + ((26 * q + 4 * r : Nat) : Int)) m =
      westWindow y t0 (d + ((26 * q + 4 * r : Nat) : Int)) m := by
  have hall := all_k_19_7_sync q r
  have h := physical_preimage_agree_of_sync hall.1 x y t0 m d
    (by rwa [hall.2]) (by rwa [hall.2]) (by rwa [hall.2])
  rw [hall.2, show 19 * q + 3 * r + (7 * q + r) = 26 * q + 4 * r by omega] at h
  exact h

end Ruliology.CellularAutomata.Rule30InverseTreeSync
