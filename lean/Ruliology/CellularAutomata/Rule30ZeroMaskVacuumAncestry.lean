module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Complete No-11 Marked Vacuum Ancestry (36 Rows), Uniform Late `1 0^152` Exclusion, and Unconditional 9m-Tick Checkerboard Shield

This module formalizes the complete unrestricted-period marked `no11` vacuum ancestry tree
(36 periodic rows, max mortality 28, all periods dividing 24), its lift to arbitrary (infinite,
nonperiodic) right half-lines, the cycle-aligned 140-case local finite-width obstruction
(`1^151` after 28 `no11` ticks, uniform late `1 0^152` exclusion for `s ≥ T + 28`, and
`0 1 0^28` for `s ≥ T + 5`), exact shortest minimal forbidden head words (`0010000`, `01100000`,
`11001000`, `010101010`, `1^8 00`), local checkerboard-prefix obstructions (`010`, `1010`),
and the inductive `9 * m`-tick checkerboard shield extending `Rule30BlackRuns.nine_black`
(cf. `Rule30CheckerboardLock.pre_clean_right` for backward checkerboard rigidity).
Contributed by bair82 with ChatGPT and Gemini.
-/

set_option maxRecDepth 4096

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ZeroMaskVacuumAncestry

open Ruliology.CellularAutomata Rule30Jen Rule30Realization

abbrev Conf := Int → Bool

def step (c : Conf) (i : Int) : Bool :=
  rule (c (i - 1)) (c i) (c (i + 1))

theorem evol_zero (c : Conf) : evol c 0 = c := rfl

theorem evol_succ (c : Conf) (n : Nat) : evol c (n + 1) = step (evol c n) := rfl

theorem evol_add (c : Conf) (a b : Nat) : evol c (a + b) = evol (evol c a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change step (evol c (a + b)) = step (evol (evol c a) b)
    rw [ih]

theorem evol_step_comm (c : Conf) (n : Nat) : evol (step c) n = evol c (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step (evol (step c) n) = step (evol c (n + 1))
    rw [ih]

/-- Spatial shift by `d : Int`. -/
def shift (d : Int) (c : Conf) : Conf := fun i => c (i + d)

theorem step_shift (d : Int) (c : Conf) (i : Int) :
    step (shift d c) i = step c (i + d) := by
  unfold step rule shift
  have h1 : i - 1 + d = i + d - 1 := by omega
  have h2 : i + 1 + d = i + d + 1 := by omega
  rw [h1, h2]

theorem evol_shift (d : Int) (c : Conf) (n : Nat) :
    evol (shift d c) n = shift d (evol c n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    rw [evol_succ, evol_succ, ih, step_shift]
    rfl

/-- Local no-`11` center condition on `n` transitions starting from configuration `c`. -/
def No11For (c : Conf) (n : Nat) : Prop :=
  ∀ t, t < n → (evol c t 0 && evol c (t + 1) 0) = false

/-- All-time no-`11` condition from time `T` onward. -/
def No11From (c : Conf) (T : Nat) : Prop :=
  ∀ t, T ≤ t → (evol c t 0 && evol c (t + 1) 0) = false

theorem no11For_of_from {c : Conf} {T s n : Nat} (h : No11From c T) (hs : T ≤ s) :
    No11For (evol c s) n := by
  intro t _
  have h1 : evol (evol c s) t = evol c (s + t) := (evol_add c s t).symm
  have h2 : evol (evol c s) (t + 1) = evol c (s + t + 1) := by
    rw [← evol_add c s (t + 1)]
    rfl
  rw [h1, h2]
  exact h (s + t) (by omega)

/-! ### Helper Combinators for Fast Constructive Finite Verification -/

def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => allBelow f n && f n

theorem allBelow_sound {f : Nat → Bool} {n : Nat} (h : allBelow f n = true) :
    ∀ k, k < n → f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    unfold allBelow at h
    simp only [Bool.and_eq_true] at h
    intro k hk
    by_cases hlt : k < n
    · exact ih h.1 k hlt
    · have heq : k = n := by omega
      subst heq
      exact h.2

/-- Binary-tree universal quantifier over all `n`-bit natural numbers (`0 ≤ m < 2^n`). -/
def allBits (f : Nat → Bool) : Nat → Nat → Bool
  | 0, acc => f acc
  | n + 1, acc => allBits f n acc && allBits f n (acc + (1 <<< n))

theorem allBits_sound (f : Nat → Bool) :
    ∀ (n acc : Nat), allBits f n acc = true →
      ∀ m, m < 2 ^ n → f (acc + m) = true
  | 0, acc, h, m, hm => by
    have hm0 : m = 0 := by omega
    subst hm0
    simpa [allBits] using h
  | n + 1, acc, h, m, hm => by
    unfold allBits at h
    simp only [Bool.and_eq_true] at h
    have hpow : 1 <<< n = 2 ^ n := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
    by_cases hlt : m < 2 ^ n
    · exact allBits_sound f n acc h.1 m hlt
    · have hm' : m - 2 ^ n < 2 ^ n := by
        have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
          rw [Nat.pow_succ]; omega
        omega
      have hres := allBits_sound f n (acc + (1 <<< n)) h.2 (m - 2 ^ n) hm'
      have heq : acc + (1 <<< n) + (m - 2 ^ n) = acc + m := by
        rw [hpow]; omega
      rw [heq] at hres
      exact hres

/-- Pack `w` bits `c 0, c 1, ..., c (w - 1)` of a configuration into a `Nat` bitmask `< 2^w`. -/
def packRight (c : Conf) : Nat → Nat
  | 0 => 0
  | w + 1 => packRight c w + if c (w : Int) then 2 ^ w else 0

theorem packRight_lt (c : Conf) : ∀ w, packRight c w < 2 ^ w
  | 0 => by simp [packRight]
  | w + 1 => by
    unfold packRight
    have ih := packRight_lt c w
    have hpow : 2 ^ (w + 1) = 2 ^ w + 2 ^ w := by rw [Nat.pow_succ]; omega
    cases c (w : Int) <;> simp <;> omega

theorem testBit_packRight (c : Conf) :
    ∀ (w k : Nat), k < w → Nat.testBit (packRight c w) k = c (k : Int)
  | 0, _, hk => by omega
  | w + 1, k, hk => by
    unfold packRight
    have hlt := packRight_lt c w
    by_cases hkw : k < w
    · have ih := testBit_packRight c w k hkw
      cases hb : c (w : Int)
      · simp [ih]
      · simp only [↓reduceIte]
        rw [Nat.testBit_eq_decide_div_mod_eq] at ih
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : (packRight c w + 2 ^ w) / 2 ^ k = packRight c w / 2 ^ k + 2 ^ (w - k) := by
          have hpow : 2 ^ w = 2 ^ (w - k) * 2 ^ k := by
            rw [← Nat.pow_add]; congr 1; omega
          rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
        rw [hdiv]
        have heven : 2 ^ (w - k) % 2 = 0 := by
          have hwk : w - k = (w - k - 1) + 1 := by omega
          rw [hwk, Nat.pow_succ]
          omega
        have hmod : (packRight c w / 2 ^ k + 2 ^ (w - k)) % 2 = (packRight c w / 2 ^ k) % 2 := by
          omega
        rw [hmod]
        exact ih
    · have heq : k = w := by omega
      subst heq
      rw [Nat.testBit_eq_decide_div_mod_eq]
      cases hb : c (k : Int)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hd : packRight c k / 2 ^ k = 0 := Nat.div_eq_of_lt hlt
        rw [hd]; rfl
      · simp only [↓reduceIte]
        have hd : (packRight c k + 2 ^ k) / 2 ^ k = 1 := by
          have h1 : (packRight c k + 1 * 2 ^ k) / 2 ^ k = packRight c k / 2 ^ k + 1 :=
            Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)
          rw [Nat.one_mul] at h1
          rw [h1, Nat.div_eq_of_lt hlt]
        rw [hd]; rfl

theorem testBit_packRight_ge (c : Conf) :
    ∀ (w k : Nat), w ≤ k → Nat.testBit (packRight c w) k = false := by
  intro w k hwk
  have hlt : packRight c w < 2 ^ k := Nat.lt_of_lt_of_le (packRight_lt c w) (Nat.pow_le_pow_right (by decide) hwk)
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
  rfl

/-! ### Part I: Zero-Mask White-Head & Vacuum-Prefix Propagation -/

theorem zero_mask_white_head_forces_white_center (c : Conf)
    (hno11 : (c 0 && step c 0) = false) (hhead : c (-1) = false) :
    c 0 = false := by
  unfold step rule at hno11
  simp only [Int.zero_sub, hhead, Bool.false_xor] at hno11
  cases h0 : c 0 <;> simp [h0] at hno11 ⊢

theorem zero_head_step_shifts_zero_prefix (c : Conf) (k : Nat)
    (hhead : c (-1) = false)
    (h0 : ∀ (r : Nat), r < k + 1 → c (r : Int) = false)
    (hnext : step c (k : Int) = false) :
    c ((k + 1 : Nat) : Int) = false := by
  unfold step rule at hnext
  have hck : c (k : Int) = false := h0 k (by omega)
  have hprev : c ((k : Int) - 1) = false := by
    cases k with
    | zero => exact hhead
    | succ m =>
      have hm : ((m + 1 : Nat) : Int) - 1 = (m : Int) := by omega
      rw [hm]
      exact h0 m (by omega)
  have hnext_idx : (k : Int) + 1 = ((k + 1 : Nat) : Int) := by omega
  rw [hprev, hck, hnext_idx] at hnext
  simpa using hnext

/-- Under `no11` on `L` steps, `L` consecutive white head bits force `L` initial white cells
    on the center-inclusive right half `0, 1, ..., L - 1`. -/
theorem white_head_run_forces_right_zero_prefix :
    ∀ (L : Nat) (c : Conf),
      No11For c L →
      (∀ t, t < L → evol c t (-1) = false) →
      ∀ (r : Nat), r < L → c (r : Int) = false
  | 0, _, _, _, _, hr => by omega
  | L + 1, c, hno11, hhead, r, hr => by
    have hc0 : c 0 = false :=
      zero_mask_white_head_forces_white_center c (hno11 0 (by omega)) (hhead 0 (by omega))
    have hstep_pref : ∀ (j : Nat), j < L → step c (j : Int) = false := by
      have hno11' : No11For (step c) L := by
        intro t ht
        rw [evol_step_comm, evol_step_comm]
        exact hno11 (t + 1) (by omega)
      have hhead' : ∀ t, t < L → evol (step c) t (-1) = false := by
        intro t ht
        rw [evol_step_comm]
        exact hhead (t + 1) (by omega)
      exact white_head_run_forces_right_zero_prefix L (step c) hno11' hhead'
    suffices h : ∀ m, m < L + 1 → ∀ j, j ≤ m → c (j : Int) = false from
      h r hr r (Nat.le_refl r)
    intro m hm
    induction m with
    | zero =>
      intro j hj
      have : j = 0 := by omega
      subst this; exact hc0
    | succ m ih =>
      intro j hj
      by_cases hle : j ≤ m
      · exact ih (by omega) j hle
      · have hjeq : j = m + 1 := by omega
        subst hjeq
        exact zero_head_step_shifts_zero_prefix c m (hhead 0 (by omega))
          (fun u hu => ih (by omega) u (by omega))
          (hstep_pref m (by omega))

theorem all_white_head_forces_vacuum_right (c : Conf)
    (hno11 : No11From c 0)
    (hhead : ∀ t, evol c t (-1) = false) :
    ∀ (r : Nat), c (r : Int) = false := by
  intro r
  exact white_head_run_forces_right_zero_prefix (r + 1) c
    (fun t _ => hno11 t (Nat.zero_le t))
    (fun t _ => hhead t)
    r (by omega)

/-! ### Part II: The Exact 35 Nonzero Marked Periodic Rows & Sharp Local Obstructions -/

structure TreeNode where
  depth  : Nat
  period : Nat
  mask   : Nat
  req    : Nat
  wit00  : Option Nat
  wit01  : Option Nat
  wit10  : Option Nat
  wit11  : Option Nat
  deriving DecidableEq, Repr

/-- The 35 nonzero marked periodic rows of the complete `no11` vacuum ancestry tree
    (depth 1..28, periods in `{1, 3, 6, 12, 24}`), stored in `Rule30Prize` orientation
    where bit `k` of `mask` is cell `x(+k)` for `0 ≤ k < period`. -/
def nodes35 : Array TreeNode := #[
  ⟨ 1,  1,        1, 151, some  2, some  1, none,    none   ⟩, -- 0: (1,)
  ⟨ 2,  3,        2,  27, some  3, some  3, some  3, some  3⟩, -- 1: d=2, head=0
  ⟨ 2,  3,        4, 151, some  4, some  4, some  4, some  4⟩, -- 2: d=2, head=1
  ⟨ 3,  3,        6,  22, some  6, some  5, some  5, some  5⟩, -- 3
  ⟨ 3,  3,        5, 146, some  7, none,    none,    none   ⟩, -- 4
  ⟨ 4,  6,       20,  10, some 10, some 10, some 10, some 10⟩, -- 5
  ⟨ 4,  6,       34,  19, some  8, some  8, some  8, some  8⟩, -- 6
  ⟨ 4,  6,       40, 143, some  9, some  9, some  9, some  9⟩, -- 7
  ⟨ 5,  6,       46,  13, some 12, some 12, some 12, some 12⟩, -- 8
  ⟨ 5,  6,       43, 137, some 11, some 11, some 11, some 11⟩, -- 9
  ⟨ 5,  6,       53,   4, none,    none,    none,    none   ⟩, -- 10: leaf d=5
  ⟨ 6,  6,       26, 129, some 13, some 13, some 13, some 13⟩, -- 11
  ⟨ 6,  6,       41,   5, none,    none,    none,    none   ⟩, -- 12: leaf d=6
  ⟨ 7,  6,       49, 121, some 14, none,    none,    none   ⟩, -- 13
  ⟨ 8,  6,       32, 121, some 15, some 15, some 15, some 15⟩, -- 14
  ⟨ 9,  6,       47, 113, some 16, none,    none,    none   ⟩, -- 15
  ⟨10, 12,     2628, 112, some 17, some 17, some 17, some 17⟩, -- 16
  ⟨11, 12,     2781, 107, some 18, some 18, some 18, some 18⟩, -- 17
  ⟨12, 12,     2696, 101, some 19, some 19, some 19, some 19⟩, -- 18
  ⟨13, 12,     2747,  95, some 20, some 20, some 20, some 20⟩, -- 19
  ⟨14, 12,     1702,  91, some 21, some 21, some 21, some 21⟩, -- 20
  ⟨15, 12,      684,  83, some 22, some 22, some 22, some 22⟩, -- 21
  ⟨16, 12,      424,  79, some 23, some 23, some 23, some 23⟩, -- 22
  ⟨17, 12,     3867,  75, none,    some 24, some 24, some 24⟩, -- 23
  ⟨18, 24,  5181962,  72, some 25, some 25, some 25, some 25⟩, -- 24
  ⟨19, 24, 14251770,  66, some 26, some 26, some 26, some 26⟩, -- 25
  ⟨20, 24,  9129034,  56, some 27, some 27, some 27, some 27⟩, -- 26
  ⟨21, 24, 12204090,  51, some 28, some 28, some 28, some 28⟩, -- 27
  ⟨22, 24, 10938342,  47, some 29, some 29, some 29, some 29⟩, -- 28
  ⟨23, 24, 11289154,  32, some 30, some 30, some 30, some 30⟩, -- 29
  ⟨24, 24, 11026142,  25, some 31, some 31, some 31, some 31⟩, -- 30
  ⟨25, 24, 11265106,  21, some 32, some 32, some 32, some 32⟩, -- 31
  ⟨26, 24, 11158486,  16, some 33, some 33, some 33, some 33⟩, -- 32
  ⟨27, 24,  7003732,   8, some 34, some 34, some 34, some 34⟩, -- 33
  ⟨28, 24, 13011413,   4, none,    none,    none,    none   ⟩  -- 34: unique leaf d=28
]

def getNode (u : Fin 35) : TreeNode := nodes35[u.val]

def perBit (p mask r : Nat) : Bool :=
  Nat.testBit mask (r % p)

def nodeBit (u : Fin 35) (r : Nat) : Bool :=
  let nd := getNode u
  perBit nd.period nd.mask r

def nodeWit (u : Fin 35) (a b : Bool) : Option Nat :=
  let nd := getNode u
  match a, b with
  | false, false => nd.wit00
  | false, true  => nd.wit01
  | true,  false => nd.wit10
  | true,  true  => nd.wit11

/-- Backward deterministic scan along `step x k = perBit p mask k`:
    `scanPair p mask W a b k = (x (W - 1 - k), x (W - k))`. -/
def scanPair (p mask W : Nat) (a b : Bool) : Nat → Bool × Bool
  | 0 => (a, b)
  | k + 1 =>
    let (cur, next) := scanPair p mask W a b k
    let yBit := perBit p mask (W - 1 - k)
    (xor yBit (cur || next), cur)

theorem scanPair_sound (x : Conf) (p mask W : Nat)
    (hmatch : ∀ (r : Nat), r < W → step x (r : Int) = perBit p mask r) :
    ∀ k, k < W →
      scanPair p mask W (x ((W - 1 : Nat) : Int)) (x (W : Int)) k =
        (x ((W - 1 - k : Nat) : Int), x ((W - k : Nat) : Int)) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [scanPair]
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    unfold scanPair
    rw [hprev]
    have hstep := hmatch (W - 1 - k) (by omega)
    unfold step rule at hstep
    have hidx_l : ((W - 1 - k : Nat) : Int) - 1 = ((W - 1 - (k + 1) : Nat) : Int) := by omega
    have hidx_r : ((W - 1 - k : Nat) : Int) + 1 = ((W - k : Nat) : Int) := by omega
    rw [hidx_l, hidx_r] at hstep
    have hcur_eq : ((W - (k + 1) : Nat) : Int) = ((W - 1 - k : Nat) : Int) := by omega
    rw [hcur_eq]
    have hx : xor (perBit p mask (W - 1 - k)) (x ((W - 1 - k : Nat) : Int) || x ((W - k : Nat) : Int)) =
        x ((W - 1 - (k + 1) : Nat) : Int) := by
      rw [← hstep]
      cases x ((W - 1 - (k + 1) : Nat) : Int) <;>
        cases (x ((W - 1 - k : Nat) : Int) || x ((W - k : Nat) : Int)) <;> rfl
    exact Prod.ext hx rfl

def checkDown (p mask : Nat) (v : Fin 35) : Nat → Bool → Bool → Bool
  | 0, cur, _ =>
    if 0 < (getNode v).req then (cur == nodeBit v 0) else true
  | m + 1, cur, next =>
    let ok := if m + 1 < (getNode v).req then (cur == nodeBit v (m + 1)) else true
    if ok then
      let prev := xor (perBit p mask (m + 1)) (cur || next)
      checkDown p mask v m prev cur
    else false

theorem checkDown_sound (x : Conf) (p mask : Nat) (v : Fin 35) :
    ∀ (rem : Nat),
      (∀ (r : Nat), r ≤ rem → step x (r : Int) = perBit p mask r) →
      checkDown p mask v rem (x (rem : Int)) (x ((rem + 1 : Nat) : Int)) = true →
      ∀ (r : Nat), r ≤ rem → r < (getNode v).req → x (r : Int) = nodeBit v r := by
  intro rem
  induction rem with
  | zero =>
    intro _ hchk r hr hreq
    have hr0 : r = 0 := by omega
    subst hr0
    unfold checkDown at hchk
    simp only [hreq, ↓reduceIte, beq_iff_eq] at hchk
    exact hchk
  | succ m ih =>
    intro hmatch hchk r hr hreq
    unfold checkDown at hchk
    have hstep := hmatch (m + 1) (Nat.le_refl (m + 1))
    unfold step rule at hstep
    have hidx_l : ((m + 1 : Nat) : Int) - 1 = (m : Int) := by omega
    have hidx_r : ((m + 1 : Nat) : Int) + 1 = ((m + 2 : Nat) : Int) := by omega
    rw [hidx_l, hidx_r] at hstep
    have hprev : xor (perBit p mask (m + 1)) (x ((m + 1 : Nat) : Int) || x ((m + 2 : Nat) : Int)) =
        x (m : Int) := by
      rw [← hstep]
      cases x (m : Int) <;> cases (x ((m + 1 : Nat) : Int) || x ((m + 2 : Nat) : Int)) <;> rfl
    by_cases htop : m + 1 < (getNode v).req
    · simp only [htop, ↓reduceIte] at hchk
      cases heq : (x ((m + 1 : Nat) : Int) == nodeBit v (m + 1))
      · rw [heq] at hchk; simp at hchk
      · rw [heq] at hchk
        simp only [↓reduceIte] at hchk
        rw [hprev] at hchk
        by_cases hrm : r ≤ m
        · exact ih (fun j hj => hmatch j (by omega)) hchk r hrm hreq
        · have hreq_m : r = m + 1 := by omega
          subst hreq_m
          exact beq_iff_eq.mp heq
    · simp only [htop, ↓reduceIte] at hchk
      rw [hprev] at hchk
      have hrm : r ≤ m := by omega
      exact ih (fun j hj => hmatch j (by omega)) hchk r hrm hreq

def checkNodePair (u : Fin 35) (a b : Bool) : Bool :=
  let nd := getNode u
  let W := nd.req
  if W == 0 then false else
  match nodeWit u a b with
  | none =>
    let (x0, _) := scanPair nd.period nd.mask W a b (W - 1)
    x0 && perBit nd.period nd.mask 0
  | some vIdx =>
    if hv : vIdx < 35 then
      let v : Fin 35 := ⟨vIdx, hv⟩
      let ndV := getNode v
      (ndV.depth == nd.depth + 1) &&
      (ndV.req ≤ W + 1) &&
      (if W < ndV.req then (b == nodeBit v W) else true) &&
      checkDown nd.period nd.mask v (W - 1) a b
    else false

def checkNode4 (k : Nat) : Bool :=
  if hk : k < 35 then
    let u : Fin 35 := ⟨k, hk⟩
    checkNodePair u false false && checkNodePair u false true &&
    checkNodePair u true false && checkNodePair u true true
  else true

theorem checkAll140_ok : allBelow checkNode4 35 = true := by decide

theorem checkNodePair_ok (u : Fin 35) (a b : Bool) : checkNodePair u a b = true := by
  have h := allBelow_sound checkAll140_ok u.val u.isLt
  unfold checkNode4 at h
  simp only [u.isLt, ↓reduceDIte, Bool.and_eq_true] at h
  cases a <;> cases b
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

def checkMetaOne (k : Nat) : Bool :=
  if hk : k < 35 then
    let nd := getNode ⟨k, hk⟩
    (1 ≤ nd.depth) && (nd.depth ≤ 28) && (1 ≤ nd.req) && (1 ≤ nd.period)
  else true

theorem checkMeta35_ok : allBelow checkMetaOne 35 = true := by decide

theorem node_meta (u : Fin 35) :
    1 ≤ (getNode u).depth ∧ (getNode u).depth ≤ 28 ∧ 1 ≤ (getNode u).req ∧ 1 ≤ (getNode u).period := by
  have h := allBelow_sound checkMeta35_ok u.val u.isLt
  unfold checkMetaOne at h
  simp only [u.isLt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- Matching node `u : Fin 35` on the right prefix `0 .. req u - 1`. -/
def MatchesNode (c : Conf) (u : Fin 35) : Prop :=
  ∀ (r : Nat), r < (getNode u).req → c (r : Int) = nodeBit u r

/-- Witness-preserving backward descent on the 35-node tree. -/
theorem node_backward_descent (x : Conf) (u : Fin 35)
    (hmatch : MatchesNode (step x) u)
    (hno11 : (x 0 && step x 0) = false) :
    ∃ v : Fin 35,
      (getNode v).depth = (getNode u).depth + 1 ∧
      (nodeWit u (x (((getNode u).req - 1 : Nat) : Int)) (x ((getNode u).req : Int)) = some v.val) ∧
      MatchesNode x v := by
  have hWpos : 1 ≤ (getNode u).req := (node_meta u).2.2.1
  have hchk := checkNodePair_ok u (x (((getNode u).req - 1 : Nat) : Int)) (x ((getNode u).req : Int))
  unfold checkNodePair at hchk
  have hWne : ((getNode u).req == 0) = false := by
    cases hW : (getNode u).req with
    | zero => omega
    | succ _ => rfl
  simp only [hWne, Bool.false_eq_true, ↓reduceIte] at hchk
  cases hw : nodeWit u (x (((getNode u).req - 1 : Nat) : Int)) (x ((getNode u).req : Int)) with
  | none =>
    simp only [hw] at hchk
    have hsp := scanPair_sound x (getNode u).period (getNode u).mask (getNode u).req
      hmatch ((getNode u).req - 1) (by omega)
    have h0idx : (((getNode u).req - 1 - ((getNode u).req - 1) : Nat) : Int) = 0 := by omega
    rw [h0idx] at hsp
    rw [hsp] at hchk
    simp only [Bool.and_eq_true] at hchk
    have hx0 : x 0 = true := hchk.1
    have hy0 : step x 0 = true := by
      have hm0 := hmatch 0 (by omega)
      change step x 0 = perBit (getNode u).period (getNode u).mask 0 at hm0
      rw [hm0]
      exact hchk.2
    simp [hx0, hy0] at hno11
  | some vIdx =>
    simp only [hw] at hchk
    split at hchk
    · rename_i hv
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
      refine ⟨⟨vIdx, hv⟩, hchk.1.1.1, rfl, ?_⟩
      intro r hr
      have hreq_le : (getNode ⟨vIdx, hv⟩).req ≤ (getNode u).req + 1 := hchk.1.1.2
      by_cases hrle : r ≤ (getNode u).req - 1
      · have hW1 : (((getNode u).req - 1 + 1 : Nat) : Int) = ((getNode u).req : Int) := by omega
        have hchk2 : checkDown (getNode u).period (getNode u).mask ⟨vIdx, hv⟩
            ((getNode u).req - 1)
            (x (((getNode u).req - 1 : Nat) : Int))
            (x (((getNode u).req - 1 + 1 : Nat) : Int)) = true := by
          rw [hW1]; exact hchk.2
        exact checkDown_sound x (getNode u).period (getNode u).mask ⟨vIdx, hv⟩ ((getNode u).req - 1)
          (fun j hj => hmatch j (by omega)) hchk2 r hrle hr
      · have hrW : r = (getNode u).req := by omega
        subst hrW
        have htop := hchk.1.2
        simp only [hr, ↓reduceIte, beq_iff_eq] at htop
        exact htop
    · contradiction

/-- Master inductive tree-exhaustion theorem. -/
theorem no_node_after_no11 :
    ∀ (k : Nat) (u : Fin 35) (x : Conf),
      29 - (getNode u).depth ≤ k →
      No11For x k →
      MatchesNode (evol x k) u →
      False
  | 0, u, _, hk, _, _ => by
    have hle := (node_meta u).2.1
    omega
  | k + 1, u, x, hk, hno11, hmatch => by
    have hno11_last : (evol x k 0 && step (evol x k) 0) = false := hno11 k (by omega)
    have ⟨v, hvdepth, _, hvmatch⟩ := node_backward_descent (evol x k) u hmatch hno11_last
    have hk' : 29 - (getNode v).depth ≤ k := by omega
    have hno11' : No11For x k := fun t ht => hno11 t (by omega)
    exact no_node_after_no11 k v x hk' hno11' hvmatch

theorem perBit_one_one (r : Nat) : perBit 1 1 r = true := by
  unfold perBit
  rw [Nat.mod_one]
  rfl

/-- **Headline Theorem (Sharpened ChatGPT §4):**
    Under 28 `no11` transitions, the right prefix at time 28 CANNOT be `1^151`. -/
theorem no_allOnes_prefix_151 (x : Conf) (hno11 : No11For x 28) :
    ¬ (∀ (r : Nat), r < 151 → evol x 28 (r : Int) = true) := by
  intro hall
  apply no_node_after_no11 28 ⟨0, by decide⟩ x (by decide) hno11
  intro r hr
  have hr' : r < 151 := hr
  rw [hall r hr']
  have h1 : nodeBit ⟨0, by decide⟩ r = true := perBit_one_one r
  exact h1.symm

/-- **Headline Corollary (ChatGPT §4 exact stated bound `1^307`):** -/
theorem no_allOnes_prefix_307 (x : Conf) (hno11 : No11For x 28) :
    ¬ (∀ (r : Nat), r < 307 → evol x 28 (r : Int) = true) := by
  intro hall
  exact no_allOnes_prefix_151 x hno11 (fun r hr => hall r (by omega))

/-- General vacuum peeling for any width `W ≥ 1`: if `step x` matches `0^(W+1)`, then either
    `x(-1) = false` and `x` matches `0^(W+1)`, OR `x` matches `1^W`. -/
theorem vacuum_prefix_peel (W : Nat) (x : Conf)
    (h0 : ∀ (r : Nat), r < W + 1 → step x (r : Int) = false) :
    (x (-1) = false ∧ ∀ (r : Nat), r < W + 1 → x (r : Int) = false) ∨
    (∀ (r : Nat), r < W → x (r : Int) = true) := by
  by_cases hab : x (W : Int) = false ∧ x ((W + 1 : Nat) : Int) = false
  · left
    have hpair : ∀ k, k ≤ W →
        x ((W - k : Nat) : Int) = false ∧ x ((W + 1 - k : Nat) : Int) = false := by
      intro k
      induction k with
      | zero => intro _; exact hab
      | succ k ih =>
        intro hk
        have ⟨ha, hb⟩ := ih (by omega)
        have hstep := h0 (W - k) (by omega)
        unfold step rule at hstep
        have hl : ((W - k : Nat) : Int) - 1 = ((W - (k + 1) : Nat) : Int) := by omega
        have hr : ((W - k : Nat) : Int) + 1 = ((W + 1 - k : Nat) : Int) := by omega
        rw [hl, hr, ha, hb] at hstep
        have hcur : x ((W - (k + 1) : Nat) : Int) = false := by simpa using hstep
        have hnext : ((W + 1 - (k + 1) : Nat) : Int) = ((W - k : Nat) : Int) := by omega
        rw [hnext]
        exact ⟨hcur, ha⟩
    have hx0 : ∀ (r : Nat), r < W + 1 → x (r : Int) = false := by
      intro r hr
      have hp := hpair (W - r) (by omega)
      have heq : ((W - (W - r) : Nat) : Int) = (r : Int) := by omega
      rw [heq] at hp
      exact hp.1
    have hhead : x (-1) = false := by
      have hs0 := h0 0 (by omega)
      unfold step rule at hs0
      have hx00 : x 0 = false := hx0 0 (by omega)
      have hx01 : x 1 = false := by
        have hp := hpair W (Nat.le_refl W)
        have heq1 : ((W + 1 - W : Nat) : Int) = 1 := by omega
        rw [heq1] at hp
        exact hp.2
      have h0sub : ((0 : Nat) : Int) - 1 = -1 := by omega
      have h0add : ((0 : Nat) : Int) + 1 = 1 := by omega
      rw [h0sub, h0add] at hs0
      change xor (x (-1)) (x 0 || x 1) = false at hs0
      rw [hx00, hx01] at hs0
      simpa using hs0
    exact ⟨hhead, hx0⟩
  · right
    cases W with
    | zero => intro r hr; omega
    | succ m =>
      have hxm : x (m : Int) = true := by
        have hs := h0 (m + 1) (by omega)
        unfold step rule at hs
        have hl : ((m + 1 : Nat) : Int) - 1 = (m : Int) := by omega
        have hr : ((m + 1 : Nat) : Int) + 1 = ((m + 2 : Nat) : Int) := by omega
        rw [hl, hr] at hs
        cases h1 : x ((m + 1 : Nat) : Int) <;> cases h2 : x ((m + 2 : Nat) : Int)
        · exfalso; exact hab ⟨h1, h2⟩
        · rw [h1, h2] at hs; cases hxm' : x (m : Int) <;> simp [hxm'] at hs ⊢
        · rw [h1, h2] at hs; cases hxm' : x (m : Int) <;> simp [hxm'] at hs ⊢
        · rw [h1, h2] at hs; cases hxm' : x (m : Int) <;> simp [hxm'] at hs ⊢
      have htrue : ∀ k, k ≤ m → x ((m - k : Nat) : Int) = true := by
        intro k
        induction k with
        | zero => intro _; exact hxm
        | succ k ih =>
          intro hk
          have hcur := ih (by omega)
          have hs := h0 (m - k) (by omega)
          unfold step rule at hs
          have hl : ((m - k : Nat) : Int) - 1 = ((m - (k + 1) : Nat) : Int) := by omega
          rw [hl, hcur] at hs
          cases hx' : x ((m - (k + 1) : Nat) : Int) <;> simp [hx'] at hs ⊢
      intro r hr
      have ht := htrue (m - r) (by omega)
      have heq : ((m - (m - r) : Nat) : Int) = (r : Int) := by omega
      rw [heq] at ht
      exact ht

/-- **Headline Theorem (Sharpened ChatGPT §4 Corollary):**
    Under `no11` from `T` onward, for any `t ≥ T + 29`, a right prefix `0^152` at time `t`
    forces `h_{t-1} = false` and right prefix `0^152` at time `t - 1`. -/
theorem late_zero_prefix_152_forces_prev_zero_head (c : Conf) (T t : Nat)
    (hno11 : No11From c T) (ht : T + 29 ≤ t)
    (h0 : ∀ (r : Nat), r < 152 → evol c t (r : Int) = false) :
    evol c (t - 1) (-1) = false ∧ ∀ (r : Nat), r < 152 → evol c (t - 1) (r : Int) = false := by
  have ht_eq : t = (t - 1) + 1 := by omega
  have hstep : ∀ (r : Nat), r < 152 → step (evol c (t - 1)) (r : Int) = false := by
    intro r hr
    rw [← evol_succ, ← ht_eq]
    exact h0 r hr
  rcases vacuum_prefix_peel 151 (evol c (t - 1)) hstep with hgood | hbad
  · exact hgood
  · exfalso
    have hbase : evol c (t - 1) = evol (evol c (t - 29)) 28 := by
      rw [← evol_add]
      congr 1; omega
    rw [hbase] at hbad
    exact no_allOnes_prefix_151 (evol c (t - 29))
      (no11For_of_from hno11 (by omega)) hbad

/-- **Headline Theorem (Sharpened ChatGPT §5 Uniform Forbidden White-Head Run `1 0^152`):**
    Under `no11` from `T` onward, for every `s ≥ T + 28`, head pattern `1 0^152` is forbidden. -/
theorem no_late_1_0_152 (c : Conf) (T s : Nat)
    (hno11 : No11From c T) (hs : T + 28 ≤ s)
    (h1 : evol c s (-1) = true)
    (h0 : ∀ j, j < 152 → evol c (s + 1 + j) (-1) = false) :
    False := by
  have hpref : ∀ (r : Nat), r < 152 → evol c (s + 1) (r : Int) = false := by
    apply white_head_run_forces_right_zero_prefix 152 (evol c (s + 1))
    · exact no11For_of_from hno11 (by omega)
    · intro j hj
      rw [← evol_add]
      exact h0 j hj
  have hprev := late_zero_prefix_152_forces_prev_zero_head c T (s + 1) hno11 (by omega) hpref
  simp only [Nat.add_sub_cancel] at hprev
  rw [h1] at hprev
  cases hprev.1

/-- **Headline Corollary (ChatGPT §5 exact stated bound `1 0^309`):** -/
theorem no_late_1_0_309 (c : Conf) (T s : Nat)
    (hno11 : No11From c T) (hs : T + 28 ≤ s)
    (h1 : evol c s (-1) = true)
    (h0 : ∀ j, j < 309 → evol c (s + 1 + j) (-1) = false) :
    False :=
  no_late_1_0_152 c T s hno11 hs h1 (fun j hj => h0 j (by omega))

/-- Closure of the short depth-6 sub-branch rooted at `node 1` (`{1, 3, 5, 6, 8, 10, 12}`). -/
def inShortBranch (k : Nat) : Bool :=
  k == 1 || k == 3 || k == 5 || k == 6 || k == 8 || k == 10 || k == 12

def optInShort : Option Nat → Bool
  | none => true
  | some v => inShortBranch v

def checkShortClosedOne (k : Nat) : Bool :=
  if hk : k < 35 then
    if inShortBranch k then
      let nd := getNode ⟨k, hk⟩
      (nd.depth ≤ 6) && optInShort nd.wit00 && optInShort nd.wit01 &&
      optInShort nd.wit10 && optInShort nd.wit11
    else true
  else true

theorem checkShortClosed_ok : allBelow checkShortClosedOne 35 = true := by decide

theorem no_short_branch_after_no11 :
    ∀ (rem : Nat) (u : Fin 35) (y : Conf),
      inShortBranch u.val = true →
      7 - (getNode u).depth ≤ rem →
      No11For y rem →
      MatchesNode (evol y rem) u →
      False
  | 0, u, _, hu, hrem, _, _ => by
    have h := allBelow_sound checkShortClosed_ok u.val u.isLt
    unfold checkShortClosedOne at h
    simp only [u.isLt, ↓reduceDIte, hu, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    have hle : (getNode u).depth ≤ 6 := h.1.1.1.1
    omega
  | rem + 1, u, y, hu, hrem, hny, hmy => by
    have ⟨v, hvd, hvwit, hvm⟩ := node_backward_descent (evol y rem) u hmy (hny rem (by omega))
    have hv_in : inShortBranch v.val = true := by
      have h := allBelow_sound checkShortClosed_ok u.val u.isLt
      unfold checkShortClosedOne at h
      simp only [u.isLt, ↓reduceDIte, hu, ↓reduceIte, Bool.and_eq_true] at h
      unfold nodeWit at hvwit
      cases h1 : evol y rem (((getNode u).req - 1 : Nat) : Int) <;>
        cases h2 : evol y rem ((getNode u).req : Int)
      · simp only [h1, h2] at hvwit
        have hw : optInShort (getNode u).wit00 = true := h.1.1.1.2
        rw [hvwit] at hw; exact hw
      · simp only [h1, h2] at hvwit
        have hw : optInShort (getNode u).wit01 = true := h.1.1.2
        rw [hvwit] at hw; exact hw
      · simp only [h1, h2] at hvwit
        have hw : optInShort (getNode u).wit10 = true := h.1.2
        rw [hvwit] at hw; exact hw
      · simp only [h1, h2] at hvwit
        have hw : optInShort (getNode u).wit11 = true := h.2
        rw [hvwit] at hw; exact hw
    exact no_short_branch_after_no11 rem v y hv_in (by omega)
      (fun t ht => hny t (by omega)) hvm

/-- **Sharpened Branch-Pruned Theorem (`0 1 0^28` forbidden for all starts `s ≥ T + 5`):**
    Because the depth-28 branch has head `1` at depth 2, head `0 1 0^28` forces `node 1` (depth 2,
    `req = 27`), whose entire sub-branch dies by depth 6 (5 backward `no11` transitions). -/
theorem no_late_01_0_28 (c : Conf) (T s : Nat)
    (hno11 : No11From c T) (hs : T + 5 ≤ s)
    (h_prev0 : evol c s (-1) = false)
    (h_one   : evol c (s + 1) (-1) = true)
    (h_zeros : ∀ j, j < 28 → evol c (s + 2 + j) (-1) = false) :
    False := by
  have hpref2 : ∀ (r : Nat), r < 28 → evol c (s + 2) (r : Int) = false := by
    apply white_head_run_forces_right_zero_prefix 28 (evol c (s + 2))
    · exact no11For_of_from hno11 (by omega)
    · intro j hj
      rw [← evol_add]
      exact h_zeros j hj
  have hpref1 : ∀ (r : Nat), r < 27 → evol c (s + 1) (r : Int) = true := by
    rcases vacuum_prefix_peel 27 (evol c (s + 1)) hpref2 with hvac | hones
    · exfalso; rw [h_one] at hvac; cases hvac.1
    · exact hones
  have hcs0 : evol c s 0 = false :=
    zero_mask_white_head_forces_white_center (evol c s) (hno11 s (by omega)) h_prev0
  have hmatch1 : ∀ (r : Nat), r < 27 → step (evol c s) (r : Int) = perBit 1 1 r := by
    intro r hr
    rw [← evol_succ, hpref1 r hr]
    exact (perBit_one_one r).symm
  have hmatch_node1 : MatchesNode (evol c s) ⟨1, by decide⟩ := by
    have hsp := scanPair_sound (evol c s) 1 1 27 hmatch1 26 (by omega)
    change scanPair 1 1 27 (evol c s ((26 : Nat) : Int)) (evol c s ((27 : Nat) : Int)) 26 =
      (evol c s 0, evol c s 1) at hsp
    have hhead_eq : evol c s (-1) = xor true (evol c s 0 || evol c s 1) := by
      have hs0 := hpref1 0 (by omega)
      rw [evol_succ] at hs0
      unfold step rule at hs0
      have h0sub : ((0 : Nat) : Int) - 1 = -1 := by omega
      have h0add : ((0 : Nat) : Int) + 1 = 1 := by omega
      rw [h0sub, h0add] at hs0
      change xor (evol c s (-1)) (evol c s 0 || evol c s 1) = true at hs0
      cases h_m1 : evol c s (-1) <;> cases h_or : (evol c s 0 || evol c s 1) <;>
        simp [h_m1, h_or] at hs0 ⊢
    cases ha : evol c s ((26 : Nat) : Int) <;> cases hb : evol c s ((27 : Nat) : Int)
    · -- (false, false): matches node 1 on 0..26!
      have hchk : checkDown 1 1 ⟨1, by decide⟩ 26 false false = true := by decide
      intro r hr
      have hr26 : r ≤ 26 := by
        change r < 27 at hr; omega
      have hchk' : checkDown 1 1 ⟨1, by decide⟩ 26
          (evol c s ((26 : Nat) : Int)) (evol c s (((26 + 1 : Nat) : Int))) = true := by
        rw [ha, hb]; exact hchk
      exact checkDown_sound (evol c s) 1 1 ⟨1, by decide⟩ 26
        (fun j hj => hmatch1 j (by omega)) hchk' r hr26 hr
    · -- (false, true): forces x 0 = true, contradicting hcs0!
      rw [ha, hb] at hsp
      have hval : scanPair 1 1 27 false true 26 = (true, false) := by decide
      rw [hval] at hsp
      have h0e : evol c s 0 = true := congrArg Prod.fst hsp.symm
      rw [h0e] at hcs0; cases hcs0
    · -- (true, false): forces (x 0, x 1) = (false, false), forcing h_s = true ≠ false!
      rw [ha, hb] at hsp
      have hval : scanPair 1 1 27 true false 26 = (false, false) := by decide
      rw [hval] at hsp
      have h0e : evol c s 0 = false := congrArg Prod.fst hsp.symm
      have h1e : evol c s 1 = false := congrArg Prod.snd hsp.symm
      rw [h0e, h1e, h_prev0] at hhead_eq
      simp at hhead_eq
    · -- (true, true): forces (x 0, x 1) = (false, false), forcing h_s = true ≠ false!
      rw [ha, hb] at hsp
      have hval : scanPair 1 1 27 true true 26 = (false, false) := by decide
      rw [hval] at hsp
      have h0e : evol c s 0 = false := congrArg Prod.fst hsp.symm
      have h1e : evol c s 1 = false := congrArg Prod.snd hsp.symm
      rw [h0e, h1e, h_prev0] at hhead_eq
      simp at hhead_eq
  have hrew : evol (evol c (s - 5)) 5 = evol c s := by
    rw [← evol_add]; congr 1; omega
  exact no_short_branch_after_no11 5 ⟨1, by decide⟩ (evol c (s - 5)) (by decide) (by decide)
    (no11For_of_from hno11 (by omega))
    (by rw [hrew]; exact hmatch_node1)

/-! ### Part III: Complete 36-Row Unbounded-Period & Arbitrary Right-Half Ancestry (ChatGPT §1–§3) -/

def period36 (u : Fin 36) : Nat :=
  if h : u.val < 35 then (getNode ⟨u.val, h⟩).period else 1

def mask36 (u : Fin 36) : Nat :=
  if h : u.val < 35 then (getNode ⟨u.val, h⟩).mask else 0

def depth36 (u : Fin 36) : Nat :=
  if h : u.val < 35 then (getNode ⟨u.val, h⟩).depth else 0

/-- Bit of row `u : Fin 36` at nonnegative coordinate `+r`. -/
def bit36 (u : Fin 36) (r : Nat) : Bool :=
  Nat.testBit (mask36 u) (r % period36 u)

/-- West head bit `x(-1)` of row `u : Fin 36`. -/
def head36 (u : Fin 36) : Bool :=
  let p := period36 u
  Nat.testBit (mask36 u) (p - 1)

theorem bit36_vac (r : Nat) : bit36 ⟨35, by decide⟩ r = false := by
  unfold bit36 mask36 period36
  simp

/-- Inverse phase-plus-pair transition map on `0 .. 4 * p - 1`:
    `st = 4 * j + 2 * a + b` represents `(r % p, x r, x (r + 1))`, and
    one westward step (`r + 1 ↦ r`) maps `(j, a, b)` to `((j + p - 1) % p, y[j] ^^ (a || b), a)`. -/
def invStep (p mask : Nat) (st : Nat) : Nat :=
  let j := st / 4
  let a := (st / 2) % 2 == 1
  let b := st % 2 == 1
  let j' := if j == 0 then p - 1 else j - 1
  let a' := xor (Nat.testBit mask j) (a || b)
  4 * j' + (if a' then 2 else 0) + (if a then 1 else 0)

def iterInvStep (p mask : Nat) : Nat → Nat → Nat
  | 0, st => st
  | n + 1, st => iterInvStep p mask n (invStep p mask st)

def encodeState (p : Nat) (r : Nat) (a b : Bool) : Nat :=
  4 * (r % p) + (if a then 2 else 0) + (if b then 1 else 0)

def stateBitA (st : Nat) : Bool := (st / 2) % 2 == 1
def stateBitB (st : Nat) : Bool := st % 2 == 1

theorem stateBitA_encode (p r : Nat) (a b : Bool) :
    stateBitA (encodeState p r a b) = a := by
  unfold stateBitA encodeState
  cases a <;> cases b <;> simp <;> omega

theorem stateBitB_encode (p r : Nat) (a b : Bool) :
    stateBitB (encodeState p r a b) = b := by
  unfold stateBitB encodeState
  cases a <;> cases b <;> simp <;> omega

theorem encodeState_lt (p r : Nat) (hp : 0 < p) (a b : Bool) :
    encodeState p r a b < 4 * p := by
  unfold encodeState
  have hmod : r % p < p := Nat.mod_lt r hp
  cases a <;> cases b <;> simp <;> omega

theorem mod_pred_eq (p r : Nat) (hp : 0 < p) :
    (if ((r + 1) % p == 0) then p - 1 else (r + 1) % p - 1) = r % p := by
  have hmod_r : r % p < p := Nat.mod_lt r hp
  have hdiv : r = p * (r / p) + r % p := (Nat.div_add_mod r p).symm
  have hmod_succ : (r + 1) % p = (r % p + 1) % p := by
    conv => lhs; rw [hdiv, Nat.add_assoc, Nat.mul_add_mod]
  rw [hmod_succ]
  by_cases hlast : r % p + 1 = p
  · rw [hlast, Nat.mod_self]; simp; omega
  · have hlt : r % p + 1 < p := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hne : (r % p + 1 == 0) = false := by
      cases hh : (r % p + 1) with | zero => omega | succ _ => rfl
    rw [hne]; simp

theorem invStep_encode (p mask r : Nat) (hp : 0 < p) (a b : Bool) :
    invStep p mask (encodeState p (r + 1) a b) =
      encodeState p r (xor (Nat.testBit mask ((r + 1) % p)) (a || b)) a := by
  unfold invStep encodeState
  have hj : (4 * ((r + 1) % p) + (if a then 2 else 0) + (if b then 1 else 0)) / 4 = (r + 1) % p := by
    cases a <;> cases b <;> simp <;> omega
  have ha : ((4 * ((r + 1) % p) + (if a then 2 else 0) + (if b then 1 else 0)) / 2 % 2 == 1) = a := by
    cases a <;> cases b <;> simp <;> omega
  have hb : ((4 * ((r + 1) % p) + (if a then 2 else 0) + (if b then 1 else 0)) % 2 == 1) = b := by
    cases a <;> cases b <;> simp <;> omega
  dsimp only
  rw [hj, ha, hb, mod_pred_eq p r hp]

theorem invStep_conf (x : Conf) (p mask : Nat) (hp : 0 < p) (r : Nat)
    (hstep : step x ((r + 1 : Nat) : Int) = Nat.testBit mask ((r + 1) % p)) :
    invStep p mask (encodeState p (r + 1) (x ((r + 1 : Nat) : Int)) (x ((r + 2 : Nat) : Int))) =
      encodeState p r (x (r : Int)) (x ((r + 1 : Nat) : Int)) := by
  rw [invStep_encode p mask r hp]
  congr 1
  unfold step rule at hstep
  have hl : ((r + 1 : Nat) : Int) - 1 = (r : Int) := by omega
  have hr : ((r + 1 : Nat) : Int) + 1 = ((r + 2 : Nat) : Int) := by omega
  rw [hl, hr] at hstep
  rw [← hstep]
  cases x (r : Int) <;> cases (x ((r + 1 : Nat) : Int) || x ((r + 2 : Nat) : Int)) <;> rfl

theorem iterInvStep_conf (x : Conf) (p mask : Nat) (hp : 0 < p)
    (hmatch : ∀ (r : Nat), step x (r : Int) = Nat.testBit mask (r % p)) :
    ∀ (k r : Nat),
      iterInvStep p mask k (encodeState p (r + k) (x ((r + k : Nat) : Int)) (x ((r + k + 1 : Nat) : Int))) =
        encodeState p r (x (r : Int)) (x ((r + 1 : Nat) : Int)) := by
  intro k
  induction k with
  | zero => intro r; rfl
  | succ k ih =>
    intro r
    unfold iterInvStep
    have hstep : step x ((r + k + 1 : Nat) : Int) = Nat.testBit mask ((r + k + 1) % p) :=
      hmatch (r + k + 1)
    have h1 := invStep_conf x p mask hp (r + k) hstep
    have heq1 : r + (k + 1) = r + k + 1 := by omega
    have heq2 : r + (k + 1) + 1 = r + k + 2 := by omega
    rw [heq2, heq1, h1]
    exact ih r

def children36 (u : Fin 36) : List (Fin 36) :=
  if h : u.val < 35 then
    let nd := getNode ⟨u.val, h⟩
    let raw := [nd.wit00, nd.wit01, nd.wit10, nd.wit11].filterMap id
    raw.filterMap fun k => if hk : k < 36 then some ⟨k, hk⟩ else none
  else
    [⟨0, by decide⟩, ⟨35, by decide⟩]

/-- Fast deduplicated image of `iterInvStep p m 25` on `0 .. 4 * p - 1`.
    (Max transient length across all 36 nodes is 25, so 25 steps already reach the exact cycle set!) -/
def imgMask36 (u : Fin 36) : Nat :=
  let p := period36 u
  let m := mask36 u
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc =>
      let z := iterInvStep p m 25 k
      go k (acc ||| (1 <<< z))
  go (4 * p) 0

theorem testBit_imgMask36_go (p m : Nat) :
    ∀ (n acc k : Nat), k < n →
      Nat.testBit (imgMask36.go p m n acc) (iterInvStep p m 25 k) = true := by
  intro n
  induction n with
  | zero => intro _ _ hk; omega
  | succ n ih =>
    intro acc k hk
    unfold imgMask36.go
    by_cases hlt : k < n
    · exact ih _ k hlt
    · have heq : k = n := by omega
      subst heq
      -- Need monotonicity of `go`: once bit `z` is set in `acc`, `go` only ORs more bits!
      suffices hmono : ∀ (t a z : Nat), Nat.testBit a z = true → Nat.testBit (imgMask36.go p m t a) z = true by
        apply hmono k
        simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le, Nat.le_refl, Nat.sub_self,
          Nat.testBit_one_zero, Bool.and_true, decide_true, Bool.or_true]
      intro t
      induction t with
      | zero => intro _ _ h; exact h
      | succ t iht =>
        intro a z hz
        unfold imgMask36.go
        apply iht
        simp [Nat.testBit_or, hz]

theorem in_imgMask36 (u : Fin 36) (s0 : Nat) (hs0 : s0 < 4 * period36 u) :
    Nat.testBit (imgMask36 u) (iterInvStep (period36 u) (mask36 u) 25 s0) = true :=
  testBit_imgMask36_go (period36 u) (mask36 u) (4 * period36 u) 0 s0 hs0

/-- Fast bitmask-based checker for node `u : Fin 36` (runs in milliseconds in the kernel!). -/
def checkNode36 (k : Nat) : Bool :=
  if hk : k < 36 then
    let u : Fin 36 := ⟨k, hk⟩
    let p := period36 u
    let m := mask36 u
    let im := imgMask36 u
    let N := 4 * p
    let pOk := (0 < p) && (24 % p == 0)
    -- Check injectivity of `invStep p m` on the bitmask `im`
    let injOk := allBelow (fun z1 =>
      if Nat.testBit im z1 then
        let s1 := invStep p m z1
        allBelow (fun z2 =>
          if Nat.testBit im z2 && (invStep p m z2 == s1) then z1 == z2 else true) N
      else true) N
    let kids := children36 u
    -- Check coverage at j = 0 (z = 0, 1, 2, 3)
    let covOk := allBelow (fun z =>
      if Nat.testBit im z then
        let a := stateBitA z
        let b := stateBitB z
        if a && Nat.testBit m 0 then true
        else kids.any fun v => (a == bit36 v 0) && (b == bit36 v 1)
      else true) 4
    let kidsOk := kids.all fun v =>
      let pv := period36 v
      let depthOk := (u.val == 35 && v.val == 35) || (depth36 v == depth36 u + 1)
      let stepOk := allBelow (fun r =>
        let prev := if r == 0 then head36 v else bit36 v (r - 1)
        let cur  := bit36 v r
        let next := bit36 v (r + 1)
        xor prev (cur || next) == bit36 u r) 24
      let inImgOk := allBelow (fun r =>
        Nat.testBit im (encodeState p r (bit36 v r) (bit36 v (r + 1)))) 24
      let pvOk := (0 < pv) && (24 % pv == 0)
      depthOk && stepOk && inImgOk && pvOk
    pOk && injOk && covOk && kidsOk
  else true

theorem checkAll36_ok_lo : allBelow checkNode36 24 = true := by decide
theorem checkAll36_ok_hi : allBelow (fun i => checkNode36 (24 + i)) 12 = true := by decide

theorem checkNode36_ok (u : Fin 36) : checkNode36 u.val = true := by
  by_cases hlt : u.val < 24
  · exact allBelow_sound checkAll36_ok_lo u.val hlt
  · have hi := allBelow_sound checkAll36_ok_hi (u.val - 24) (by omega)
    have heq : 24 + (u.val - 24) = u.val := by omega
    rw [heq] at hi
    exact hi

theorem period36_dvd24 (u : Fin 36) : 0 < period36 u ∧ 24 % period36 u = 0 := by
  have h := checkNode36_ok u
  unfold checkNode36 at h
  simp only [u.isLt, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2⟩

theorem bit36_mod24 (u : Fin 36) (r : Nat) : bit36 u (r % 24) = bit36 u r := by
  unfold bit36
  have ⟨_, hdvd⟩ := period36_dvd24 u
  have hmod : (r % 24) % period36 u = r % period36 u := by
    have h24 : 24 = period36 u * (24 / period36 u) := by
      have := Nat.div_add_mod 24 (period36 u); omega
    conv => rhs; rw [← Nat.div_add_mod r 24]
    rw [h24, Nat.mul_assoc, Nat.mul_add_mod]
  rw [hmod]

theorem encodeState_mod24 (u : Fin 36) (r : Nat) (a b : Bool) :
    encodeState (period36 u) (r % 24) a b = encodeState (period36 u) r a b := by
  unfold encodeState
  have ⟨_, hdvd⟩ := period36_dvd24 u
  have hmod : (r % 24) % period36 u = r % period36 u := by
    have h24 : 24 = period36 u * (24 / period36 u) := by
      have := Nat.div_add_mod 24 (period36 u); omega
    conv => rhs; rw [← Nat.div_add_mod r 24]
    rw [h24, Nat.mul_assoc, Nat.mul_add_mod]
  rw [hmod]

/-- **Core Unbounded-Period / Arbitrary Right-Half Step (ChatGPT §1–§2):** -/
theorem right_half_predecessor_in_tree36 (x : Conf) (u : Fin 36)
    (hmatch : ∀ (r : Nat), step x (r : Int) = bit36 u r)
    (hno11 : (x 0 && step x 0) = false) :
    ∃ v : Fin 36,
      ((u.val = 35 ∧ v.val = 35) ∨ depth36 v = depth36 u + 1) ∧
      (∀ (r : Nat), x (r : Int) = bit36 v r) ∧
      x (-1) = head36 v := by
  have hp : 0 < period36 u := (period36_dvd24 u).1
  have hchk := checkNode36_ok u
  unfold checkNode36 at hchk
  simp only [u.isLt, ↓reduceDIte, Bool.and_eq_true] at hchk
  have hinj : ∀ z1 z2, z1 < 4 * period36 u → z2 < 4 * period36 u →
      Nat.testBit (imgMask36 u) z1 = true → Nat.testBit (imgMask36 u) z2 = true →
      invStep (period36 u) (mask36 u) z1 = invStep (period36 u) (mask36 u) z2 → z1 = z2 := by
    intro z1 z2 hz1 hz2 him1 him2 heq
    have h1 := allBelow_sound hchk.1.1.2 z1 hz1
    simp only [him1, ↓reduceIte] at h1
    have h2 := allBelow_sound h1 z2 hz2
    simp only [him2, heq, beq_self_eq_true, and_self, ↓reduceIte, beq_iff_eq] at h2
    exact h2
  have hs_in_img : ∀ r : Nat,
      Nat.testBit (imgMask36 u) (encodeState (period36 u) r (x (r : Int)) (x ((r + 1 : Nat) : Int))) = true := by
    intro r
    have hit := iterInvStep_conf x (period36 u) (mask36 u) hp hmatch 25 r
    rw [← hit]
    exact in_imgMask36 u _ (encodeState_lt (period36 u) (r + 25) hp _ _)
  have hs0_lt4 : encodeState (period36 u) 0 (x 0) (x 1) < 4 := by
    unfold encodeState
    simp only [Nat.zero_mod, Nat.mul_zero, Nat.zero_add]
    cases x 0 <;> cases x 1 <;> decide
  have hcov0 := allBelow_sound hchk.1.2 (encodeState (period36 u) 0 (x 0) (x 1)) hs0_lt4
  have hs0_im : Nat.testBit (imgMask36 u) (encodeState (period36 u) 0 (x 0) (x 1)) = true := hs_in_img 0
  simp only [hs0_im, ↓reduceIte, stateBitA_encode, stateBitB_encode] at hcov0
  have hno11_bit : ¬ (x 0 = true ∧ Nat.testBit (mask36 u) 0 = true) := by
    intro ⟨hx0t, hm0t⟩
    have hm0 := hmatch 0
    unfold bit36 at hm0
    simp only [Nat.zero_mod] at hm0
    rw [hm0t] at hm0
    change step x 0 = true at hm0
    rw [hx0t, hm0] at hno11
    cases hno11
  simp only [hno11_bit, ↓reduceIte, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hcov0
  rcases hcov0 with ⟨v, hv_mem, ⟨hvx0, hvx1⟩⟩
  have hkids := hchk.2
  rw [List.all_eq_true] at hkids
  have hvk := hkids v hv_mem
  simp only [Bool.and_eq_true] at hvk
  have hv_depth : (u.val = 35 ∧ v.val = 35) ∨ depth36 v = depth36 u + 1 := by
    have hd := hvk.1.1.1
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hd
    exact hd
  have hv_step_all : ∀ r : Nat,
      invStep (period36 u) (mask36 u) (encodeState (period36 u) (r + 1) (bit36 v (r + 1)) (bit36 v (r + 2))) =
        encodeState (period36 u) r (bit36 v r) (bit36 v (r + 1)) := by
    intro r
    have hmod24 : (r + 1) % 24 < 24 := Nat.mod_lt (r + 1) (by decide)
    have hsv := allBelow_sound hvk.1.1.2 ((r + 1) % 24) hmod24
    simp only [beq_iff_eq] at hsv
    have hcur_eq : bit36 v ((r + 1) % 24) = bit36 v (r + 1) := bit36_mod24 v (r + 1)
    have hnext_eq : bit36 v ((r + 1) % 24 + 1) = bit36 v (r + 2) := by
      rw [← bit36_mod24 v ((r + 1) % 24 + 1), ← bit36_mod24 v (r + 2)]
      congr 1; omega
    have hprev_eq : (if ((r + 1) % 24 = 0) then head36 v else bit36 v ((r + 1) % 24 - 1)) = bit36 v r := by
      by_cases h0 : (r + 1) % 24 = 0
      · simp only [h0, ↓reduceIte]
        unfold head36 bit36
        have ⟨hpv, hdvdv⟩ := period36_dvd24 v
        have hrmod : r % period36 v = period36 v - 1 := by
          have h24 : 24 = period36 v * (24 / period36 v) := by
            have := Nat.div_add_mod 24 (period36 v); omega
          have hr24 : r % 24 = 23 := by omega
          have h1 : r % period36 v = (r % 24) % period36 v := by
            conv => lhs; rw [← Nat.div_add_mod r 24]
            rw [h24, Nat.mul_assoc, Nat.mul_add_mod]
          rw [h1, hr24]
          have hlt : 23 % period36 v < period36 v := Nat.mod_lt 23 hpv
          have hadd : (23 % period36 v + 1) % period36 v = 0 := by
            have hdiv23 : 23 = period36 v * (23 / period36 v) + 23 % period36 v :=
              (Nat.div_add_mod 23 (period36 v)).symm
            have h24eq : (23 + 1) % period36 v = (23 % period36 v + 1) % period36 v := by
              conv => lhs; rw [hdiv23, Nat.add_assoc, Nat.mul_add_mod]
            rw [← h24eq]; exact hdvdv
          by_cases heq : 23 % period36 v + 1 = period36 v
          · omega
          · have hlt2 : 23 % period36 v + 1 < period36 v := by omega
            rw [Nat.mod_eq_of_lt hlt2] at hadd; omega
        rw [hrmod]
      · simp only [h0, ↓reduceIte]
        rw [← bit36_mod24 v ((r + 1) % 24 - 1), ← bit36_mod24 v r]
        congr 1; omega
    have hu_eq : bit36 u ((r + 1) % 24) = bit36 u (r + 1) := bit36_mod24 u (r + 1)
    change ((if (r + 1) % 24 = 0 then head36 v else bit36 v ((r + 1) % 24 - 1)) ^^
      (bit36 v ((r + 1) % 24) || bit36 v ((r + 1) % 24 + 1))) = bit36 u ((r + 1) % 24) at hsv
    rw [hprev_eq, hcur_eq, hnext_eq, hu_eq] at hsv
    rw [invStep_encode (period36 u) (mask36 u) r hp]
    congr 1
    change (bit36 v r ^^ (bit36 v (r + 1) || bit36 v (r + 2))) =
      Nat.testBit (mask36 u) ((r + 1) % period36 u) at hsv
    rw [← hsv]
    cases bit36 v r <;> cases (bit36 v (r + 1) || bit36 v (r + 2)) <;> rfl
  have hv_in_img : ∀ r : Nat,
      Nat.testBit (imgMask36 u) (encodeState (period36 u) r (bit36 v r) (bit36 v (r + 1))) = true := by
    intro r
    have hrm := allBelow_sound hvk.1.2 (r % 24) (Nat.mod_lt r (by decide))
    have hb1 : bit36 v (r % 24) = bit36 v r := bit36_mod24 v r
    have hb2 : bit36 v (r % 24 + 1) = bit36 v (r + 1) := by
      rw [← bit36_mod24 v (r % 24 + 1), ← bit36_mod24 v (r + 1)]
      congr 1; omega
    rw [hb1, hb2, encodeState_mod24 u r] at hrm
    exact hrm
  have hstate_eq : ∀ r : Nat,
      encodeState (period36 u) r (x (r : Int)) (x ((r + 1 : Nat) : Int)) =
        encodeState (period36 u) r (bit36 v r) (bit36 v (r + 1)) := by
    intro r
    induction r with
    | zero =>
      change encodeState (period36 u) 0 (x 0) (x 1) =
        encodeState (period36 u) 0 (bit36 v 0) (bit36 v 1)
      rw [hvx0, hvx1]
    | succ r ih =>
      apply hinj _ _ (encodeState_lt _ _ hp _ _) (encodeState_lt _ _ hp _ _)
        (hs_in_img (r + 1)) (hv_in_img (r + 1))
      rw [invStep_conf x (period36 u) (mask36 u) hp r (hmatch (r + 1)), hv_step_all r, ih]
  have hright : ∀ (r : Nat), x (r : Int) = bit36 v r := by
    intro r
    have heq := congrArg stateBitA (hstate_eq r)
    rw [stateBitA_encode, stateBitA_encode] at heq
    exact heq
  have hhead : x (-1) = head36 v := by
    have hstep0 := hmatch 0
    unfold step rule at hstep0
    have h0sub : ((0 : Nat) : Int) - 1 = -1 := by omega
    have h0add : ((0 : Nat) : Int) + 1 = 1 := by omega
    rw [h0sub, h0add] at hstep0
    have hsv0 := allBelow_sound hvk.1.1.2 0 (by decide)
    simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hsv0
    change (head36 v ^^ (bit36 v 0 || bit36 v 1)) = bit36 u 0 at hsv0
    change xor (x (-1)) (x 0 || x 1) = bit36 u 0 at hstep0
    rw [hvx0, hvx1, ← hsv0] at hstep0
    cases h1 : x (-1) <;> cases h2 : head36 v <;> cases h3 : (bit36 v 0 || bit36 v 1) <;>
      simp [h1, h2, h3] at hstep0 ⊢
  exact ⟨v, hv_depth, hright, hhead⟩

/-- **Headline Theorem (ChatGPT §1–§2 Complete 36-Row Arbitrary Right-Half Ancestry):** -/
theorem right_half_no11_vacuum_ancestry_complete :
    ∀ (m : Nat) (x : Conf),
      No11For x m →
      (∀ (r : Nat), evol x m (r : Int) = false) →
      ∃ u : Fin 36,
        (∀ (r : Nat), x (r : Int) = bit36 u r) ∧
        (u.val < 35 → depth36 u ≤ m ∧ depth36 u ≤ 28) := by
  intro m
  induction m with
  | zero =>
    intro x _ hvac
    refine ⟨⟨35, by decide⟩, ?_, fun h => by simp at h⟩
    intro r
    have hr : x (r : Int) = false := hvac r
    rw [hr, bit36_vac]
  | succ m ih =>
    intro x hno11 hvac
    have hno11' : No11For (step x) m := by
      intro t ht
      rw [evol_step_comm, evol_step_comm]
      exact hno11 (t + 1) (by omega)
    have hvac' : ∀ (r : Nat), evol (step x) m (r : Int) = false := by
      intro r; rw [evol_step_comm]; exact hvac r
    have ⟨u, hu_match, hu_depth⟩ := ih (step x) hno11' hvac'
    have ⟨v, hv_step, hv_match, _⟩ :=
      right_half_predecessor_in_tree36 x u hu_match (hno11 0 (by omega))
    refine ⟨v, hv_match, ?_⟩
    intro hvlt
    rcases hv_step with ⟨_, hv35⟩ | hinc
    · omega
    · have hdepth_le28 : depth36 v ≤ 28 := by
        unfold depth36
        simp only [hvlt, ↓reduceDIte]
        exact (node_meta ⟨v.val, hvlt⟩).2.1
      by_cases hult : u.val < 35
      · have ⟨hum, _⟩ := hu_depth hult
        exact ⟨by omega, hdepth_le28⟩
      · have hu35val : u.val = 35 := by have := u.isLt; omega
        have hu35 : u = ⟨35, by decide⟩ := Fin.ext hu35val
        subst hu35
        have hd0 : depth36 ⟨35, by decide⟩ = 0 := rfl
        rw [hd0] at hinc
        exact ⟨by omega, hdepth_le28⟩

/-- **Headline Corollary (ChatGPT §2 — No First Right Extinction After Tick 28):** -/
theorem no_first_right_extinction_after_28 (x : Conf) (m : Nat)
    (hno11 : No11For x m)
    (hvac : ∀ (r : Nat), evol x m (r : Int) = false)
    (hnonzero : ∀ t, t < m → ∃ (r : Nat), evol x t (r : Int) = true) :
    m ≤ 28 := by
  suffices h : ∀ (k : Nat) (y : Conf),
      No11For y k →
      (∀ (r : Nat), evol y k (r : Int) = false) →
      (∀ t, t < k → ∃ (r : Nat), evol y t (r : Int) = true) →
      ∃ u : Fin 36, depth36 u = k ∧ (∀ (r : Nat), y (r : Int) = bit36 u r) by
    have ⟨u, hdu, _⟩ := h m x hno11 hvac hnonzero
    by_cases hult : u.val < 35
    · have hle : depth36 u ≤ 28 := by
        unfold depth36; simp only [hult, ↓reduceDIte]; exact (node_meta ⟨u.val, hult⟩).2.1
      omega
    · have hu35val : u.val = 35 := by have := u.isLt; omega
      have hu35 : u = ⟨35, by decide⟩ := Fin.ext hu35val
      subst hu35
      have hd0 : depth36 ⟨35, by decide⟩ = 0 := rfl
      rw [hd0] at hdu
      omega
  intro k
  induction k with
  | zero =>
    intro y _ hyvac _
    exact ⟨⟨35, by decide⟩, rfl, fun r => by
      have hr : y (r : Int) = false := hyvac r
      rw [hr, bit36_vac]⟩
  | succ k ih =>
    intro y hny hyvac hynz
    have hny' : No11For (step y) k := by
      intro t ht; rw [evol_step_comm, evol_step_comm]; exact hny (t + 1) (by omega)
    have hyvac' : ∀ (r : Nat), evol (step y) k (r : Int) = false := by
      intro r; rw [evol_step_comm]; exact hyvac r
    have hynz' : ∀ t, t < k → ∃ (r : Nat), evol (step y) t (r : Int) = true := by
      intro t ht; have ⟨r, hr⟩ := hynz (t + 1) (by omega); exact ⟨r, by rw [evol_step_comm]; exact hr⟩
    have ⟨u, hdu, hum⟩ := ih (step y) hny' hyvac' hynz'
    have ⟨v, hvstep, hvm, _⟩ := right_half_predecessor_in_tree36 y u hum (hny 0 (by omega))
    rcases hvstep with ⟨_, hv35⟩ | hinc
    · exfalso
      have ⟨r, hr⟩ := hynz 0 (by omega)
      have hv0 := hvm r
      have hv_eq : v = ⟨35, by decide⟩ := Fin.ext hv35
      rw [hv_eq, bit36_vac] at hv0
      have hr' : y (r : Int) = true := hr
      rw [hr'] at hv0; cases hv0
    · exact ⟨v, by omega, hvm⟩

/-- **Headline Theorem (ChatGPT §3 — Eventual Zero Head Forces Tree Membership):** -/
theorem eventual_zero_head_in_tree36 (x : Conf) (N : Nat)
    (hno11 : No11From x 0)
    (heventual : ∀ t, N ≤ t → evol x t (-1) = false) :
    ∃ u : Fin 36, ∀ (r : Nat), x (r : Int) = bit36 u r := by
  have hvacN : ∀ (r : Nat), evol x N (r : Int) = false := by
    apply all_white_head_forces_vacuum_right (evol x N)
    · exact fun t _ => by
        rw [← evol_add, ← evol_add]
        exact hno11 (N + t) (Nat.zero_le _)
    · intro t
      rw [← evol_add]
      exact heventual (N + t) (by omega)
  have ⟨u, hum, _⟩ := right_half_no11_vacuum_ancestry_complete N x
    (no11For_of_from hno11 (Nat.zero_le 0)) hvacN
  exact ⟨u, hum⟩

/-! ### Part IV: Unconditional 9-Tick Checkerboard Shield & Short Minimal Forbidden Head Words -/

/-- Fast single-word bitwise Rule 30 right-half step (output width `k` from input width `k + 1`). -/
def simRightStepFast (hBit : Bool) (row : Nat) (k : Nat) : Nat :=
  let left := (row <<< 1) ||| (if hBit then 1 else 0)
  (left ^^^ (row ||| (row >>> 1))) % (2 ^ k)

theorem testBit_simRightStepFast (hBit : Bool) (row k i : Nat) (hi : i < k) :
    Nat.testBit (simRightStepFast hBit row k) i =
      xor (if i == 0 then hBit else Nat.testBit row (i - 1))
          (Nat.testBit row i || Nat.testBit row (i + 1)) := by
  unfold simRightStepFast
  rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftRight, Nat.add_comm 1 i]
  congr 1
  cases i with
  | zero =>
    simp only [beq_self_eq_true, ↓reduceIte, Nat.testBit_shiftLeft]
    cases hBit <;> simp
  | succ m =>
    have hne : (m + 1 == 0) = false := rfl
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, Nat.testBit_shiftLeft]
    have hge : 1 ≤ m + 1 := by omega
    have hif0 : Nat.testBit (if hBit then 1 else 0) (m + 1) = false := by
      cases hBit
      · simp
      · simp only [↓reduceIte]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hlt : 1 < 2 ^ (m + 1) := by
          have : 2 ≤ 2 ^ (m + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos m; omega
          omega
        rw [Nat.div_eq_of_lt hlt]; rfl
    rw [hif0, Bool.or_false, decide_eq_true hge, Bool.true_and]

theorem simRightStepFast_sound (c : Conf) (k w : Nat) (hkw : k + 1 ≤ w) :
    simRightStepFast (c (-1)) (packRight c w) k = packRight (step c) k := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · rw [testBit_simRightStepFast _ _ _ _ hi, testBit_packRight (step c) k i hi]
    rw [testBit_packRight c w i (by omega), testBit_packRight c w (i + 1) (by omega)]
    unfold step rule
    have hr1 : (i : Int) + 1 = ((i + 1 : Nat) : Int) := by omega
    rw [hr1]
    cases i with
    | zero => rfl
    | succ m =>
      have hne : (m + 1 == 0) = false := rfl
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
      rw [testBit_packRight c w m (by omega)]
      have hl : ((m + 1 : Nat) : Int) - 1 = (m : Int) := by omega
      rw [hl]
  · have hge : k ≤ i := by omega
    have hlt1 : simRightStepFast (c (-1)) (packRight c w) k < 2 ^ k := by
      unfold simRightStepFast
      exact Nat.mod_lt _ (Nat.two_pow_pos k)
    have htb1 : Nat.testBit (simRightStepFast (c (-1)) (packRight c w) k) i = false := by
      have hlt2 : simRightStepFast (c (-1)) (packRight c w) k < 2 ^ i :=
        Nat.lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by decide) hge)
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt2]; rfl
    rw [htb1, testBit_packRight_ge (step c) k i hge]

def simConstOne : Nat → Nat → Nat → Nat
  | 0, row, _ => row
  | n + 1, row, w => simConstOne n (simRightStepFast true row (w - 1)) (w - 1)

theorem simConstOne_sound :
    ∀ (n w : Nat) (c : Conf),
      n ≤ w →
      (∀ t, t < n → evol c t (-1) = true) →
      simConstOne n (packRight c w) w = packRight (evol c n) (w - n)
  | 0, w, c, _, _ => by simp [simConstOne, evol]
  | n + 1, w, c, hnw, h1 => by
    unfold simConstOne
    have hstep0 : simRightStepFast true (packRight c w) (w - 1) = packRight (step c) (w - 1) := by
      have h0 := h1 0 (by omega)
      rw [← h0]
      exact simRightStepFast_sound c (w - 1) w (by omega)
    rw [hstep0]
    have h1' : ∀ t, t < n → evol (step c) t (-1) = true := by
      intro t ht; rw [evol_step_comm]; exact h1 (t + 1) (by omega)
    have ih := simConstOne_sound n (w - 1) (step c) (by omega) h1'
    rw [ih, evol_step_comm]
    congr 1; omega

def checkShield9 : Bool :=
  allBits (fun mask =>
    let out := simConstOne 9 mask 11
    (Nat.testBit out 0 == false) && (Nat.testBit out 1 == true)) 11 0

theorem checkShield9_ok : checkShield9 = true := by decide

/-- **Headline Theorem (Unconditional 9-Tick Checkerboard Shield — ZERO `no11` assumption!):**
    For EVERY bi-infinite Rule 30 configuration `c`, 9 consecutive black boundary ticks at `-1`
    uniquely lock `(evol c 9 0, evol c 9 1) = (false, true)`. -/
theorem checkerboard_shield_9 (c : Conf)
    (h1 : ∀ t, t < 9 → evol c t (-1) = true) :
    evol c 9 0 = false ∧ evol c 9 1 = true := by
  have hchk := allBits_sound _ 11 0 checkShield9_ok (packRight c 11) (packRight_lt c 11)
  simp only [Nat.zero_add, Bool.and_eq_true, beq_iff_eq] at hchk
  rw [simConstOne_sound 9 11 c (by decide) h1] at hchk
  have h0 := testBit_packRight (evol c 9) 2 0 (by decide)
  have h1' := testBit_packRight (evol c 9) 2 1 (by decide)
  rw [h0, h1'] at hchk
  exact hchk

theorem checkerboard_pair_absorbs (c : Conf)
    (hm1 : c (-1) = true) (h0 : c 0 = false) (h1 : c 1 = true) :
    step c 0 = false ∧ step c 1 = true := by
  unfold step rule
  constructor
  · simp [hm1, h0, h1]
  · simp [h0, h1]

theorem checkerboard_pair_persists :
    ∀ (k : Nat) (c : Conf),
      c 0 = false → c 1 = true →
      (∀ t, t < k → evol c t (-1) = true) →
      evol c k 0 = false ∧ evol c k 1 = true
  | 0, c, h0, h1, _ => ⟨h0, h1⟩
  | k + 1, c, h0, h1, hall => by
    have ⟨h0', h1'⟩ := checkerboard_pair_absorbs c (hall 0 (by omega)) h0 h1
    have hall' : ∀ t, t < k → evol (step c) t (-1) = true := by
      intro t ht; rw [evol_step_comm]; exact hall (t + 1) (by omega)
    have ih := checkerboard_pair_persists k (step c) h0' h1' hall'
    rw [evol_step_comm] at ih
    exact ih

/-- **Headline Infinite-Family Theorem (Unconditional `9m`-Tick Checkerboard Shield):**
    For EVERY `m : Nat` and EVERY bi-infinite Rule 30 configuration `c` (NO `no11` needed!),
    `9 * m` consecutive black ticks at `-1` lock the entire `2 * m`-cell right checkerboard:
    `∀ j < m, evol c (9 * m) (2 * j) = false ∧ evol c (9 * m) (2 * j + 1) = true`. -/
theorem checkerboard_shield_9m :
    ∀ (m : Nat) (c : Conf),
      (∀ t, t < 9 * m → evol c t (-1) = true) →
      ∀ (j : Nat), j < m →
        evol c (9 * m) ((2 * j : Nat) : Int) = false ∧
        evol c (9 * m) ((2 * j + 1 : Nat) : Int) = true
  | 0, _, _, _, hj => by omega
  | m + 1, c, hall, j, hj => by
    have ⟨h9_0, h9_1⟩ := checkerboard_shield_9 c (fun t ht => hall t (by omega))
    have hrem_h : ∀ t, t < 9 * m → evol (evol c 9) t (-1) = true := by
      intro t ht; rw [← evol_add]; exact hall (9 + t) (by omega)
    have hpers : ∀ t, t ≤ 9 * m →
        evol (evol c 9) t 0 = false ∧ evol (evol c 9) t 1 = true := by
      intro t ht
      exact checkerboard_pair_persists t (evol c 9) h9_0 h9_1 (fun s hs => hrem_h s (by omega))
    have htot : evol c (9 * (m + 1)) = evol (evol c 9) (9 * m) := by
      rw [← evol_add]; congr 1; omega
    cases j with
    | zero =>
      rw [htot]
      exact hpers (9 * m) (Nat.le_refl _)
    | succ j' =>
      have hshift_h : ∀ t, t < 9 * m → evol (shift 2 (evol c 9)) t (-1) = true := by
        intro t ht
        rw [evol_shift]
        unfold shift
        have : (-1 : Int) + 2 = 1 := by omega
        rw [this]
        exact (hpers t (by omega)).2
      have ih := checkerboard_shield_9m m (shift 2 (evol c 9)) hshift_h j' (by omega)
      rw [evol_shift] at ih
      unfold shift at ih
      rw [htot]
      have h1 : ((2 * j' : Nat) : Int) + 2 = ((2 * (j' + 1) : Nat) : Int) := by omega
      have h2 : ((2 * j' + 1 : Nat) : Int) + 2 = ((2 * (j' + 1) + 1 : Nat) : Int) := by omega
      rw [h1, h2] at ih
      exact ih

/-- 8-tick shield: after `1^8`, `(x_8 0, x_8 1) ≠ (false, false)` unconditionally! -/
def checkShield8No00 : Bool :=
  allBits (fun mask =>
    let out := simConstOne 8 mask 10
    (Nat.testBit out 0 == true) || (Nat.testBit out 1 == true)) 10 0

theorem checkShield8No00_ok : checkShield8No00 = true := by decide

/-- **Headline Theorem (`1^8 00` Unconditionally Forbidden under `no11`):** -/
theorem no_1_8_00 (c : Conf)
    (hno11 : No11For c 10)
    (h1 : ∀ t, t < 8 → evol c t (-1) = true)
    (h8 : evol c 8 (-1) = false)
    (h9 : evol c 9 (-1) = false) :
    False := by
  have hzero2 : ∀ (r : Nat), r < 2 → evol c 8 (r : Int) = false := by
    apply white_head_run_forces_right_zero_prefix 2 (evol c 8)
    · intro t ht
      rw [← evol_add, ← evol_add]
      exact hno11 (8 + t) (by omega)
    · intro t ht
      rw [← evol_add]
      cases t with
      | zero => exact h8
      | succ t' =>
        have ht0 : t' = 0 := by omega
        subst ht0; exact h9
  have hchk := allBits_sound _ 10 0 checkShield8No00_ok (packRight c 10) (packRight_lt c 10)
  simp only [Nat.zero_add, Bool.or_eq_true, beq_iff_eq] at hchk
  rw [simConstOne_sound 8 10 c (by decide) h1] at hchk
  rw [testBit_packRight (evol c 8) 2 0 (by decide),
      testBit_packRight (evol c 8) 2 1 (by decide)] at hchk
  have h00 := hzero2 0 (by decide)
  have h01 := hzero2 1 (by decide)
  rcases hchk with h | h
  · rw [h00] at h; cases h
  · rw [h01] at h; cases h

/-- Generic finite-cone verifier for exact short minimal forbidden head words under `no11`. -/
def simHeadWord : List Bool → Nat → Nat → Bool
  | [], _, _ => true
  | h :: rest, row, w =>
    if Nat.testBit row 0 && !h then false
    else
      match rest with
      | [] => true
      | _ => simHeadWord rest (simRightStepFast h row (w - 1)) (w - 1)

theorem simHeadWord_sound :
    ∀ (hs : List Bool) (c : Conf),
      No11For c hs.length →
      (∀ t (ht : t < hs.length), evol c t (-1) = hs[t]) →
      simHeadWord hs (packRight c hs.length) hs.length = true
  | [], _, _, _ => rfl
  | h :: rest, c, hno11, hhead => by
    unfold simHeadWord
    have h0 : evol c 0 (-1) = h := hhead 0 (by simp)
    have hno0 : (c 0 && step c 0) = false := hno11 0 (by simp)
    have htb0 : Nat.testBit (packRight c (h :: rest).length) 0 = c 0 :=
      testBit_packRight c (h :: rest).length 0 (by simp)
    rw [htb0]
    have hnotbad : (c 0 && !h) = false := by
      cases hh : h
      · rw [hh] at h0
        have hc0 := zero_mask_white_head_forces_white_center c hno0 h0
        simp [hc0]
      · simp
    rw [hnotbad]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases rest with
    | nil => rfl
    | cons h2 rest2 =>
      have hlen : (h :: h2 :: rest2).length - 1 = (h2 :: rest2).length := rfl
      rw [hlen]
      have hstep : simRightStepFast h (packRight c (h :: h2 :: rest2).length) (h2 :: rest2).length =
          packRight (step c) (h2 :: rest2).length := by
        rw [← h0]
        exact simRightStepFast_sound c (h2 :: rest2).length (h :: h2 :: rest2).length (by simp)
      rw [hstep]
      apply simHeadWord_sound (h2 :: rest2) (step c)
      · intro t ht
        rw [evol_step_comm, evol_step_comm]
        exact hno11 (t + 1) (by simp at ht ⊢; omega)
      · intro t ht
        rw [evol_step_comm]
        exact hhead (t + 1) (by simp at ht ⊢; omega)

def headWordForbidden (hs : List Bool) : Bool :=
  allBits (fun mask => !simHeadWord hs mask hs.length) hs.length 0

theorem headWordForbidden_sound (hs : List Bool) (hforb : headWordForbidden hs = true)
    (c : Conf) (hno11 : No11For c hs.length)
    (hhead : ∀ t (ht : t < hs.length), evol c t (-1) = hs[t]) :
    False := by
  have hchk := allBits_sound _ hs.length 0 hforb (packRight c hs.length) (packRight_lt c hs.length)
  simp only [Nat.zero_add] at hchk
  have hsim := simHeadWord_sound hs c hno11 hhead
  rw [hsim] at hchk
  cases hchk

/-- **Unique shortest minimal forbidden head word (`0010000`, length 7, zero warm-up ticks).** -/
theorem no_0010000 (c : Conf)
    (hno11 : No11For c 7)
    (hhead : ∀ t (ht : t < 7), evol c t (-1) = [false, false, true, false, false, false, false][t]) :
    False :=
  headWordForbidden_sound [false, false, true, false, false, false, false] (by decide) c hno11 hhead

/-- **Exact sharp length-8 minimal forbidden head word (`01100000`, zero warm-up ticks).** -/
theorem no_01100000 (c : Conf)
    (hno11 : No11For c 8)
    (hhead : ∀ t (ht : t < 8), evol c t (-1) = [false, true, true, false, false, false, false, false][t]) :
    False :=
  headWordForbidden_sound [false, true, true, false, false, false, false, false] (by decide) c hno11 hhead

/-- **Exact sharp length-8 minimal forbidden head word (`11001000`, zero warm-up ticks).** -/
theorem no_11001000 (c : Conf)
    (hno11 : No11For c 8)
    (hhead : ∀ t (ht : t < 8), evol c t (-1) = [true, true, false, false, true, false, false, false][t]) :
    False :=
  headWordForbidden_sound [true, true, false, false, true, false, false, false] (by decide) c hno11 hhead

/-- **Exact sharp length-9 alternating forbidden head word (`010101010`, zero warm-up ticks).** -/
theorem no_010101010 (c : Conf)
    (hno11 : No11For c 9)
    (hhead : ∀ t (ht : t < 9), evol c t (-1) = [false, true, false, true, false, true, false, true, false][t]) :
    False :=
  headWordForbidden_sound [false, true, false, true, false, true, false, true, false] (by decide) c hno11 hhead


/-- **Local Checkerboard-Prefix Lemma (NO `no11` needed):**
    A right prefix `010` at time `t + 1` unconditionally forces `c (-1) = true`. -/
theorem prefix_010_forces_black_head (c : Conf)
    (h0 : step c 0 = false) (h1 : step c 1 = true) (h2 : step c 2 = false) :
    c (-1) = true := by
  unfold step rule at h0 h1 h2
  cases hm1 : c (-1) <;> cases hc0 : c 0 <;> cases hc1 : c 1 <;>
    cases hc2 : c 2 <;> cases hc3 : c 3 <;> simp [hm1, hc0, hc1, hc2, hc3] at h0 h1 h2 ⊢

/-- **Local Checkerboard-Prefix Obstruction under `no11`:**
    A right prefix `1010` at time `t + 1` is impossible when `(c 0 && step c 0) = false`. -/
theorem no_prefix_1010_under_no11 (c : Conf)
    (hno11 : (c 0 && step c 0) = false)
    (h0 : step c 0 = true) (h1 : step c 1 = false)
    (h2 : step c 2 = true) (h3 : step c 3 = false) :
    False := by
  unfold step rule at hno11 h0 h1 h2 h3
  cases hm1 : c (-1) <;> cases hc0 : c 0 <;> cases hc1 : c 1 <;>
    cases hc2 : c 2 <;> cases hc3 : c 3 <;> cases hc4 : c 4 <;>
    simp [hm1, hc0, hc1, hc2, hc3, hc4] at hno11 h0 h1 h2 h3

end Ruliology.CellularAutomata.Rule30ZeroMaskVacuumAncestry
