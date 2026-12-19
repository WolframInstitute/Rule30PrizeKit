module

public import Ruliology.CellularAutomata.Rule30OddEdgePeriods
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Exact checkerboard normal form and padding conjugacy for Rule 30

1. **Algebraic padding conjugacy (odd bit-streams / 2-adics and odd naturals):**
   On odd right-edge bit-streams (`x 0 = true`), the alternating collar-pad
   `pad x` (`w 0 = true`, `w 1 = !(x 1)`, `w (j + 2) = x (j + 1)`) commutes
   identically with the moving right-edge Rule 30 map `phi` (`pad_phi_comm`),
   with trim inverse `trim` on the sector `A = {w | w 1 ≠ w 2}` (`trim_pad`,
   `pad_trim`, `trim_phi_comm`). The map `phi` is bijective on odd bit-streams
   (`phi_bijective_odd`), and the entire odd 2-adic space splits disjointly into
   the conjugate layers `padIter k C` over the primitive sector
   `C = {z | z 0 = true ∧ z 1 = z 2}` together with the exceptional alternating
   2-cycle `{altA, altB}` (`1/3` and `-1/3`), which both `phi` and `pad` swap
   (`odd_bitstream_decomposition`).

   On odd natural numbers, `padNat z = 2 * z + 1 - 2 * (z.testBit 1).toNat`
   commutes with `phiNat z = z ^^^ ((z <<< 1) ||| (z <<< 2))`
   (`padNat_phiNat_comm`), every odd `z : Nat` decomposes uniquely as
   `padNatIter k c` with `c` primitive (`nat_normal_form_unique`), and the collar
   depth `k = collarDepth z` is a conserved dynamical invariant
   (`collarDepth_phiNat`). In particular, the singleton `z = 1` stays in `C`
   forever while every nontrivial padding stays outside `C` (`singleton_vs_padded`).

2. **Physical checkerboard completion quotient and exact fibers:**
   Completing any nonzero finite row `(X, R)` with the stationary checkerboard
   matching `X (R - 1)` commutes with physical Rule 30 (`complete_evol_comm`).
   Every left-vacuum / right-checkerboard interface `Y` with rightmost
   discrepancy `D` has fiber `{truncate Y R | R ≥ D + 2}` (`exact_fiber_iff`).
   Any two finite rows in the same fiber agree on the entire half-line
   `x < min R R' + t` at every tick `t` (`fiber_agree_halfline`), and every
   singleton fiber member (`R ≥ 0`) shares the exact singleton center column
   for all `t ≥ 0` (`fiber_singleton_center_eq`). In the parity gauge
   `e = Y ⊕ B`, defects obey `e'(x) = e(x - 1) ⊕ (!Y(x) ∧ !Y(x + 1))`
   (`defect_parity_gauge`).

3. **Modular conjugacy and Rule 90 control:**
   For every `n ≥ 2`, `padNat` induces a bijection from odd residues `mod 2^n`
   onto `{w < 2^(n+1) | odd w ∧ w_1 ≠ w_2}` intertwining `phiMod n` and
   `phiMod (n + 1)` (`padNat_phiMod_comm`, `padNat_mod_bijection`). By contrast,
   Rule 90's moving-right map fails this collar conjugacy at `z = 1`
   (`rule90_no_collar_conjugacy`).

Partial structural result; no prize problem is claimed.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30CheckerboardNormalForm

set_option autoImplicit false

open Rule30Jen (rule)
open Rule30Realization (evol seed)
open Rule30GateClocks (step)
open Rule30OddEdgePeriods (gates packed_step I2)

/-! ## Part 1: Algebraic normal form on odd bit-streams and odd naturals -/

/-- Moving right-edge Rule 30 map on infinite bit-streams (`Nat → Bool`). -/
def phi (x : Nat → Bool) : Nat → Bool := step gates x

/-- Alternating right-collar padding `P` on bit-streams. -/
def pad (x : Nat → Bool) : Nat → Bool
  | 0 => true
  | 1 => !(x 1)
  | j + 2 => x (j + 1)

/-- One-bit collar trimming `T` on bit-streams. -/
def trim (w : Nat → Bool) : Nat → Bool
  | 0 => true
  | j + 1 => w (j + 2)

/-- Iterated padding `P^k`. -/
def padIter : Nat → (Nat → Bool) → (Nat → Bool)
  | 0, x => x
  | k + 1, x => pad (padIter k x)

/-- Primitive sector `C = {z | z 0 = true ∧ z 1 = z 2}`. -/
def Primitive (x : Nat → Bool) : Prop := x 0 = true ∧ x 1 = x 2

/-- The two perpetually alternating odd 2-adic points (`1/3` and `-1/3`). -/
def altA : Nat → Bool
  | 0 => true
  | j + 1 => decide (j % 2 = 0)

def altB : Nat → Bool
  | 0 => true
  | j + 1 => decide (j % 2 = 1)

theorem phi_zero (x : Nat → Bool) : phi x 0 = x 0 := by
  simp [phi, step, gates]

theorem phi_one (x : Nat → Bool) : phi x 1 = xor (x 1) (x 0) := by
  simp [phi, step, gates]

theorem phi_add_two (x : Nat → Bool) (j : Nat) :
    phi x (j + 2) = xor (x (j + 2)) (x (j + 1) || x j) := by
  simp [phi, step, gates]

/-- Exact padding conjugacy `P ∘ Φ = Φ ∘ P` on all odd bit-streams. -/
theorem pad_phi_comm (x : Nat → Bool) (hx : x 0 = true) :
    pad (phi x) = phi (pad x) := by
  funext j
  rcases j with _ | _ | _ | j
  · simp [pad, phi_zero]
  · simp [pad, phi_one, hx]
  · simp [pad, phi_one, phi_add_two, hx]
  · rcases j with _ | j
    · simp only [pad, phi_add_two, hx]
      cases x 1 <;> cases x 2 <;> rfl
    · simp [pad, phi_add_two]

theorem trim_pad (x : Nat → Bool) (hx : x 0 = true) : trim (pad x) = x := by
  funext j
  cases j with
  | zero => exact hx.symm
  | succ j => rfl

theorem pad_trim (w : Nat → Bool) (hw0 : w 0 = true) (hw12 : w 1 ≠ w 2) :
    pad (trim w) = w := by
  funext j
  rcases j with _ | _ | j
  · exact hw0.symm
  · simp only [pad, trim]
    cases h1 : w 1 <;> cases h2 : w 2 <;> simp_all
  · rfl

theorem pad_injective {x y : Nat → Bool} (hx : x 0 = true) (hy : y 0 = true)
    (h : pad x = pad y) : x = y := by
  have := congrArg trim h
  rwa [trim_pad x hx, trim_pad y hy] at this

theorem trim_phi_comm (w : Nat → Bool) (hw0 : w 0 = true) (hw12 : w 1 ≠ w 2) :
    trim (phi w) = phi (trim w) := by
  have h0 : trim w 0 = true := rfl
  have h := pad_phi_comm (trim w) h0
  rw [pad_trim w hw0 hw12] at h
  have h' := congrArg trim h
  rw [trim_pad (phi (trim w)) (by rw [phi_zero]; exact h0)] at h'
  exact h'.symm

/-- Explicit triangular inverse of `phi` on bit-streams. -/
def phiInv (y : Nat → Bool) : Nat → Bool
  | 0 => y 0
  | 1 => xor (y 1) (y 0)
  | j + 2 => xor (y (j + 2)) (phiInv y (j + 1) || phiInv y j)

theorem phi_phiInv (y : Nat → Bool) : phi (phiInv y) = y := by
  funext j
  rcases j with _ | _ | j
  · rw [phi_zero]; rfl
  · rw [phi_one]; simp only [phiInv]
    cases y 0 <;> cases y 1 <;> rfl
  · rw [phi_add_two]; simp only [phiInv]
    cases y (j + 2) <;> cases (phiInv y (j + 1) || phiInv y j) <;> rfl

theorem phiInv_phi (x : Nat → Bool) : phiInv (phi x) = x := by
  funext j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rcases j with _ | _ | j
    · simp [phiInv, phi_zero]
    · simp only [phiInv, phi_one, phi_zero]
      cases x 0 <;> cases x 1 <;> rfl
    · simp only [phiInv, phi_add_two, ih (j + 1) (by omega), ih j (by omega)]
      cases x (j + 2) <;> cases (x (j + 1) || x j) <;> rfl

/-- `phi` is a bijection on odd bit-streams. -/
theorem phi_bijective_odd :
    (∀ x, x 0 = true → phi x 0 = true) ∧
    (∀ x y, phi x = phi y → x = y) ∧
    (∀ y, y 0 = true → ∃ x, x 0 = true ∧ phi x = y) := by
  refine ⟨fun x h => by rw [phi_zero]; exact h, fun x y h => ?_,
    fun y hy => ⟨phiInv y, hy, phi_phiInv y⟩⟩
  have := congrArg phiInv h
  rwa [phiInv_phi, phiInv_phi] at this

theorem alt_swap :
    phi altA = altB ∧ phi altB = altA ∧ pad altA = altB ∧ pad altB = altA := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext j
    rcases j with _ | _ | j
    · rw [phi_zero]; rfl
    · rw [phi_one]; rfl
    · cases j with
      | zero => rw [phi_add_two]; rfl
      | succ k =>
        rw [phi_add_two]
        simp only [altA, altB]
        have he1 : (k + 2) % 2 = 0 ↔ k % 2 = 0 := by omega
        have he2 : (k + 1) % 2 = 0 ↔ ¬ (k % 2 = 0) := by omega
        have he3 : (k + 2) % 2 = 1 ↔ ¬ (k % 2 = 0) := by omega
        simp only [he1, he2, he3, decide_not]
        cases decide (k % 2 = 0) <;> rfl
  · funext j
    rcases j with _ | _ | j
    · rw [phi_zero]; rfl
    · rw [phi_one]; rfl
    · cases j with
      | zero => rw [phi_add_two]; rfl
      | succ k =>
        rw [phi_add_two]
        simp only [altA, altB]
        have he1 : (k + 2) % 2 = 1 ↔ k % 2 = 1 := by omega
        have he2 : (k + 1) % 2 = 1 ↔ ¬ (k % 2 = 1) := by omega
        have he3 : (k + 2) % 2 = 0 ↔ ¬ (k % 2 = 1) := by omega
        simp only [he1, he2, he3, decide_not]
        cases decide (k % 2 = 1) <;> rfl
  · funext j
    rcases j with _ | _ | j
    · rfl
    · rfl
    · simp only [pad, altA, altB]
      have : j % 2 = 0 ↔ (j + 1) % 2 = 1 := by omega
      simp only [this]
  · funext j
    rcases j with _ | _ | j
    · rfl
    · rfl
    · simp only [pad, altA, altB]
      have : j % 2 = 1 ↔ (j + 1) % 2 = 0 := by omega
      simp only [this]

private theorem padIter_zero_bit (k : Nat) (x : Nat → Bool) (hx : x 0 = true) :
    padIter k x 0 = true := by
  induction k with
  | zero => exact hx
  | succ k _ => rfl

theorem padIter_phi_comm (k : Nat) (x : Nat → Bool) (hx : x 0 = true) :
    padIter k (phi x) = phi (padIter k x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [padIter, ih]
    exact pad_phi_comm (padIter k x) (padIter_zero_bit k x hx)

private theorem padIter_eq_at (k : Nat) (c : Nat → Bool) (hc : Primitive c) :
    padIter k c (k + 1) = padIter k c (k + 2) ∧
    ∀ j < k, padIter k c (j + 1) ≠ padIter k c (j + 2) := by
  induction k with
  | zero => exact ⟨hc.2, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    refine ⟨ih.1, fun j hj => ?_⟩
    cases j with
    | zero =>
      simp only [padIter, pad]
      cases padIter k c 1 <;> decide
    | succ j => exact ih.2 j (by omega)

/-- Disjoint decomposition of all odd bit-streams (`x 0 = true`) into the
conjugate layers `padIter k C` (`k ≥ 0`) and the exceptional 2-cycle `{altA, altB}`. -/
theorem odd_bitstream_decomposition (x : Nat → Bool) (hx : x 0 = true) :
    (x = altA ∨ x = altB) ∨
    (∃ k c, Primitive c ∧ x = padIter k c ∧
      ∀ k' c', Primitive c' → x = padIter k' c' → k' = k ∧ c' = c) := by
  by_cases hex : ∃ n, x (n + 1) = x (n + 2)
  · right
    have hmin : ∀ m (y : Nat → Bool), y 0 = true → y (m + 1) = y (m + 2) →
        ∃ k c, Primitive c ∧ y = padIter k c := by
      intro m
      induction m with
      | zero =>
        intro y hy0 heq
        exact ⟨0, y, ⟨hy0, heq⟩, rfl⟩
      | succ m ih =>
        intro y hy0 heq
        by_cases h12 : y 1 = y 2
        · exact ⟨0, y, ⟨hy0, h12⟩, rfl⟩
        · obtain ⟨k, c, hc, htr⟩ := ih (trim y) rfl heq
          refine ⟨k + 1, c, hc, ?_⟩
          rw [padIter, ← htr, pad_trim y hy0 h12]
    obtain ⟨m, hm⟩ := hex
    obtain ⟨k, c, hc, hxc⟩ := hmin m x hx hm
    refine ⟨k, c, hc, hxc, fun k' c' hc' hxc' => ?_⟩
    have heqk : k' = k := by
      have p1 := padIter_eq_at k c hc
      have p2 := padIter_eq_at k' c' hc'
      rw [← hxc] at p1
      rw [← hxc'] at p2
      by_cases hlt : k' < k
      · exact absurd p2.1 (p1.2 k' hlt)
      · by_cases hgt : k < k'
        · exact absurd p1.1 (p2.2 k hgt)
        · omega
    subst heqk
    have heqc : c' = c := by
      have heq : padIter k' c' = padIter k' c := hxc'.symm.trans hxc
      clear hxc hxc' hm hmin
      induction k' with
      | zero => exact heq
      | succ k' ih =>
        exact ih (pad_injective (padIter_zero_bit k' c' hc'.1) (padIter_zero_bit k' c hc.1) heq)
    exact ⟨rfl, heqc⟩
  · left
    have hne : ∀ n, x (n + 1) ≠ x (n + 2) := fun n heq => hex ⟨n, heq⟩
    cases h1 : x 1
    · right
      funext j
      cases j with
      | zero => exact hx
      | succ j =>
        induction j with
        | zero => exact h1
        | succ j ih =>
          have hstep := hne j
          rw [ih] at hstep
          have hflip : ((j + 1) % 2 = 1) ↔ ¬ (j % 2 = 1) := by omega
          simp only [altB] at hstep ⊢
          simp only [hflip, decide_not]
          cases hcur : decide (j % 2 = 1) <;> cases hx' : x (j + 2) <;> simp_all
    · left
      funext j
      cases j with
      | zero => exact hx
      | succ j =>
        induction j with
        | zero => exact h1
        | succ j ih =>
          have hstep := hne j
          rw [ih] at hstep
          have hflip : ((j + 1) % 2 = 0) ↔ ¬ (j % 2 = 0) := by omega
          simp only [altA] at hstep ⊢
          simp only [hflip, decide_not]
          cases hcur : decide (j % 2 = 0) <;> cases hx' : x (j + 2) <;> simp_all

/-! ### Natural-number form on odd `Nat`s -/

def phiNat (z : Nat) : Nat := z ^^^ ((z <<< 1) ||| (z <<< 2))

def phiNatIter : Nat → Nat → Nat
  | 0, z => z
  | t + 1, z => phiNat (phiNatIter t z)

def padNat (z : Nat) : Nat := if z.testBit 1 then 2 * z - 1 else 2 * z + 1

def trimNat (w : Nat) : Nat := (w >>> 1) ||| 1

def padNatIter : Nat → Nat → Nat
  | 0, z => z
  | k + 1, z => padNat (padNatIter k z)

private theorem or_one_eq (a : Nat) : (a ||| 1) = if a % 2 = 0 then a + 1 else a := by
  by_cases he : a % 2 = 0
  · simp only [he, ↓reduceIte]
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_zero]; omega
    | succ i =>
      rw [Nat.testBit_or, Nat.testBit_succ (x := 1), show (1 : Nat) / 2 = 0 by rfl,
        Nat.zero_testBit, Bool.or_false, Nat.testBit_succ, Nat.testBit_succ,
        show (a + 1) / 2 = a / 2 by omega]
  · simp only [he, ↓reduceIte]
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_zero]; omega
    | succ i =>
      rw [Nat.testBit_or]
      have h1 : (1 : Nat).testBit (i + 1) = false := by rw [Nat.testBit_succ]; simp
      rw [h1, Bool.or_false]

private theorem trimNat_eq (w : Nat) :
    trimNat w = if (w / 2) % 2 = 0 then w / 2 + 1 else w / 2 := by
  unfold trimNat
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, or_one_eq]

private theorem trimNat_odd (w : Nat) : trimNat w % 2 = 1 := by
  rw [trimNat_eq]; split <;> omega

private theorem trimNat_lt {w : Nat} (h : 3 ≤ w) : trimNat w < w := by
  rw [trimNat_eq]
  split <;> omega

theorem phiNat_testBit (z j : Nat) : (phiNat z).testBit j = phi z.testBit j :=
  packed_step z j

theorem padNat_testBit (z : Nat) (hodd : z % 2 = 1) (j : Nat) :
    (padNat z).testBit j = pad z.testBit j := by
  have hz1 : z.testBit 1 = decide ((z / 2) % 2 = 1) := by
    rw [Nat.testBit_succ, Nat.testBit_zero]
  rcases j with _ | _ | j
  · unfold padNat
    cases h1 : z.testBit 1 <;>
      simp only [Nat.testBit_zero, pad, ↓reduceIte, Bool.false_eq_true] <;>
      exact decide_eq_true (by omega)
  · unfold padNat
    simp only [pad]
    cases h1 : z.testBit 1
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      rw [Nat.testBit_succ, Nat.testBit_zero]
      exact decide_eq_true (by omega)
    · simp only [↓reduceIte, Bool.not_true]
      rw [Nat.testBit_succ, Nat.testBit_zero]
      exact decide_eq_false (by omega)
  · unfold padNat
    simp only [pad]
    cases h1 : z.testBit 1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Nat.testBit_succ, show (2 * z + 1) / 2 = z by omega]
    · rw [h1] at hz1
      have hdiv1 : (z / 2) % 2 = 1 := by
        by_cases h : (z / 2) % 2 = 1
        · exact h
        · simp [h] at hz1
      simp only [↓reduceIte]
      rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ (x := z)]
      have hq : (2 * z - 1) / 2 / 2 = z / 2 := by omega
      rw [hq]

theorem padNat_odd (z : Nat) (hodd : z % 2 = 1) : padNat z % 2 = 1 := by
  unfold padNat; split <;> omega

theorem phiNat_odd (z : Nat) (hodd : z % 2 = 1) : phiNat z % 2 = 1 := by
  have h := phiNat_testBit z 0
  rw [phi_zero, Nat.testBit_zero, Nat.testBit_zero] at h
  simp only [hodd, decide_true] at h
  exact of_decide_eq_true h

/-- Exact padding conjugacy `padNat (phiNat z) = phiNat (padNat z)` for every odd `z : Nat`. -/
theorem padNat_phiNat_comm (z : Nat) (hodd : z % 2 = 1) :
    padNat (phiNat z) = phiNat (padNat z) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [padNat_testBit (phiNat z) (phiNat_odd z hodd), phiNat_testBit]
  have h0 : z.testBit 0 = true := by rw [Nat.testBit_zero]; simp [hodd]
  have hfn : (phiNat z).testBit = phi z.testBit := funext (phiNat_testBit z)
  have hpn : (padNat z).testBit = pad z.testBit := funext (padNat_testBit z hodd)
  rw [hfn, hpn]
  exact congrFun (pad_phi_comm z.testBit h0) j

theorem trimNat_padNat (z : Nat) (hodd : z % 2 = 1) : trimNat (padNat z) = z := by
  apply Nat.eq_of_testBit_eq
  intro j
  unfold trimNat
  rw [Nat.testBit_or, Nat.testBit_shiftRight, padNat_testBit z hodd]
  cases j with
  | zero => simp [Nat.testBit_zero, hodd]
  | succ j =>
    have h1 : (1 : Nat).testBit (j + 1) = false := by
      rw [Nat.testBit_succ]; simp
    rw [h1, Bool.or_false, Nat.add_comm 1 (j + 1)]
    rfl

theorem padNat_trimNat (w : Nat) (hodd : w % 2 = 1) (hne : w.testBit 1 ≠ w.testBit 2) :
    padNat (trimNat w) = w := by
  have htr_odd : trimNat w % 2 = 1 := trimNat_odd w
  apply Nat.eq_of_testBit_eq
  intro j
  rw [padNat_testBit (trimNat w) htr_odd]
  have htr : (trimNat w).testBit = trim w.testBit := by
    funext i
    unfold trimNat
    rw [Nat.testBit_or, Nat.testBit_shiftRight]
    cases i with
    | zero => simp [trim]
    | succ i =>
      have h1 : (1 : Nat).testBit (i + 1) = false := by rw [Nat.testBit_succ]; simp
      rw [h1, Bool.or_false, Nat.add_comm 1 (i + 1)]
      rfl
  rw [htr]
  have h0 : w.testBit 0 = true := by rw [Nat.testBit_zero]; simp [hodd]
  exact congrFun (pad_trim w.testBit h0 hne) j

private theorem padNatIter_odd (k z : Nat) (hodd : z % 2 = 1) : padNatIter k z % 2 = 1 := by
  induction k with
  | zero => exact hodd
  | succ k ih => exact padNat_odd _ ih

private theorem padNatIter_testBit (k z : Nat) (hodd : z % 2 = 1) :
    (padNatIter k z).testBit = padIter k z.testBit := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext j
    rw [padNatIter, padNat_testBit _ (padNatIter_odd k z hodd), ih, padIter]

/-- Collar depth `k` on odd naturals: number of admissible trims until `w_1 = w_2`. -/
def collarDepth (z : Nat) : Nat :=
  if z ≤ 2 then 0
  else if z.testBit 1 = z.testBit 2 then 0
  else 1 + collarDepth (trimNat z)
termination_by z
decreasing_by
  exact trimNat_lt (by omega)

/-- Every odd natural number factors uniquely as `padNatIter k c` with `c` odd
and primitive (`c.testBit 1 = c.testBit 2`). -/
theorem nat_normal_form_unique (z : Nat) (hodd : z % 2 = 1) :
    ∃ k c, c % 2 = 1 ∧ c.testBit 1 = c.testBit 2 ∧ z = padNatIter k c ∧
      ∀ k' c', c' % 2 = 1 → c'.testBit 1 = c'.testBit 2 → z = padNatIter k' c' →
        k' = k ∧ c' = c := by
  have hex : ∃ k c, c % 2 = 1 ∧ c.testBit 1 = c.testBit 2 ∧ z = padNatIter k c := by
    induction z using Nat.strongRecOn with
    | ind z ih =>
      by_cases h12 : z.testBit 1 = z.testBit 2
      · exact ⟨0, z, hodd, h12, rfl⟩
      · have hge3 : 3 ≤ z := by
          by_cases hlt : z < 3
          · have : z = 1 := by omega
            subst this; exact absurd rfl h12
          · omega
        obtain ⟨k, c, hco, hc12, heq⟩ := ih (trimNat z) (trimNat_lt hge3) (trimNat_odd z)
        refine ⟨k + 1, c, hco, hc12, ?_⟩
        rw [padNatIter, ← heq, padNat_trimNat z hodd h12]
  obtain ⟨k, c, hco, hc12, hzc⟩ := hex
  refine ⟨k, c, hco, hc12, hzc, fun k' c' hco' hc12' hzc' => ?_⟩
  have h0 : z.testBit 0 = true := by rw [Nat.testBit_zero]; simp [hodd]
  have hc0 : c.testBit 0 = true := by rw [Nat.testBit_zero]; simp [hco]
  have hc0' : c'.testBit 0 = true := by rw [Nat.testBit_zero]; simp [hco']
  have hb1 : z.testBit = padIter k c.testBit := by rw [hzc, padNatIter_testBit k c hco]
  have hb2 : z.testBit = padIter k' c'.testBit := by rw [hzc', padNatIter_testBit k' c' hco']
  rcases odd_bitstream_decomposition z.testBit h0 with (ha | hb) | ⟨k0, c0, _, _, huniq⟩
  · exfalso
    have hlt := Nat.lt_two_pow_self (n := z)
    have h1 := Nat.testBit_lt_two_pow (show z < 2 ^ (z + 1) by
      exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
    have h2 := Nat.testBit_lt_two_pow (show z < 2 ^ (z + 2) by
      exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
    have ha1 := congrFun ha (z + 1)
    have ha2 := congrFun ha (z + 2)
    rw [h1] at ha1; rw [h2] at ha2
    simp only [altA] at ha1 ha2
    have : z % 2 = 0 ∨ (z + 1) % 2 = 0 := by omega
    rcases this with h | h <;> simp [h] at ha1 ha2
  · exfalso
    have hlt := Nat.lt_two_pow_self (n := z)
    have h1 := Nat.testBit_lt_two_pow (show z < 2 ^ (z + 1) by
      exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
    have h2 := Nat.testBit_lt_two_pow (show z < 2 ^ (z + 2) by
      exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
    have hb1' := congrFun hb (z + 1)
    have hb2' := congrFun hb (z + 2)
    rw [h1] at hb1'; rw [h2] at hb2'
    simp only [altB] at hb1' hb2'
    have : z % 2 = 1 ∨ (z + 1) % 2 = 1 := by omega
    rcases this with h | h <;> simp [h] at hb1' hb2'
  · have u1 := huniq k c.testBit ⟨hc0, hc12⟩ hb1
    have u2 := huniq k' c'.testBit ⟨hc0', hc12'⟩ hb2
    refine ⟨u2.1.trans u1.1.symm, Nat.eq_of_testBit_eq fun i => congrFun (u2.2.trans u1.2.symm) i⟩

theorem padNatIter_phiNat_comm (k z : Nat) (hodd : z % 2 = 1) :
    padNatIter k (phiNat z) = phiNat (padNatIter k z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [padNatIter, ih]
    exact padNat_phiNat_comm (padNatIter k z) (padNatIter_odd k z hodd)

theorem collarDepth_padNatIter (k c : Nat) (hodd : c % 2 = 1) (hc12 : c.testBit 1 = c.testBit 2) :
    collarDepth (padNatIter k c) = k := by
  induction k with
  | zero =>
    rw [padNatIter, collarDepth.eq_1]
    by_cases hle : c ≤ 2
    · simp [hle]
    · simp [hle, hc12]
  | succ k ih =>
    let w := padNat (padNatIter k c)
    have hprev_odd := padNatIter_odd k c hodd
    have hw_odd : w % 2 = 1 := padNat_odd _ hprev_odd
    have hne : w.testBit 1 ≠ w.testBit 2 := by
      dsimp only [w]
      rw [padNat_testBit _ hprev_odd 1, padNat_testBit _ hprev_odd 2]
      simp only [pad]
      cases (padNatIter k c).testBit 1 <;> decide
    have hgt2 : ¬ (w ≤ 2) := by
      intro hle
      have : w = 1 := by omega
      rw [this] at hne
      exact hne rfl
    change collarDepth w = k + 1
    rw [collarDepth.eq_1]
    simp only [hgt2, ↓reduceIte, hne]
    rw [show trimNat w = padNatIter k c from trimNat_padNat _ hprev_odd, ih]
    omega

/-- The collar depth `k` is a conserved dynamical invariant under `phiNat`. -/
theorem collarDepth_phiNat (z : Nat) (hodd : z % 2 = 1) :
    collarDepth (phiNat z) = collarDepth z := by
  obtain ⟨k, c, hco, hc12, hzc, _⟩ := nat_normal_form_unique z hodd
  have hpc12 : (phiNat c).testBit 1 = (phiNat c).testBit 2 := by
    have hfn : (phiNat c).testBit = step gates c.testBit := funext (phiNat_testBit c)
    have hi := Rule30OddEdgePeriods.I2_step c.testBit (by rw [Nat.testBit_zero]; simp [hco])
    rw [← hfn] at hi
    unfold I2 at hi
    cases h1 : (phiNat c).testBit 1 <;> cases h2 : (phiNat c).testBit 2 <;>
      cases c1 : c.testBit 1 <;> cases c2 : c.testBit 2 <;> simp_all
  rw [hzc, ← padNatIter_phiNat_comm k c hco,
    collarDepth_padNatIter k (phiNat c) (phiNat_odd c hco) hpc12,
    collarDepth_padNatIter k c hco hc12]

private theorem phiNatIter_odd (t z : Nat) (hodd : z % 2 = 1) : phiNatIter t z % 2 = 1 := by
  induction t with
  | zero => exact hodd
  | succ t ih => exact phiNat_odd _ ih

/-- Width-3 invariant separation: the singleton (`z = 1`) stays in the primitive
sector (`I2 = false`) forever, whereas every nontrivial padding `padNatIter (k+1) 1`
has `I2 = true` forever. -/
theorem singleton_vs_padded (k t : Nat) :
    I2 (phiNatIter t 1).testBit = false ∧
    I2 (phiNatIter t (padNatIter (k + 1) 1)).testBit = true := by
  have hstep : ∀ z, z % 2 = 1 → I2 (phiNatIter t z).testBit = I2 z.testBit := by
    intro z hz
    induction t with
    | zero => rfl
    | succ t ih =>
      have hodd := phiNatIter_odd t z hz
      have hfn : (phiNat (phiNatIter t z)).testBit = step gates (phiNatIter t z).testBit :=
        funext (phiNat_testBit _)
      rw [phiNatIter, hfn, Rule30OddEdgePeriods.I2_step _ (by rw [Nat.testBit_zero]; simp [hodd]), ih]
  refine ⟨?_, ?_⟩
  · rw [hstep 1 (by decide)]; decide
  · rw [hstep (padNatIter (k + 1) 1) (padNatIter_odd (k + 1) 1 (by decide))]
    rw [padNatIter_testBit (k + 1) 1 (by decide)]
    unfold I2
    have hne := (padIter_eq_at (k + 1) (1 : Nat).testBit ⟨by decide, by decide⟩).2 0 (by omega)
    cases h1 : padIter (k + 1) (1 : Nat).testBit 1 <;>
      cases h2 : padIter (k + 1) (1 : Nat).testBit 2 <;> simp_all

/-! ## Part 2: Physical Rule 30 checkerboard completion quotient and exact fibers -/

/-- Stationary full-line checkerboard of phase `b`. -/
def cb (b : Bool) (x : Int) : Bool := xor b (decide (x % 2 = 0))

theorem rule_cb (b : Bool) (x : Int) :
    rule (cb b (x - 1)) (cb b x) (cb b (x + 1)) = cb b x := by
  unfold cb
  have h1 : ((x - 1) % 2 = 0) ↔ ¬ (x % 2 = 0) := by omega
  have h2 : ((x + 1) % 2 = 0) ↔ ¬ (x % 2 = 0) := by omega
  simp only [h1, h2, decide_not]
  cases b <;> cases decide (x % 2 = 0) <;> rfl

theorem evol_cb (b : Bool) (t : Nat) (x : Int) : evol (cb b) t x = cb b x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    change rule (evol (cb b) t (x - 1)) (evol (cb b) t x) (evol (cb b) t (x + 1)) = cb b x
    rw [ih, ih, ih, rule_cb]

/-- A finite row with rightmost occupied cell `R`. -/
def HasRightTip (X : Int → Bool) (R : Int) : Prop :=
  X R = true ∧ ∀ x, R < x → X x = false

theorem hasRightTip_step {X : Int → Bool} {R : Int} (h : HasRightTip X R) :
    HasRightTip (fun x => rule (X (x - 1)) (X x) (X (x + 1))) (R + 1) := by
  refine ⟨?_, fun x hx => ?_⟩
  · show rule (X (R + 1 - 1)) (X (R + 1)) (X (R + 1 + 1)) = true
    rw [show R + 1 - 1 = R by omega, h.1, h.2 (R + 1) (by omega), h.2 (R + 1 + 1) (by omega)]
    rfl
  · show rule (X (x - 1)) (X x) (X (x + 1)) = false
    rw [h.2 (x - 1) (by omega), h.2 x (by omega), h.2 (x + 1) (by omega)]
    rfl

theorem hasRightTip_evol {X : Int → Bool} {R : Int} (h : HasRightTip X R) (t : Nat) :
    HasRightTip (evol X t) (R + t) := by
  induction t with
  | zero => simpa [evol] using h
  | succ t ih =>
    have hstep := hasRightTip_step ih
    have heq : R + (t + 1 : Nat) = R + t + 1 := by omega
    rw [heq]
    exact hstep

/-- Checkerboard phase matching `X (R - 1)`. -/
def phaseAt (X : Int → Bool) (R : Int) : Bool :=
  xor (X (R - 1)) (decide ((R - 1) % 2 = 0))

theorem cb_phaseAt_pred (X : Int → Bool) (R : Int) :
    cb (phaseAt X R) (R - 1) = X (R - 1) := by
  unfold cb phaseAt
  cases X (R - 1) <;> cases decide ((R - 1) % 2 = 0) <;> rfl

/-- Physical checkerboard completion `E(X, R)`. -/
def complete (X : Int → Bool) (R : Int) (x : Int) : Bool :=
  if x < R then X x else cb (phaseAt X R) x

theorem complete_step_comm {X : Int → Bool} {R : Int} (h : HasRightTip X R) :
    (fun x => rule (complete X R (x - 1)) (complete X R x) (complete X R (x + 1))) =
      complete (fun x => rule (X (x - 1)) (X x) (X (x + 1))) (R + 1) := by
  have hcb_R : cb (phaseAt X R) R = !(X (R - 1)) := by
    unfold cb phaseAt
    have hm : ((R - 1) % 2 = 0) ↔ ¬ (R % 2 = 0) := by omega
    simp only [hm, decide_not]
    cases X (R - 1) <;> cases decide (R % 2 = 0) <;> rfl
  have hcb_R1 : cb (phaseAt X R) (R + 1) = X (R - 1) := by
    have h1 := cb_phaseAt_pred X R
    unfold cb at h1 ⊢
    have hm : ((R - 1) % 2 = 0) ↔ ((R + 1) % 2 = 0) := by omega
    simp only [hm] at h1
    exact h1
  have hnext_R : rule (X (R - 1)) (X R) (X (R + 1)) = !(X (R - 1)) := by
    rw [h.1, h.2 (R + 1) (by omega)]
    cases X (R - 1) <;> rfl
  have hphase_eq : phaseAt (fun x => rule (X (x - 1)) (X x) (X (x + 1))) (R + 1) = phaseAt X R := by
    unfold phaseAt
    rw [show R + 1 - 1 = R by omega]
    dsimp only
    rw [hnext_R]
    have hm : ((R - 1) % 2 = 0) ↔ ¬ (R % 2 = 0) := by omega
    simp only [hm, decide_not]
    cases X (R - 1) <;> cases decide (R % 2 = 0) <;> rfl
  funext x
  unfold complete
  rw [hphase_eq]
  by_cases hlt : x < R - 1
  · simp only [show x - 1 < R by omega, show x < R by omega, show x + 1 < R by omega,
      show x < R + 1 by omega, ↓reduceIte]
  · by_cases heq1 : x = R - 1
    · subst x
      simp only [show R - 1 - 1 < R by omega, show R - 1 < R by omega,
        show ¬ (R - 1 + 1 < R) by omega, show R - 1 < R + 1 by omega, ↓reduceIte]
      rw [show R - 1 + 1 = R by omega, h.1, hcb_R]
      cases X (R - 1 - 1) <;> cases X (R - 1) <;> rfl
    · by_cases heq2 : x = R
      · subst x
        simp only [show R - 1 < R by omega, show ¬ (R < R) by omega,
          show ¬ (R + 1 < R) by omega, show R < R + 1 by omega, ↓reduceIte]
        rw [h.1, h.2 (R + 1) (by omega), hcb_R, hcb_R1]
        cases X (R - 1) <;> rfl
      · simp only [show ¬ (x - 1 < R) by omega, show ¬ (x < R) by omega,
          show ¬ (x + 1 < R) by omega, show ¬ (x < R + 1) by omega, ↓reduceIte]
        exact rule_cb (phaseAt X R) x

/-- Physical checkerboard completion commutes with Rule 30 at every tick. -/
theorem complete_evol_comm {X : Int → Bool} {R : Int} (h : HasRightTip X R) (t : Nat) :
    evol (complete X R) t = complete (evol X t) (R + t) := by
  induction t with
  | zero => simp [evol]
  | succ t ih =>
    change (fun x => rule (evol (complete X R) t (x - 1))
        (evol (complete X R) t x) (evol (complete X R) t (x + 1))) = _
    rw [ih, complete_step_comm (hasRightTip_evol h t)]
    have heq : R + (t + 1 : Nat) = R + t + 1 := by omega
    rw [heq]; rfl

/-- Two finite rows in the same completion fiber agree on the entire half-line
`x < min R R' + t` at every tick `t`. -/
theorem fiber_agree_halfline {X X' : Int → Bool} {R R' : Int}
    (h : HasRightTip X R) (h' : HasRightTip X' R')
    (heq : complete X R = complete X' R') (t : Nat) (x : Int) (hx : x < min R R' + t) :
    evol X t x = evol X' t x := by
  have h1 := congrFun (congrArg (fun Y => evol Y t) heq) x
  rw [complete_evol_comm h t, complete_evol_comm h' t] at h1
  simp only [complete, show x < R + t by omega, show x < R' + t by omega, ↓reduceIte] at h1
  exact h1

/-- Truncation of an interface `Y` at candidate tip `R`: keep `Y` strictly left
of `R`, place a black tip at `R`, and pad with white to the right. -/
def truncate (Y : Int → Bool) (R : Int) (x : Int) : Bool :=
  if x < R then Y x else decide (x = R)

/-- Exact fiber theorem: for any interface `Y` matching `cb b` strictly right
of its rightmost discrepancy `D` (`Y D ≠ cb b D`), the finite rows `(X, R)` with
`complete X R = Y` are precisely `X = truncate Y R` for every `R ≥ D + 2`. -/
theorem exact_fiber_iff {Y : Int → Bool} {b : Bool} {D : Int}
    (hD : Y D ≠ cb b D) (htail : ∀ x, D < x → Y x = cb b x)
    (X : Int → Bool) (R : Int) :
    (HasRightTip X R ∧ complete X R = Y) ↔ (D + 2 ≤ R ∧ X = truncate Y R) := by
  constructor
  · rintro ⟨htip, hcomp⟩
    have hphase : phaseAt X R = b := by
      have h1 := congrFun hcomp (max R (D + 1))
      simp only [complete, show ¬ (max R (D + 1) < R) by omega, ↓reduceIte] at h1
      rw [htail (max R (D + 1)) (by omega)] at h1
      unfold cb at h1
      cases hpa : phaseAt X R <;> cases hb : b <;> cases hm : decide (max R (D + 1) % 2 = 0) <;> simp_all
    have hR : D + 2 ≤ R := by
      by_cases hlt : R < D + 2
      · exfalso
        by_cases hDR : D < R - 1
        · omega
        · by_cases heq : D = R - 1
          · have h1 := congrFun hcomp (R - 1)
            simp only [complete, show R - 1 < R by omega, ↓reduceIte] at h1
            have h2 := cb_phaseAt_pred X R
            rw [hphase, h1, ← heq] at h2
            exact hD h2.symm
          · have h1 := congrFun hcomp D
            simp only [complete, show ¬ (D < R) by omega, ↓reduceIte, hphase] at h1
            exact hD h1.symm
      · omega
    refine ⟨hR, funext fun x => ?_⟩
    unfold truncate
    by_cases hlt : x < R
    · simp only [hlt, ↓reduceIte]
      have h1 := congrFun hcomp x
      simpa [complete, hlt] using h1
    · simp only [hlt, ↓reduceIte]
      by_cases heq : x = R
      · subst x; simpa using htip.1
      · simp only [heq, decide_false]; exact htip.2 x (by omega)
  · rintro ⟨hR, rfl⟩
    have htip : HasRightTip (truncate Y R) R := by
      refine ⟨by simp [truncate], fun x hx => ?_⟩
      simp [truncate, show ¬ (x < R) by omega, show x ≠ R by omega]
    refine ⟨htip, funext fun x => ?_⟩
    have hphase : phaseAt (truncate Y R) R = b := by
      unfold phaseAt truncate
      simp only [show R - 1 < R by omega, ↓reduceIte, htail (R - 1) (by omega), cb]
      cases b <;> cases decide ((R - 1) % 2 = 0) <;> rfl
    unfold complete
    rw [hphase]
    by_cases hlt : x < R
    · simp [hlt, truncate]
    · simp only [hlt, ↓reduceIte]
      exact (htail x (by omega)).symm

/-- Every fiber member `truncate (complete seed 0) R` (`R ≥ 0`) of the singleton
has the exact same center column as the singleton for all `t ≥ 0`. -/
theorem fiber_singleton_center_eq (R : Int) (hR : 0 ≤ R) (t : Nat) :
    evol (truncate (complete seed 0) R) t 0 = Rule30Prize.center t := by
  have hseedTip : HasRightTip seed 0 := ⟨rfl, fun x hx => by simp [seed, show x ≠ 0 by omega]⟩
  have hseedD : complete seed 0 (-2) ≠ cb (phaseAt seed 0) (-2) := by
    simp [complete, seed, phaseAt, cb]
  have hseedTail : ∀ x, (-2 : Int) < x → complete seed 0 x = cb (phaseAt seed 0) x := by
    intro x hx
    unfold complete
    by_cases hlt : x < 0
    · have : x = -1 := by omega
      subst x
      simp only [hlt, ↓reduceIte]
      exact (cb_phaseAt_pred seed 0).symm
    · simp [hlt]
  have hfib := (exact_fiber_iff hseedD hseedTail (truncate (complete seed 0) R) R).mpr ⟨by omega, rfl⟩
  change evol (truncate (complete seed 0) R) t 0 = Rule30Jen.cell t 0
  rw [← Rule30Realization.evol_seed]
  cases t with
  | zero =>
    unfold evol truncate complete
    by_cases h0 : (0 : Int) < R
    · simp [h0, seed, phaseAt, cb]
    · have : R = 0 := by omega
      subst this; simp [seed]
  | succ t =>
    exact fiber_agree_halfline hfib.1 hseedTip hfib.2 (t + 1) 0 (by omega)

/-- Parity gauge `e = Y ⊕ B`: subtracting the stationary checkerboard update
leaves `e'(x) = e(x - 1) ⊕ (!Y(x) ∧ !Y(x + 1))`. -/
theorem defect_parity_gauge (Y : Int → Bool) (b : Bool) (t : Nat) (x : Int) :
    xor (evol Y (t + 1) x) (cb b x) =
      xor (xor (evol Y t (x - 1)) (cb b (x - 1)))
          (!(evol Y t x) && !(evol Y t (x + 1))) := by
  change xor (rule (evol Y t (x - 1)) (evol Y t x) (evol Y t (x + 1))) (cb b x) = _
  have h1 : ((x - 1) % 2 = 0) ↔ ¬ (x % 2 = 0) := by omega
  unfold cb rule
  simp only [h1, decide_not]
  cases evol Y t (x - 1) <;> cases evol Y t x <;> cases evol Y t (x + 1) <;>
    cases b <;> cases decide (x % 2 = 0) <;> rfl

/-! ## Part 3: Finite-width modular conjugacy and Rule 90 non-inheritance control -/

def phiMod (n z : Nat) : Nat := phiNat z % 2 ^ n

/-- Modular padding conjugacy: for `n ≥ 2`, `padNat` intertwines `phiMod n`
and `phiMod (n + 1)` on odd residues. -/
theorem padNat_phiMod_comm {n z : Nat} (hn : 2 ≤ n) (hodd : z % 2 = 1) :
    padNat (phiMod n z) % 2 ^ (n + 1) = phiMod (n + 1) (padNat z) := by
  have hmod_odd : phiMod n z % 2 = 1 := by
    unfold phiMod
    have h2 : 2 ∣ 2 ^ n := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact ⟨2 ^ m, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    have := Nat.mod_mod_of_dvd (phiNat z) h2
    rw [this]; exact phiNat_odd z hodd
  apply Nat.eq_of_testBit_eq
  intro j
  change (padNat (phiMod n z) % 2 ^ (n + 1)).testBit j = (phiNat (padNat z) % 2 ^ (n + 1)).testBit j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hj : j < n + 1
  · simp only [hj, decide_true, Bool.true_and]
    rw [padNat_testBit (phiMod n z) hmod_odd, phiNat_testBit]
    have hpn : (padNat z).testBit = pad z.testBit := funext (padNat_testBit z hodd)
    rw [hpn, ← pad_phi_comm z.testBit (by rw [Nat.testBit_zero]; simp [hodd])]
    rcases j with _ | _ | j
    · rfl
    · simp only [pad, phiMod, Nat.testBit_mod_two_pow, show 1 < n by omega, decide_true,
        Bool.true_and, phiNat_testBit]
    · simp only [pad, phiMod, Nat.testBit_mod_two_pow, show j + 1 < n by omega, decide_true,
        Bool.true_and, phiNat_testBit]
  · simp [hj]

/-- For every `n ≥ 2`, `padNat` is a bijection from odd residues `< 2^n` onto
odd residues `w < 2^(n+1)` with `w.testBit 1 ≠ w.testBit 2`, with inverse `trimNat`. -/
theorem padNat_mod_bijection {n : Nat} (hn : 2 ≤ n) :
    (∀ z, z < 2 ^ n → z % 2 = 1 →
      padNat z < 2 ^ (n + 1) ∧ padNat z % 2 = 1 ∧
      (padNat z).testBit 1 ≠ (padNat z).testBit 2 ∧ trimNat (padNat z) = z) ∧
    (∀ w, w < 2 ^ (n + 1) → w % 2 = 1 → w.testBit 1 ≠ w.testBit 2 →
      trimNat w < 2 ^ n ∧ trimNat w % 2 = 1 ∧ padNat (trimNat w) = w) := by
  refine ⟨fun z hz hodd => ?_, fun w hw hodd hne => ?_⟩
  · refine ⟨?_, padNat_odd z hodd, ?_, trimNat_padNat z hodd⟩
    · unfold padNat; split <;> rw [Nat.pow_succ] <;> omega
    · rw [padNat_testBit z hodd 1, padNat_testBit z hodd 2]
      simp only [pad]
      cases z.testBit 1 <;> decide
  · refine ⟨?_, trimNat_odd w, padNat_trimNat w hodd hne⟩
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have heven : 2 ^ n % 2 = 0 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Nat.pow_succ]; omega
    rw [trimNat_eq]
    split <;> omega

/-- Negative control: Rule 90's moving-right map does not commute with `padNat`. -/
def phi90Nat (z : Nat) : Nat := z ^^^ (z <<< 2)

theorem rule90_no_collar_conjugacy :
    phi90Nat (padNat 1) = 15 ∧ padNat (phi90Nat 1) = 11 ∧
    phi90Nat (padNat 1) ≠ padNat (phi90Nat 1) := by
  decide

end Ruliology.CellularAutomata.Rule30CheckerboardNormalForm
