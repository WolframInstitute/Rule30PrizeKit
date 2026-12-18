module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30CoincidentForks
public import Ruliology.CellularAutomata.Rule30CurtisHedlundShift
public import Ruliology.CellularAutomata.Rule30DrivenRightCode
public import Ruliology.CellularAutomata.Rule30EvasivenessCertificate
public import Ruliology.CellularAutomata.Rule30FreeRightWords
public import Ruliology.CellularAutomata.Rule30Certificates.EastChannelCapacity

/-!
# Exact far-east Boolean influence `(2N - 1) 2^{-N}` and SFT/Collatz–Wielandt east-to-center capacity for Rule 30

Unconditional influence, structural, and counting theorems on arbitrary bi-infinite Rule 30
spacetimes (`Rule30CoincidentForks.IsR30 X`, in particular `Rule30Realization.evol x` for every
`x : Int → Bool`), with no periodicity, finite-support, or single-seed assumptions.

## Main results

1. **Exact all-`N` third-from-right Boolean influence**
   (`fareast_inf_Nm2_exact_physical`):
   Bridges `Rule30Realization.evol` under a flip at site `+(N - 2)` to a closed 28-state
   integer-scaled Markov operator `A_2 = 4 * M_2` with exact annihilator
   `A_2^2 (A_2 - 2 I)^2 r = 0`, proving via a general-`N` left-permutivity counting bijection
   (using `Rule30CoincidentForks.westFirstDiff_march`) that for every `N ≥ 2`,
   `infCountNm2 N = (2 * N - 1) * 2 ^ (N + 1)` out of `2 ^ (2 * N + 1)` inputs,
   i.e. `Inf_{+(N-2)}(F_N) = (2 * N - 1) * 2^{-N}`.
2. **Reusable SFT + pure-integer Collatz–Wielandt capacity framework**
   (`cw_totalWalksIdx_bound`, `east_sft11_walk_sound`, `east_capacity_L11_cw_bound`,
   `isRealizableBack_of_isR30`, `east_boundary_determines_center_column`,
   `east_boundary_elementary_bans`):
   Packages the autonomous 3-symbol east diagonal boundary `eastSym X t ∈ {0, 1, 2}` from
   `(X t t, X t (t + 1))` (the bi-infinite `IsR30` counterpart of `Rule30DrivenRightCode`'s
   `(A_k, G_k)` code, deriving `east_boundary_determines_center_column` directly from
   `Rule30DrivenRightCode.output_eq_of_code`), proves its elementary bans `1 → 2` forced and
   `(0, 2, 2)` banned (`east_boundary_elementary_bans`), and proves backward left-permutivity DFS
   soundness (`isRealizableBack_of_isR30`). Rather than widening a fixed-window count, we eliminate
   all `181` minimal forbidden blocks of lengths `4..11` via a bit-sliced `P = 8, B = 14`
   (`16,384`-bit) kernel check to embed every `IsR30 X` into a `1,792`-vertex, `3,263`-edge `L = 11`
   shift of finite type (`adj11Fn`), and apply the general integer Collatz–Wielandt spectral-radius
   bound `cw_totalWalksIdx_bound` to certify
   `5046 * 10000 ^ k * totalWalksIdx 1792 adj11Fn k ≤ 18545 ^ k * 64869920` for every `k : Nat`,
   giving exponential base `(18545 / 10000) ^ (1 / 2) ≈ 1.3618`
   (`log₂(18545 / 10000) / 2 ≈ 0.445519 ≤ 0.44552` bits/tick, with
   `18545 ^ 4 < 12 * 10000 ^ 4 < 14 * 10000 ^ 4`).
3. **Tightened center-word & left-edge counting bounds**
   (`nodup_centreWord_le_L11`, `nodup_edge_class_le_L11`):
   Directly on `Rule30FreeRightWords.centreWord` and `Rule30FreeRightWords.columnWord`:
   for every fixed left half `x₀ : Int → Bool`, every `T : Nat`, and every duplicate-free list `l`
   of length-`T` center words `centreWord x T` occurring beside `x₀`,
   `5046 * 10000 ^ (T / 2 - 9) * l.length ≤ 18545 ^ (T / 2 - 9) * 64869920`.
   Over all configurations with leftmost black cell at `-m`, every duplicate-free list `l` of
   center columns `columnWord x T` obeys
   `5046 * 10000 ^ (T / 2 - 9) * l.length ≤ 2 ^ m * 18545 ^ (T / 2 - 9) * 64869920`.

## Relation to existing modules

- **`Rule30ChiralConeCircuits`** (`chiral_border_influence_counts`),
  **`Rule30CoincidentForks`** (`westFirstDiff_march`, `east_earliest_arrival_diff_iff`, `IsR30`),
  and **`Rule30ConeNoiseStability`** (`eastern_or_collapse_and_penultimate_influence_law`):
  already establish `Inf_{-N} = 1` and `Inf_{+N} = Inf_{+(N-1)} = 2^{-N}`; here we reuse
  `Rule30CoincidentForks.IsR30` and `westFirstDiff_march` and extend the exact influence census
  one step deeper into the cone to `Inf_{+(N-2)}(F_N) = (2 * N - 1) * 2^{-N}` for all `N ≥ 2`
  directly on `Rule30Realization.evol`.
- **`Rule30DrivenRightCode`** (Katip Kurtuluş): introduced the autonomous diagonal pair
  `(A_k, G_k)` for a driven right half and proved `output_eq_of_code`; here we derive
  `east_boundary_determines_center_column` directly from `Rule30DrivenRightCode.output_eq_of_code`
  and analyze the symbolic language of that code via its `L = 11` SFT and spectral-radius bound.
- **`Rule30FreeRightWords`** (Jonathan Mendoza):
  bounds the center words of length `T` beside every fixed left half by `14 ^ ⌈T / 8⌉`
  (`log₂(14) / 8 ≈ 0.47592` bits/tick, base `1.3908`) via an `8`-step `2 ^ 17` window check
  (`prefix_bound_eight`, `nodup_prefix_le`, `nodup_edge_class_le`). Importing
  `Rule30FreeRightWords.centreWord` and `Rule30FreeRightWords.columnWord` directly, replacing
  fixed-window submultiplicativity with the `L = 11` SFT + Collatz–Wielandt method
  (`cw_totalWalksIdx_bound`) tightens the exponential rate from `0.47592` to `≤ 0.44552` bits/tick
  (`18545 ^ 4 < 12 * 10000 ^ 4 < 14 * 10000 ^ 4` per 8 ticks).
- **`Rule30OneColumnCapacity`**, **`Rule30SevenCellChannel`**, **`Rule30JointCapacity`**:
  bound capacity in the opposite direction (fixing the center word and counting eastern
  observations), whereas this module fixes the left half and counts center words.

## What is not claimed

No direct bearing on Problems 1, 2, or 3 is claimed: a sub-half upper bound on center words beside
a fixed left half says nothing about periodicity, density, or computational complexity of the
single-seed center column. Neither the `L = 11` rate `0.44552` bits/tick nor the Collatz–Wielandt
constant is claimed to be sharp.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EastChannelCapacity

open Rule30Jen (rule)
open Rule30Realization (evol)
open Rule30CoincidentForks (IsR30 westFirstDiff westFirstDiff_march)
open Rule30CurtisHedlundShift (flipSite)
open Rule30EvasivenessCertificate (evol_cone)
open Rule30FreeRightWords (centreWord columnWord)
open Data

/-! ## Section 1: Bi-infinite Rule 30 spacetime & autonomous 3-symbol East boundary -/

/-- `Rule30Realization.evol x` satisfies `Rule30CoincidentForks.IsR30` for every `x : Int → Bool`. -/
theorem evol_isR30 (x : Int → Bool) : IsR30 (evol x) := by
  intro t p
  rfl

/-- 3-symbol diagonal boundary `s_t ∈ {0, 1, 2}`:
    `2` iff `X t t = true`, `1` iff `X t t = false ∧ X t (t + 1) = true`, `0` otherwise. -/
def eastSym (X : Nat → Int → Bool) (t : Nat) : Nat :=
  if X t (t : Int) then 2
  else if X t ((t : Int) + 1) then 1
  else 0

theorem eastSym_lt_3 (X : Nat → Int → Bool) (t : Nat) : eastSym X t < 3 := by
  unfold eastSym
  split
  · omega
  · split <;> omega

theorem eastSym_eq_iff_bits {X Y : Nat → Int → Bool} {t : Nat}
    (h : eastSym X t = eastSym Y t) :
    X t (t : Int) = Y t (t : Int) ∧
    (X t (t : Int) || X t ((t : Int) + 1)) = (Y t (t : Int) || Y t ((t : Int) + 1)) := by
  unfold eastSym at h
  cases hx0 : X t (t : Int) <;> cases hx1 : X t ((t : Int) + 1) <;>
    cases hy0 : Y t (t : Int) <;> cases hy1 : Y t ((t : Int) + 1) <;>
    simp_all

/-- Light-cone agreement: agreement on `[a, b]` at `t = 0` propagates to `[a + t, b - t]` at time `t`. -/
theorem r30_lightcone_agree {X Y : Nat → Int → Bool} (hX : IsR30 X) (hY : IsR30 Y)
    (a b : Int) (h0 : ∀ x, a ≤ x → x ≤ b → X 0 x = Y 0 x) :
    ∀ (t : Nat) (x : Int), a + (t : Int) ≤ x → x + (t : Int) ≤ b → X t x = Y t x := by
  intro t
  induction t with
  | zero =>
    intro x ha hb
    exact h0 x (by omega) (by omega)
  | succ t ih =>
    intro x ha hb
    rw [hX t x, hY t x]
    rw [ih (x - 1) (by omega) (by omega),
        ih x (by omega) (by omega),
        ih (x + 1) (by omega) (by omega)]

/-- Autonomy of `eastSym`: `eastSym X t` depends only on `X 0 0 .. X 0 (2 * t + 1)`. -/
theorem eastSym_autonomous {X Y : Nat → Int → Bool} (hX : IsR30 X) (hY : IsR30 Y) (t : Nat)
    (h0 : ∀ (j : Nat), j ≤ 2 * t + 1 → X 0 (j : Int) = Y 0 (j : Int)) :
    eastSym X t = eastSym Y t := by
  have hcone := r30_lightcone_agree hX hY 0 ((2 * t + 1 : Nat) : Int)
    (fun x ha hb => by
      have hx : ∃ j : Nat, (j : Int) = x := ⟨x.toNat, by omega⟩
      obtain ⟨j, rfl⟩ := hx
      exact h0 j (by omega))
  unfold eastSym
  rw [hcone t (t : Int) (by omega) (by omega),
      hcone t ((t : Int) + 1) (by omega) (by omega)]

private theorem run_eq_isR30 {X : Nat → Int → Bool} (hX : IsR30 X) :
    ∀ k j : Nat, Rule30DrivenRightCode.run (fun t => X t (-1)) (fun i => X 0 (i : Int)) k j = X k (j : Int)
  | 0, _ => rfl
  | k + 1, j => by
    cases j with
    | zero =>
      show Rule30DrivenRightCode.step (X k (-1)) (Rule30DrivenRightCode.run _ _ k) 0 = X (k + 1) 0
      rw [Rule30DrivenRightCode.step, run_eq_isR30 hX k 0, run_eq_isR30 hX k 1, hX k 0]
      rfl
    | succ j =>
      show Rule30DrivenRightCode.step (X k (-1)) (Rule30DrivenRightCode.run _ _ k) (j + 1) =
        X (k + 1) ((j + 1 : Nat) : Int)
      rw [Rule30DrivenRightCode.step, run_eq_isR30 hX k j, run_eq_isR30 hX k (j + 1),
          run_eq_isR30 hX k (j + 2), hX k ((j + 1 : Nat) : Int)]
      have h1 : ((j + 1 : Nat) : Int) - 1 = (j : Int) := by omega
      have h2 : ((j + 1 : Nat) : Int) + 1 = ((j + 2 : Nat) : Int) := by omega
      rw [h1, h2]; rfl

private theorem drivenCode_eq_eastBits {X : Nat → Int → Bool} (hX : IsR30 X) (k : Nat) :
    Rule30DrivenRightCode.code (fun i => X 0 (i : Int)) (2 * k) = X k (k : Int) ∧
    Rule30DrivenRightCode.code (fun i => X 0 (i : Int)) (2 * k + 1) =
      (X k (k : Int) || X k ((k : Int) + 1)) := by
  rw [Rule30DrivenRightCode.code_even, Rule30DrivenRightCode.code_odd]
  unfold Rule30DrivenRightCode.G Rule30DrivenRightCode.A
  have h0 := Rule30DrivenRightCode.run_indep Rule30DrivenRightCode.zero
    (fun t => X t (-1)) (fun i => X 0 (i : Int)) k k (Nat.le_refl k)
  have h1 := Rule30DrivenRightCode.run_indep Rule30DrivenRightCode.zero
    (fun t => X t (-1)) (fun i => X 0 (i : Int)) k (k + 1) (by omega)
  rw [h0, h1, run_eq_isR30 hX k k, run_eq_isR30 hX k (k + 1)]
  exact ⟨rfl, by rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega]⟩

private theorem run_congr_driver (u v f : Nat → Bool) :
    ∀ k j : Nat, (∀ s, s < k → u s = v s) →
      Rule30DrivenRightCode.run u f k j = Rule30DrivenRightCode.run v f k j
  | 0, _, _ => rfl
  | k + 1, j, h => by
    cases j with
    | zero =>
      show Rule30DrivenRightCode.step (u k) (Rule30DrivenRightCode.run u f k) 0 =
        Rule30DrivenRightCode.step (v k) (Rule30DrivenRightCode.run v f k) 0
      rw [Rule30DrivenRightCode.step, Rule30DrivenRightCode.step, h k (by omega),
          run_congr_driver u v f k 0 (fun s hs => h s (by omega)),
          run_congr_driver u v f k 1 (fun s hs => h s (by omega))]
    | succ j =>
      show Rule30DrivenRightCode.step (u k) (Rule30DrivenRightCode.run u f k) (j + 1) =
        Rule30DrivenRightCode.step (v k) (Rule30DrivenRightCode.run v f k) (j + 1)
      rw [Rule30DrivenRightCode.step, Rule30DrivenRightCode.step,
          run_congr_driver u v f k j (fun s hs => h s (by omega)),
          run_congr_driver u v f k (j + 1) (fun s hs => h s (by omega)),
          run_congr_driver u v f k (j + 2) (fun s hs => h s (by omega))]

/-- Autonomous 3-symbol East-to-Center boundary factorization on every `IsR30 X`, derived from
    `Rule30DrivenRightCode.output_eq_of_code`:
    1. `eastSym X t` depends only on `X 0 0 .. X 0 (2 * t + 1)`,
    2. for every `N`, the center column `X 0 0 .. X N 0` is uniquely determined by West+Center
       at `t = 0` together with `(eastSym X t)_{2t+1 ≤ N}` (and `X (N/2) (N/2)` for even `N`). -/
theorem east_boundary_determines_center_column {X Y : Nat → Int → Bool}
    (hX : IsR30 X) (hY : IsR30 Y) :
    (∀ t, (∀ j : Nat, j ≤ 2 * t + 1 → X 0 (j : Int) = Y 0 (j : Int)) → eastSym X t = eastSym Y t) ∧
    (∀ N,
      (∀ x : Int, x ≤ 0 → X 0 x = Y 0 x) →
      (∀ t : Nat, 2 * t + 1 ≤ N → eastSym X t = eastSym Y t) →
      (∀ t : Nat, 2 * t = N → X t (t : Int) = Y t (t : Int)) →
      ∀ t, t ≤ N → X t 0 = Y t 0) := by
  refine ⟨fun t h0 => eastSym_autonomous hX hY t h0, fun N hW hB hEven => ?_⟩
  have hcode : ∀ n, n < N + 1 →
      Rule30DrivenRightCode.code (fun i => X 0 (i : Int)) n =
      Rule30DrivenRightCode.code (fun i => Y 0 (i : Int)) n := by
    intro n hn
    rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with hev | hodd
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      rw [(drivenCode_eq_eastBits hX k).1, (drivenCode_eq_eastBits hY k).1]
      by_cases hlt : 2 * k + 1 ≤ N
      · exact (eastSym_eq_iff_bits (hB k hlt)).1
      · exact hEven k (by omega)
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      rw [(drivenCode_eq_eastBits hX k).2, (drivenCode_eq_eastBits hY k).2]
      exact (eastSym_eq_iff_bits (hB k (by omega))).2
  have hleft : ∀ t, t ≤ N → ∀ s, s ≤ t → ∀ x : Int, x ≤ 0 → X s x = Y s x := by
    intro t
    induction t with
    | zero =>
      intro _ s hs x hx
      have hs0 : s = 0 := by omega
      subst hs0
      exact hW x hx
    | succ t ih =>
      intro ht s hs x hx
      by_cases hst : s ≤ t
      · exact ih (by omega) s hst x hx
      · have hs' : s = t + 1 := by omega
        subst hs'
        by_cases hx0 : x = 0
        · subst hx0
          have hdrv : ∀ r, r < t + 1 → X r (-1) = Y r (-1) := fun r hr =>
            ih (by omega) r (by omega) (-1) (by omega)
          have h1 := run_eq_isR30 hX (t + 1) 0
          have h2 := run_eq_isR30 hY (t + 1) 0
          have h3 := run_congr_driver (fun r => X r (-1)) (fun r => Y r (-1))
            (fun i => Y 0 (i : Int)) (t + 1) 0 hdrv
          have h4 := Rule30DrivenRightCode.output_eq_of_code (fun r => X r (-1))
            (fun i => X 0 (i : Int)) (fun i => Y 0 (i : Int)) (N + 1) hcode (t + 1) (by omega)
          exact h1.symm.trans (h4.trans (h3.trans h2))
        · rw [hX t x, hY t x]
          rw [ih (by omega) t (Nat.le_refl t) (x - 1) (by omega),
              ih (by omega) t (Nat.le_refl t) x (by omega),
              ih (by omega) t (Nat.le_refl t) (x + 1) (by omega)]
  exact fun t ht => hleft t ht t (Nat.le_refl t) 0 (Int.le_refl 0)

/-! ## Section 2: Base-3 boundary codes & elementary universal bans (`L = 3`) -/

/-- Base-3 encoding of the length-`L` boundary block `(eastSym X t0, ..., eastSym X (t0 + L - 1))`. -/
def eastSeqCode (X : Nat → Int → Bool) (t0 : Nat) : Nat → Nat
  | 0 => 0
  | L + 1 => eastSeqCode X t0 L * 3 + eastSym X (t0 + L)

theorem eastSeqCode_lt (X : Nat → Int → Bool) (t0 : Nat) :
    ∀ L, eastSeqCode X t0 L < 3 ^ L
  | 0 => by simp [eastSeqCode]
  | L + 1 => by
    unfold eastSeqCode
    have h1 := eastSeqCode_lt X t0 L
    have h2 := eastSym_lt_3 X (t0 + L)
    rw [Nat.pow_succ]; omega

theorem eastSeqCode_div_mod (X : Nat → Int → Bool) (t0 L : Nat) :
    eastSeqCode X t0 (L + 1) / 3 = eastSeqCode X t0 L ∧
    eastSeqCode X t0 (L + 1) % 3 = eastSym X (t0 + L) := by
  have hlt := eastSym_lt_3 X (t0 + L)
  change (eastSeqCode X t0 L * 3 + eastSym X (t0 + L)) / 3 = eastSeqCode X t0 L ∧
         (eastSeqCode X t0 L * 3 + eastSym X (t0 + L)) % 3 = eastSym X (t0 + L)
  constructor <;> omega

theorem eastSeqCode_shift (X : Nat → Int → Bool) :
    ∀ m s, eastSeqCode X s (m + 1) = eastSym X s * 3 ^ m + eastSeqCode X (s + 1) m
  | 0, s => by simp [eastSeqCode]
  | m + 1, s => by
    unfold eastSeqCode
    rw [eastSeqCode_shift X m s, show s + (m + 1) = (s + 1) + m by omega, Nat.pow_succ]
    have hmul : (eastSym X s * 3 ^ m + eastSeqCode X (s + 1) m) * 3 =
        eastSym X s * (3 ^ m * 3) + eastSeqCode X (s + 1) m * 3 := by
      rw [Nat.add_mul, Nat.mul_assoc]
    rw [hmul, Nat.add_assoc]

theorem eastSeqCode_shift_mod (X : Nat → Int → Bool) (t0 L : Nat) :
    eastSeqCode X t0 (L + 1) % (3 ^ L) = eastSeqCode X (t0 + 1) L := by
  rw [eastSeqCode_shift X L t0, Nat.mul_comm (eastSym X t0) (3 ^ L), Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (eastSeqCode_lt X (t0 + 1) L)

theorem eastSeqCode_div_pow (X : Nat → Int → Bool) (t0 a : Nat) :
    ∀ b, eastSeqCode X t0 (a + b) / (3 ^ b) = eastSeqCode X t0 a
  | 0 => by simp
  | b + 1 => by
    rw [← Nat.add_assoc, Nat.pow_succ', ← Nat.div_div_eq_div_mul,
        (eastSeqCode_div_mod X t0 (a + b)).1, eastSeqCode_div_pow X t0 a b]

/-- **Headline 2:** Elementary universal bans on every `IsR30 X` and every `t`:
    `1 → 2` is forced (`10, 11` banned), `(0, 2, 2)` is banned, and every `3`-block lies in
    the `16`-element set `legal3List`. -/
theorem east_boundary_elementary_bans {X : Nat → Int → Bool} (hX : IsR30 X) (t : Nat) :
    (eastSym X t = 1 → eastSym X (t + 1) = 2) ∧
    (eastSym X t = 0 → eastSym X (t + 1) = 2 → eastSym X (t + 2) ≠ 2) ∧
    eastSeqCode X t 3 ∈ legal3List := by
  have h12 : ∀ s, eastSym X s = 1 → eastSym X (s + 1) = 2 := by
    intro s h1
    unfold eastSym at h1 ⊢
    cases hx0 : X s (s : Int) <;> cases hx1 : X s ((s : Int) + 1)
    · rw [hx0, hx1] at h1; simp at h1
    · have hstep : X (s + 1) ((s + 1 : Nat) : Int) = true := by
        rw [hX s ((s + 1 : Nat) : Int),
            show ((s + 1 : Nat) : Int) - 1 = (s : Int) by omega,
            show ((s + 1 : Nat) : Int) = (s : Int) + 1 by omega, hx0, hx1]
        rfl
      rw [hstep]; rfl
    · rw [hx0] at h1; simp at h1
    · rw [hx0] at h1; simp at h1
  have h022 : ∀ s, eastSym X s = 0 → eastSym X (s + 1) = 2 → eastSym X (s + 2) ≠ 2 := by
    intro s h0 h2
    unfold eastSym at h0 h2 ⊢
    cases hx0 : X s (s : Int) <;> cases hx1 : X s ((s : Int) + 1)
    · have h11 : X (s + 1) ((s + 1 : Nat) : Int) = true := by
        cases h : X (s + 1) ((s + 1 : Nat) : Int)
        · simp only [h, Bool.false_eq_true, ↓reduceIte] at h2
          split at h2 <;> simp at h2
        · rfl
      have hx2 : X s ((s : Int) + 2) = true := by
        have h := hX s ((s + 1 : Nat) : Int)
        rw [h11, show ((s + 1 : Nat) : Int) - 1 = (s : Int) by omega,
            show ((s + 1 : Nat) : Int) = (s : Int) + 1 by omega,
            show (s : Int) + 1 + 1 = (s : Int) + 2 by omega, hx0, hx1] at h
        simpa [rule] using h.symm
      have h12' : X (s + 1) (((s + 1 : Nat) : Int) + 1) = true := by
        rw [hX s (((s + 1 : Nat) : Int) + 1),
            show ((s + 1 : Nat) : Int) + 1 - 1 = (s : Int) + 1 by omega,
            show ((s + 1 : Nat) : Int) + 1 = (s : Int) + 2 by omega, hx1, hx2]
        rfl
      have h22 : X (s + 2) ((s + 2 : Nat) : Int) = false := by
        rw [hX (s + 1) ((s + 2 : Nat) : Int),
            show ((s + 2 : Nat) : Int) - 1 = ((s + 1 : Nat) : Int) by omega,
            show ((s + 2 : Nat) : Int) = ((s + 1 : Nat) : Int) + 1 by omega, h11, h12']
        rfl
      rw [h22]
      cases X (s + 2) (((s + 2 : Nat) : Int) + 1) <;> decide
    · rw [hx0, hx1] at h0; simp at h0
    · rw [hx0] at h0; simp at h0
    · rw [hx0] at h0; simp at h0
  refine ⟨h12 t, h022 t, ?_⟩
  have hlt0 := eastSym_lt_3 X t
  have hlt1 := eastSym_lt_3 X (t + 1)
  have hlt2 := eastSym_lt_3 X (t + 2)
  have ha := h12 t
  have hb := h12 (t + 1)
  have hc := h022 t
  change ((0 * 3 + eastSym X t) * 3 + eastSym X (t + 1)) * 3 + eastSym X (t + 2) ∈ legal3List
  match hs0 : eastSym X t, hs1 : eastSym X (t + 1), hs2 : eastSym X (t + 2) with
  | 0, 0, 0 | 0, 0, 1 | 0, 0, 2 | 0, 1, 2 | 0, 2, 0 | 0, 2, 1
  | 1, 2, 0 | 1, 2, 1 | 1, 2, 2
  | 2, 0, 0 | 2, 0, 1 | 2, 0, 2 | 2, 1, 2 | 2, 2, 0 | 2, 2, 1 | 2, 2, 2 => decide
  | 0, 1, 0 | 0, 1, 1 => rw [hs1, hs2] at hb; exact absurd (hb rfl) (by decide)
  | 0, 2, 2 => rw [hs0, hs1, hs2] at hc; exact absurd rfl (hc rfl rfl)
  | 1, 0, _ | 1, 1, _ => rw [hs0, hs1] at ha; exact absurd (ha rfl) (by decide)
  | 2, 1, 0 | 2, 1, 1 => rw [hs1, hs2] at hb; exact absurd (hb rfl) (by decide)
  | _ + 3, _, _ => rw [hs0] at hlt0; omega
  | _, _ + 3, _ => rw [hs1] at hlt1; omega
  | _, _, _ + 3 => rw [hs2] at hlt2; omega

/-! ## Section 3: Backward left-permutivity DFS soundness -/

/-- Tail-recursive symbol predictor for backward left-permutivity on an MSB-first `List Bool`. -/
def backSymOnly : Bool → Bool → List Bool → Nat
  | b1, b2, [] => if b1 then 2 else if b2 then 1 else 0
  | b1, b2, ri :: rs => backSymOnly (ri ^^ (b1 || b2)) b1 rs

/-- Pure `Bool` backward left-permutivity row reconstruction (MSB-first `List Bool`). -/
def backList : Bool → Bool → List Bool → List Bool
  | _, _, [] => []
  | b1, b2, ri :: rs =>
    let bi := ri ^^ (b1 || b2)
    bi :: backList bi b1 rs

/-- Backward left-permutivity DFS on MSB-first rows. -/
def backDFS : Nat → Nat → List Bool → Bool
  | 0, _, _ => true
  | steps + 1, codeRest, r =>
    let st := codeRest % 3
    let cNext := codeRest / 3
    if backSymOnly false false r == st && backDFS steps cNext (false :: false :: backList false false r) then true
    else if backSymOnly true false r == st && backDFS steps cNext (false :: true :: backList true false r) then true
    else if backSymOnly false true r == st && backDFS steps cNext (true :: false :: backList false true r) then true
    else backSymOnly true true r == st && backDFS steps cNext (true :: true :: backList true true r)

/-- Backward left-permutivity realizability test for a base-3 encoded `L`-block `code`. -/
def isRealizableBack (L code : Nat) : Bool :=
  match L with
  | 0 => true
  | L' + 1 =>
    let sl := code % 3
    let cRest := code / 3
    if sl == 0 then backDFS L' cRest [false, false]
    else if sl == 1 then backDFS L' cRest [true, false]
    else backDFS L' cRest [false, true] || backDFS L' cRest [true, true]

/-- MSB-first row `X t (t + w - 1) :: ... :: X t t` of length `w`. -/
def rowList (X : Nat → Int → Bool) (t : Nat) : Nat → List Bool
  | 0 => []
  | w + 1 => X t ((t : Int) + (w : Int)) :: rowList X t w

private theorem r30_left_recover {X : Nat → Int → Bool} (hX : IsR30 X) (t i : Nat) :
    (X (t + 1) (((t + 1 : Nat) : Int) + (i : Int)) ^^
     (X t ((t : Int) + ((i + 1 : Nat) : Int)) || X t ((t : Int) + ((i + 1 : Nat) : Int) + 1))) =
    X t ((t : Int) + (i : Int)) := by
  have hstep := hX t (((t + 1 : Nat) : Int) + (i : Int))
  rw [hstep,
      show ((t + 1 : Nat) : Int) + (i : Int) - 1 = (t : Int) + (i : Int) by omega,
      show ((t + 1 : Nat) : Int) + (i : Int) = (t : Int) + ((i + 1 : Nat) : Int) by omega]
  unfold rule
  cases X t ((t : Int) + (i : Int)) <;>
    cases (X t ((t : Int) + ((i + 1 : Nat) : Int)) || X t ((t : Int) + ((i + 1 : Nat) : Int) + 1)) <;> rfl

private theorem backList_rowList {X : Nat → Int → Bool} (hX : IsR30 X) (t w : Nat) :
    backList (X t ((t : Int) + (w : Int))) (X t ((t : Int) + (w : Int) + 1))
      (rowList X (t + 1) w) = rowList X t w := by
  induction w with
  | zero => rfl
  | succ i ih =>
    unfold rowList backList
    have hrec := r30_left_recover hX t i
    have hidx : (t : Int) + (i : Int) + 1 = (t : Int) + ((i + 1 : Nat) : Int) := by omega
    dsimp only
    rw [hrec, ← hidx, ih]

private theorem backSymOnly_rowList {X : Nat → Int → Bool} (hX : IsR30 X) (t w : Nat) :
    backSymOnly (X t ((t : Int) + (w : Int))) (X t ((t : Int) + (w : Int) + 1))
      (rowList X (t + 1) w) = eastSym X t := by
  induction w with
  | zero =>
    unfold rowList backSymOnly eastSym
    simp
  | succ i ih =>
    unfold rowList backSymOnly
    have hrec := r30_left_recover hX t i
    have hidx : (t : Int) + (i : Int) + 1 = (t : Int) + ((i + 1 : Nat) : Int) := by omega
    rw [hrec, ← hidx, ih]

private theorem backDFS_of_step {steps codeRest : Nat} {r : List Bool} {b1 b2 : Bool}
    (hsym : backSymOnly b1 b2 r = codeRest % 3)
    (hrec : backDFS steps (codeRest / 3) (b2 :: b1 :: backList b1 b2 r) = true) :
    backDFS (steps + 1) codeRest r = true := by
  unfold backDFS
  dsimp only
  cases b1 <;> cases b2
  · have h0 : (backSymOnly false false r == codeRest % 3 &&
               backDFS steps (codeRest / 3) (false :: false :: backList false false r)) = true := by
      simp [hsym, hrec]
    simp [h0]
  · have h2 : (backSymOnly false true r == codeRest % 3 &&
               backDFS steps (codeRest / 3) (true :: false :: backList false true r)) = true := by
      simp [hsym, hrec]
    split
    · rfl
    · split
      · rfl
      · simp
  · have h1 : (backSymOnly true false r == codeRest % 3 &&
               backDFS steps (codeRest / 3) (false :: true :: backList true false r)) = true := by
      simp [hsym, hrec]
    split
    · rfl
    · simp
  · have h3 : (backSymOnly true true r == codeRest % 3 &&
               backDFS steps (codeRest / 3) (true :: true :: backList true true r)) = true := by
      simp [hsym, hrec]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · exact h3

/-- **Headline 3:** Unconditional soundness of backward left-permutivity DFS on every `IsR30 X`:
    `∀ t0 L, 1 ≤ L → isRealizableBack L (eastSeqCode X t0 L) = true`. -/
theorem isRealizableBack_of_isR30 {X : Nat → Int → Bool} (hX : IsR30 X) (t0 L : Nat) (hL : 1 ≤ L) :
    isRealizableBack L (eastSeqCode X t0 L) = true := by
  have hdfs : ∀ steps width,
      backDFS steps (eastSeqCode X t0 steps) (rowList X (t0 + steps) width) = true := by
    intro steps
    induction steps with
    | zero => intro _; rfl
    | succ s ih =>
      intro width
      have hdm := eastSeqCode_div_mod X t0 s
      rw [show t0 + (s + 1) = (t0 + s) + 1 by omega]
      apply backDFS_of_step
        (b1 := X (t0 + s) (((t0 + s : Nat) : Int) + (width : Int)))
        (b2 := X (t0 + s) (((t0 + s : Nat) : Int) + (width : Int) + 1))
      · rw [hdm.2]; exact backSymOnly_rowList hX (t0 + s) width
      · rw [hdm.1, backList_rowList hX (t0 + s) width]
        have hrow : X (t0 + s) (((t0 + s : Nat) : Int) + (width : Int) + 1) ::
            X (t0 + s) (((t0 + s : Nat) : Int) + (width : Int)) :: rowList X (t0 + s) width =
            rowList X (t0 + s) (width + 2) := by
          have heq : ((t0 + s : Nat) : Int) + (width : Int) + 1 =
              ((t0 + s : Nat) : Int) + ((width + 1 : Nat) : Int) := by omega
          rw [heq]; rfl
        rw [hrow]
        exact ih (width + 2)
  cases L with
  | zero => omega
  | succ L' =>
    dsimp only [isRealizableBack]
    have hdm := eastSeqCode_div_mod X t0 L'
    rw [hdm.1, hdm.2]
    have hok := hdfs L' 2
    have hrow2 : rowList X (t0 + L') 2 =
        [X (t0 + L') (((t0 + L' : Nat) : Int) + 1), X (t0 + L') ((t0 + L' : Nat) : Int)] := by
      simp [rowList]
    rw [hrow2] at hok
    unfold eastSym
    cases hx0 : X (t0 + L') ((t0 + L' : Nat) : Int) <;>
      cases hx1 : X (t0 + L') (((t0 + L' : Nat) : Int) + 1) <;>
      rw [hx0, hx1] at hok <;> simp [hok]

/-! ## Section 4: Soundness of bit-sliced `P = 8, B = 14` ban verification (`L = 4..11`) -/

/-- Pack `W` bits `X t0 (t0 + j)` (`0 ≤ j < W`) into a `Nat < 2 ^ W`. -/
def packRowBits (X : Nat → Int → Bool) (t0 : Nat) : Nat → Nat
  | 0 => 0
  | W + 1 =>
    let rest := packRowBits X t0 W
    if X t0 ((t0 : Int) + (W : Int)) then rest ||| (1 <<< W) else rest

theorem packRowBits_lt (X : Nat → Int → Bool) (t0 : Nat) :
    ∀ W, packRowBits X t0 W < 2 ^ W
  | 0 => by unfold packRowBits; omega
  | W + 1 => by
    unfold packRowBits
    dsimp only
    have ih := packRowBits_lt X t0 W
    have hpow : 2 ^ (W + 1) = 2 ^ W + 2 ^ W := by rw [Nat.pow_succ]; omega
    split
    · exact Nat.or_lt_two_pow (n := W + 1) (by omega)
        (by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega))
    · omega

theorem testBit_packRowBits (X : Nat → Int → Bool) (t0 : Nat) :
    ∀ W j, j < W → (packRowBits X t0 W).testBit j = X t0 ((t0 : Int) + (j : Int))
  | 0, _, hj => by omega
  | W + 1, j, hj => by
    unfold packRowBits
    by_cases hlt : j < W
    · split
      · rw [Nat.testBit_or, Nat.testBit_shiftLeft]
        have hnot : ¬ (W ≤ j) := by omega
        simp [hnot, testBit_packRowBits X t0 W j hlt]
      · exact testBit_packRowBits X t0 W j hlt
    · have heq : j = W := by omega
      subst j
      have hhi : (packRowBits X t0 W).testBit W = false :=
        Nat.testBit_lt_two_pow (packRowBits_lt X t0 W)
      split
      · rename_i hx
        rw [Nat.testBit_or, Nat.testBit_shiftLeft, hhi, hx]; simp
      · rename_i hx
        cases h : X t0 ((t0 : Int) + (W : Int))
        · exact hhi
        · exact (hx h).elim

private theorem testBit_eastRowStep (row j : Nat) (hj : 1 ≤ j) :
    (eastRowStep row).testBit j =
      (row.testBit (j - 1) ^^ (row.testBit j || row.testBit (j + 1))) := by
  unfold eastRowStep
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  simp [hj, Nat.add_comm]

private theorem testBit_two_pow_sub_one (n k : Nat) :
    ((1 <<< n) - 1).testBit k = decide (k < n) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

private theorem testBit_coordVec (B j idx : Nat) (hj : j < B) (hidx : idx < 2 ^ B) :
    (coordVec B j).testBit idx = idx.testBit j := by
  unfold coordVec
  dsimp only
  have hhalf : 1 <<< j = 2 ^ j := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hpat_lt : (((1 <<< (1 <<< j)) - 1) <<< (1 <<< j)) < 2 ^ (2 * (1 <<< j)) := by
    rw [hhalf, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul]
    have h1 : 2 ^ (2 ^ j) - 1 < 2 ^ (2 ^ j) := Nat.sub_lt (Nat.two_pow_pos _) (by omega)
    have h2 : (2 ^ (2 ^ j) - 1) * 2 ^ (2 ^ j) < 2 ^ (2 ^ j) * 2 ^ (2 ^ j) :=
      Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
    rwa [← Nat.pow_add, show 2 ^ j + 2 ^ j = 2 * 2 ^ j by omega] at h2
  have hpat_bit : ∀ k, k < 2 * (1 <<< j) →
      ((((1 <<< (1 <<< j)) - 1) <<< (1 <<< j))).testBit k = k.testBit j := by
    intro k hk
    rw [hhalf] at hk
    rw [Nat.testBit_shiftLeft, testBit_two_pow_sub_one, hhalf]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases hge : 2 ^ j ≤ k
    · have hlt2 : k - 2 ^ j < 2 ^ j := by omega
      have hdiv : k / 2 ^ j = 1 := by
        have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
        have h1 : 1 ≤ k / 2 ^ j := (Nat.le_div_iff_mul_le hpos).2 (by omega)
        have h2 : k / 2 ^ j < 2 := (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
        omega
      simp [hge, hlt2, hdiv]
    · have hdiv : k / 2 ^ j = 0 := Nat.div_eq_of_lt (by omega)
      simp [hge, hdiv]
  have hdbl : ∀ d m acc,
      2 ^ (j + 1) ∣ m →
      acc < 2 ^ m →
      (∀ k, k < m → acc.testBit k = k.testBit j) →
      (coordVec.dbl d m acc < 2 ^ (m * 2 ^ d)) ∧
      (∀ k, k < m * 2 ^ d → (coordVec.dbl d m acc).testBit k = k.testBit j) := by
    intro d
    induction d with
    | zero =>
      intro m acc _ hlt hbit
      simpa [coordVec.dbl] using And.intro hlt hbit
    | succ d ih =>
      intro m acc hdiv hlt hbit
      unfold coordVec.dbl
      have hdiv2 : 2 ^ (j + 1) ∣ (m + m) := by
        obtain ⟨c, rfl⟩ := hdiv
        exact ⟨c + c, by rw [Nat.mul_add]⟩
      have hlt2 : (acc ||| (acc <<< m)) < 2 ^ (m + m) := by
        apply Nat.or_lt_two_pow
        · exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
        · rw [Nat.shiftLeft_eq, Nat.pow_add]
          exact Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos m)
      have hbit2 : ∀ k, k < m + m → (acc ||| (acc <<< m)).testBit k = k.testBit j := by
        intro k hk
        rw [Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases hkm : k < m
        · have hnot : ¬ (m ≤ k) := by omega
          simp [hnot, hbit k hkm]
        · have hge : m ≤ k := by omega
          have hhi : acc.testBit k = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hge))
          rw [hhi, Bool.false_or, decide_eq_true hge, Bool.true_and, hbit (k - m) (by omega)]
          obtain ⟨c, hm⟩ := hdiv
          have hk_eq : k = (k - m) + (2 ^ (j + 1)) * c := by omega
          have hpow : 2 ^ (j + 1) * c = 2 * c * 2 ^ j := by
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc, Nat.mul_comm (2 ^ j) c, ← Nat.mul_assoc]
          have hbit_eq : k.testBit j = (k - m).testBit j := by
            have hdiv_add : k / 2 ^ j = (k - m) / 2 ^ j + 2 * c := by
              rw [← Nat.add_mul_div_right (k - m) (2 * c) (Nat.two_pow_pos j), ← hpow, ← hk_eq]
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv_add]
            simp [Nat.add_mod]
          exact hbit_eq.symm
      have hres := ih (m + m) (acc ||| (acc <<< m)) hdiv2 hlt2 hbit2
      have hmul : (m + m) * 2 ^ d = m * 2 ^ (d + 1) := by
        rw [Nat.pow_succ, ← Nat.mul_two m, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ d), ← Nat.mul_assoc]
      rwa [hmul] at hres
  have hstart_div : 2 ^ (j + 1) ∣ (2 * (1 <<< j)) := by
    rw [hhalf, Nat.pow_succ, Nat.mul_comm]; exact Nat.dvd_refl _
  have hmain := (hdbl (B - 1 - j) (2 * (1 <<< j)) _ hstart_div hpat_lt hpat_bit).2
  have hbound : 2 * (1 <<< j) * 2 ^ (B - 1 - j) = 2 ^ B := by
    rw [hhalf, show 2 * 2 ^ j = 2 ^ (j + 1) by rw [Nat.pow_succ, Nat.mul_comm],
        ← Nat.pow_add, show j + 1 + (B - 1 - j) = B by omega]
  rw [hbound] at hmain
  exact hmain idx hidx

private theorem bsStep_sound {X : Nat → Int → Bool} (hX : IsR30 X) (idx t : Nat) (a : Int) :
    ∀ (row : List Nat),
      (∀ i, i < row.length → (row.getD i 0).testBit idx = X t (a + (i : Int))) →
      (bsStep row).length = row.length - 2 ∧
      ∀ i, i < (bsStep row).length →
        ((bsStep row).getD i 0).testBit idx = X (t + 1) (a + 1 + (i : Int))
  | [], _ => ⟨rfl, fun _ hi => by simp [bsStep] at hi⟩
  | [_], _ => ⟨rfl, fun _ hi => by simp [bsStep] at hi⟩
  | [x0, x1], _ => ⟨rfl, fun _ hi => by simp [bsStep] at hi⟩
  | x0 :: x1 :: x2 :: rest, hrow => by
    have htail : ∀ i, i < (x1 :: x2 :: rest).length →
        ((x1 :: x2 :: rest).getD i 0).testBit idx = X t ((a + 1) + (i : Int)) := by
      intro i hi
      have h := hrow (i + 1) (by simp at hi ⊢; omega)
      simp only [List.getD_cons_succ] at h
      rwa [show a + ((i + 1 : Nat) : Int) = a + 1 + (i : Int) by omega] at h
    obtain ⟨hlen, hrec⟩ := bsStep_sound hX idx t (a + 1) (x1 :: x2 :: rest) htail
    unfold bsStep
    refine ⟨by simp [hlen], fun i hi => ?_⟩
    cases i with
    | zero =>
      simp only [List.getD_cons_zero, Nat.testBit_xor, Nat.testBit_or]
      have h0 := hrow 0 (by simp)
      have h1 := hrow 1 (by simp)
      have h2 := hrow 2 (by simp)
      simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2
      rw [h0, h1, h2, hX t (a + 1 + (0 : Nat))]
      rw [show a + 1 + ((0 : Nat) : Int) - 1 = a + ((0 : Nat) : Int) by omega,
          show a + 1 + ((0 : Nat) : Int) = a + ((1 : Nat) : Int) by omega,
          show a + ((1 : Nat) : Int) + 1 = a + ((2 : Nat) : Int) by omega]
      rfl
    | succ i' =>
      simp only [List.getD_cons_succ, List.length_cons] at hi ⊢
      have h := hrec i' (by omega)
      simpa [show a + 1 + 1 + (i' : Int) = a + 1 + ((i' + 1 : Nat) : Int) by omega] using h

private theorem bsRunPairs_sound {X : Nat → Int → Bool} (hX : IsR30 X) (idx : Nat) :
    ∀ (k t : Nat) (a : Int) (row : List Nat),
      2 * k ≤ row.length →
      (∀ i, i < row.length → (row.getD i 0).testBit idx = X t (a + (i : Int))) →
      (bsRunPairs k row).length = k ∧
      ∀ j, j < k →
        let p := (bsRunPairs k row).getD j (0, 0)
        p.1.testBit idx = X (t + j) (a + (j : Int)) ∧
        p.2.testBit idx = X (t + j) (a + (j : Int) + 1)
  | 0, _, _, _, _, _ => ⟨rfl, fun _ hj => by omega⟩
  | k + 1, t, a, row, hlen, hrow => by
    match row with
    | [] => simp at hlen
    | [_] => simp at hlen; omega
    | v0 :: v1 :: rest =>
      unfold bsRunPairs
      obtain ⟨hstepLen, hstep⟩ := bsStep_sound hX idx t a (v0 :: v1 :: rest) hrow
      obtain ⟨hrecLen, hrec⟩ := bsRunPairs_sound hX idx k (t + 1) (a + 1) (bsStep (v0 :: v1 :: rest))
        (by rw [hstepLen]; simp at hlen ⊢; omega) hstep
      refine ⟨by simp [hrecLen], fun j hj => ?_⟩
      cases j with
      | zero =>
        simp only [List.getD_cons_zero, Nat.add_zero]
        have h0 := hrow 0 (by simp)
        have h1 := hrow 1 (by simp)
        simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1
        exact ⟨by simpa using h0, by simpa using h1⟩
      | succ j' =>
        simp only [List.getD_cons_succ]
        have h := hrec j' (by omega)
        simpa [show t + 1 + j' = t + (j' + 1) by omega,
               show a + 1 + (j' : Int) = a + ((j' + 1 : Nat) : Int) by omega] using h

private theorem checkWordAgainstPairs_false_of_match (allMask idx : Nat)
    (hall : allMask.testBit idx = true) :
    ∀ (ps : List (Nat × Nat)) (ss : List Nat) (alive : Nat),
      ss.length ≤ ps.length →
      alive.testBit idx = true →
      (∀ j, j < ss.length →
        let p := ps.getD j (0, 0)
        (if p.1.testBit idx then 2 else if p.2.testBit idx then 1 else 0) = ss.getD j 0) →
      checkWordAgainstPairs allMask ps ss alive = false
  | _, [], alive, _, halive, _ => by
    unfold checkWordAgainstPairs
    cases hz : (alive == 0)
    · rfl
    · have h0 := beq_iff_eq.mp hz
      rw [h0] at halive; simp at halive
  | [], _ :: _, _, hlen, _, _ => by simp at hlen
  | (v0, v1) :: ps, s :: ss, alive, hlen, halive, hmatch => by
    unfold checkWordAgainstPairs
    have hs0 := hmatch 0 (by simp)
    simp only [List.getD_cons_zero] at hs0
    have hsym_bit : (symVec allMask v0 v1 s).testBit idx = true := by
      unfold symVec
      cases hv0 : v0.testBit idx <;> cases hv1 : v1.testBit idx <;>
        rw [hv0, hv1] at hs0 <;> simp at hs0 <;> subst hs0 <;>
        simp [Nat.testBit_and, Nat.testBit_xor, hall, hv0, hv1]
    have halive' : (alive &&& symVec allMask v0 v1 s).testBit idx = true := by
      rw [Nat.testBit_and, halive, hsym_bit]; rfl
    have hnz : ((alive &&& symVec allMask v0 v1 s) == 0) = false := by
      cases hz : ((alive &&& symVec allMask v0 v1 s) == 0)
      · rfl
      · have h0 := beq_iff_eq.mp hz
        rw [h0] at halive'; simp at halive'
    simp only [hnz, Bool.false_eq_true, ↓reduceIte]
    apply checkWordAgainstPairs_false_of_match allMask idx hall ps ss _ (by simp at hlen; omega) halive'
    intro j hj
    have h := hmatch (j + 1) (by simp; omega)
    simpa [List.getD_cons_succ] using h

private def eastRowIter : Nat → Nat → Nat
  | 0, row => row
  | t + 1, row => eastRowStep (eastRowIter t row)

private theorem eastRowIter_sound {X : Nat → Int → Bool} (hX : IsR30 X) (t0 W : Nat) :
    ∀ t j, t ≤ j → j + t < W →
      (eastRowIter t (packRowBits X t0 W)).testBit j = X (t0 + t) ((t0 : Int) + (j : Int))
  | 0, j, _, hjW => by
    unfold eastRowIter; simpa using testBit_packRowBits X t0 W j hjW
  | t + 1, j, hj1, hj2 => by
    unfold eastRowIter
    rw [testBit_eastRowStep _ j (by omega),
        eastRowIter_sound hX t0 W t (j - 1) (by omega) (by omega),
        eastRowIter_sound hX t0 W t j (by omega) (by omega),
        eastRowIter_sound hX t0 W t (j + 1) (by omega) (by omega),
        show t0 + (t + 1) = (t0 + t) + 1 by omega,
        hX (t0 + t) ((t0 : Int) + (j : Int)),
        show (t0 : Int) + ((j - 1 : Nat) : Int) = (t0 : Int) + (j : Int) - 1 by omega,
        show (t0 : Int) + ((j + 1 : Nat) : Int) = (t0 : Int) + (j : Int) + 1 by omega]
    rfl

private theorem prefixCode4_sound {X : Nat → Int → Bool} (hX : IsR30 X) (t0 : Nat) :
    prefixCode4 (packRowBits X t0 8) = eastSeqCode X t0 4 := by
  have b00 := eastRowIter_sound hX t0 8 0 0 (by omega) (by omega)
  have b01 := eastRowIter_sound hX t0 8 0 1 (by omega) (by omega)
  have b11 := eastRowIter_sound hX t0 8 1 1 (by omega) (by omega)
  have b12 := eastRowIter_sound hX t0 8 1 2 (by omega) (by omega)
  have b22 := eastRowIter_sound hX t0 8 2 2 (by omega) (by omega)
  have b23 := eastRowIter_sound hX t0 8 2 3 (by omega) (by omega)
  have b33 := eastRowIter_sound hX t0 8 3 3 (by omega) (by omega)
  have b34 := eastRowIter_sound hX t0 8 3 4 (by omega) (by omega)
  dsimp only [eastRowIter] at b00 b01 b11 b12 b22 b23 b33 b34
  unfold prefixCode4
  dsimp only
  rw [b00, b01, b11, b12, b22, b23, b33, b34]
  change ((((if X t0 ((t0 : Int) + 0) then 2 else if X t0 ((t0 : Int) + 1) then 1 else 0) * 3 +
    (if X (t0 + 1) ((t0 : Int) + 1) then 2 else if X (t0 + 1) ((t0 : Int) + 2) then 1 else 0)) * 3 +
    (if X (t0 + 2) ((t0 : Int) + 2) then 2 else if X (t0 + 2) ((t0 : Int) + 3) then 1 else 0)) * 3 +
    (if X (t0 + 3) ((t0 : Int) + 3) then 2 else if X (t0 + 3) ((t0 : Int) + 4) then 1 else 0)) =
    ((((0 * 3 + eastSym X (t0 + 0)) * 3 + eastSym X (t0 + 1)) * 3 + eastSym X (t0 + 2)) * 3 +
      eastSym X (t0 + 3))
  unfold eastSym
  simp [Int.add_assoc]

private theorem toSymsFwd_eastSeqCode (X : Nat → Int → Bool) (t0 : Nat) :
    ∀ L, toSymsFwd L (eastSeqCode X t0 L) = (List.range L).map (fun k => eastSym X (t0 + k)) := by
  have hgen : ∀ r acc,
      toSymsFwd.go r (eastSeqCode X t0 r) acc =
        (List.range r).map (fun k => eastSym X (t0 + k)) ++ acc := by
    intro r
    induction r with
    | zero => intro acc; simp [toSymsFwd.go]
    | succ r ih =>
      intro acc
      unfold toSymsFwd.go
      rw [(eastSeqCode_div_mod X t0 r).1, (eastSeqCode_div_mod X t0 r).2, ih,
          List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
      rfl
  intro L
  simpa [toSymsFwd] using hgen L []

private theorem checkAllBansP8_go_sound (bansAll : List (Nat × List Nat)) :
    ∀ rem start,
      checkAllBansP8.go bansAll ((1 <<< 16384) - 1) ((List.range 14).map (coordVec 14)) rem start = true →
      ∀ p, start ≤ p → p < start + rem →
        ∀ entry ∈ bansAll.filter (fun x => x.1 == prefixCode4 p),
          let allMask := (1 <<< 16384) - 1
          let cv := (List.range 14).map (coordVec 14)
          let initRow := (List.range 8).map (fun j => if p.testBit j then allMask else 0) ++ cv
          let pairs := bsRunPairs 7 (bsStep (bsStep (bsStep (bsStep initRow))))
          checkWordAgainstPairs allMask pairs entry.2 allMask = true := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h1 h2; omega
  | succ rem ih =>
    intro start hchk p h1 h2 entry hentry
    unfold checkAllBansP8.go at hchk
    dsimp only at hchk
    by_cases hpeq : p = start
    · subst p
      split at hchk
      · rename_i hempty
        rw [List.isEmpty_iff] at hempty
        rw [hempty] at hentry; simp at hentry
      · rw [Bool.and_eq_true] at hchk
        exact List.all_eq_true.mp hchk.1 entry hentry
    · split at hchk
      · exact ih (start + 1) hchk p (by omega) (by omega) entry hentry
      · rw [Bool.and_eq_true] at hchk
        exact ih (start + 1) hchk.2 p (by omega) (by omega) entry hentry

/-- **Soundness of `allBansP8_true`:** no tagged ban `(code / 3^(L - 4), (toSymsFwd L code).drop 4)`
    in `allBansTagged` (for `4 ≤ L ≤ 11`) ever occurs as `eastSeqCode X t0 L` on any `IsR30 X`. -/
theorem not_mem_allBansTagged {X : Nat → Int → Bool} (hX : IsR30 X) (t0 L : Nat)
    (hL4 : 4 ≤ L) (hL11 : L ≤ 11)
    (hmem : (eastSeqCode X t0 L / 3 ^ (L - 4), (toSymsFwd L (eastSeqCode X t0 L)).drop 4) ∈ allBansTagged) :
    False := by
  let r := packRowBits X t0 22
  have hr_lt : r < 2 ^ 22 := packRowBits_lt X t0 22
  let p := r % 256
  let idx := r / 256
  have hp_lt : p < 256 := Nat.mod_lt r (by omega)
  have hidx_lt : idx < 2 ^ 14 := by
    have : 2 ^ 22 = 256 * 2 ^ 14 := by decide
    omega
  have hp_eq : p = packRowBits X t0 8 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 8
    · rw [testBit_packRowBits X t0 8 j hj]
      have h1 : (r % 2 ^ 8).testBit j = r.testBit j := by rw [Nat.testBit_mod_two_pow]; simp [hj]
      change (r % 2 ^ 8).testBit j = _
      rw [h1, testBit_packRowBits X t0 22 j (by omega)]
    · have h1 : (r % 2 ^ 8).testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt r (by omega))
          (Nat.pow_le_pow_right (by omega) (by omega)))
      have h2 : (packRowBits X t0 8).testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packRowBits_lt X t0 8)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      change (r % 2 ^ 8).testBit j = _
      rw [h1, h2]
  have hp4 : prefixCode4 p = eastSeqCode X t0 4 := by
    rw [hp_eq]; exact prefixCode4_sound hX t0
  have hdiv4 : eastSeqCode X t0 L / 3 ^ (L - 4) = eastSeqCode X t0 4 := by
    have h := eastSeqCode_div_pow X t0 4 (L - 4)
    rwa [show 4 + (L - 4) = L by omega] at h
  have hentry : (eastSeqCode X t0 L / 3 ^ (L - 4), (toSymsFwd L (eastSeqCode X t0 L)).drop 4) ∈
      allBansTagged.filter (fun x => x.1 == prefixCode4 p) := by
    rw [List.mem_filter]
    exact ⟨hmem, by rw [hdiv4, hp4]; simp⟩
  have htrue := checkAllBansP8_go_sound allBansTagged 256 0 allBansP8_true p (by omega) hp_lt _ hentry
  dsimp only at htrue
  let allMask := (1 <<< 16384) - 1
  let cv := (List.range 14).map (coordVec 14)
  let initRow := (List.range 8).map (fun j => if p.testBit j then allMask else 0) ++ cv
  have hall_bit : allMask.testBit idx = true := by
    dsimp only [allMask]
    rw [testBit_two_pow_sub_one]
    exact decide_eq_true (by simpa using hidx_lt)
  have hinit_len : initRow.length = 22 := by simp [initRow, cv]
  have hinit_bit : ∀ i, i < initRow.length → (initRow.getD i 0).testBit idx = X t0 ((t0 : Int) + (i : Int)) := by
    intro i hi
    rw [hinit_len] at hi
    dsimp only [initRow]
    by_cases hi8 : i < 8
    · have hget : (((List.range 8).map (fun j => if p.testBit j then allMask else 0) ++ cv).getD i 0) =
          if p.testBit i then allMask else 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
        simp [hi8]
      rw [hget, hp_eq, testBit_packRowBits X t0 8 i hi8]
      cases X t0 ((t0 : Int) + (i : Int)) <;> simp [hall_bit]
    · have hget : (((List.range 8).map (fun j => if p.testBit j then allMask else 0) ++ cv).getD i 0) =
          coordVec 14 (i - 8) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
        simp [cv, show i - 8 < 14 by omega]
      rw [hget, testBit_coordVec 14 (i - 8) idx (by omega) hidx_lt]
      have hidx_bit : idx.testBit (i - 8) = r.testBit i := by
        dsimp only [idx]
        rw [show (256 : Nat) = 2 ^ 8 by decide, Nat.testBit_div_two_pow,
            show i - 8 + 8 = i by omega]
      rw [hidx_bit, testBit_packRowBits X t0 22 i hi]
  obtain ⟨hl1, hs1⟩ := bsStep_sound hX idx t0 (t0 : Int) initRow hinit_bit
  obtain ⟨hl2, hs2⟩ := bsStep_sound hX idx (t0 + 1) ((t0 : Int) + 1) _ hs1
  obtain ⟨hl3, hs3⟩ := bsStep_sound hX idx (t0 + 2) ((t0 : Int) + 2) _ hs2
  obtain ⟨hl4, hs4⟩ := bsStep_sound hX idx (t0 + 3) ((t0 : Int) + 3) _ hs3
  have hlen4 : (bsStep (bsStep (bsStep (bsStep initRow)))).length = 14 := by
    rw [hl4, hl3, hl2, hl1, hinit_len]
  have hs4' : ∀ i, i < (bsStep (bsStep (bsStep (bsStep initRow)))).length →
      ((bsStep (bsStep (bsStep (bsStep initRow)))).getD i 0).testBit idx =
        X (t0 + 4) ((t0 : Int) + 4 + (i : Int)) := by
    intro i hi
    simpa [Int.add_assoc, Nat.add_assoc] using hs4 i hi
  obtain ⟨hpairs_len, hpairs⟩ := bsRunPairs_sound hX idx 7 (t0 + 4) ((t0 : Int) + 4) _ (by omega) hs4'
  have htail_eq : (toSymsFwd L (eastSeqCode X t0 L)).drop 4 =
      ((List.range L).map (fun k => eastSym X (t0 + k))).drop 4 := by
    rw [toSymsFwd_eastSeqCode]
  have htail_len : ((toSymsFwd L (eastSeqCode X t0 L)).drop 4).length = L - 4 := by
    rw [htail_eq, List.length_drop, List.length_map, List.length_range]
  have hfalse : checkWordAgainstPairs allMask
      (bsRunPairs 7 (bsStep (bsStep (bsStep (bsStep initRow)))))
      ((toSymsFwd L (eastSeqCode X t0 L)).drop 4) allMask = false := by
    apply checkWordAgainstPairs_false_of_match allMask idx hall_bit _ _ allMask
      (by omega) hall_bit
    intro j hj
    rw [htail_len] at hj
    obtain ⟨hp1, hp2⟩ := hpairs j (by omega)
    dsimp only
    rw [hp1, hp2, htail_eq]
    have hget : (((List.range L).map (fun k => eastSym X (t0 + k))).drop 4).getD j 0 =
        eastSym X (t0 + (4 + j)) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop]
      simp [show 4 + j < L by omega]
    rw [hget]
    unfold eastSym
    rw [show t0 + 4 + j = t0 + (4 + j) by omega,
        show (t0 : Int) + 4 + (j : Int) = ((t0 + (4 + j) : Nat) : Int) by omega]
  rw [hfalse] at htrue
  contradiction

/-! ## Section 5: `L = 3 → 11` SFT completeness, `v11 ↔ adj11` bridge, & CW bound -/

private theorem isStrictlySorted_tail {a : Nat} {xs : List Nat}
    (h : isStrictlySorted (a :: xs) = true) : isStrictlySorted xs = true := by
  cases xs with
  | nil => rfl
  | cons b rest =>
    unfold isStrictlySorted at h
    exact (Bool.and_eq_true _ _ |>.mp h).2

private theorem isStrictlySorted_head_lt :
    ∀ {a : Nat} {xs : List Nat}, isStrictlySorted (a :: xs) = true → ∀ y ∈ xs, a < y
  | _, [], _, _, hy => by simp at hy
  | a, b :: rest, h, y, hy => by
    unfold isStrictlySorted at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact h.1
    · exact Nat.lt_trans h.1 (isStrictlySorted_head_lt h.2 y hy')

private theorem sortedInterFuel_mem :
    ∀ (f : Nat) (xs ys : List Nat),
      xs.length + ys.length ≤ f →
      isStrictlySorted xs = true →
      isStrictlySorted ys = true →
      ∀ z, z ∈ xs → z ∈ ys → z ∈ sortedInterFuel f xs ys
  | 0, xs, ys, hf, _, _, z, hzx, _ => by
    cases xs with
    | nil => simp at hzx
    | cons _ _ => simp at hf
  | f + 1, [], _, _, _, _, z, hzx, _ => by simp at hzx
  | f + 1, _, [], _, _, _, z, _, hzy => by simp at hzy
  | f + 1, x :: xs, y :: ys, hf, hxs, hys, z, hzx, hzy => by
    unfold sortedInterFuel
    by_cases hxy : x = y
    · subst y
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons]
      rcases List.mem_cons.mp hzx with rfl | hzx'
      · exact Or.inl rfl
      · rcases List.mem_cons.mp hzy with rfl | hzy'
        · exact Or.inl rfl
        · exact Or.inr (sortedInterFuel_mem f xs ys (by simp at hf; omega)
            (isStrictlySorted_tail hxs) (isStrictlySorted_tail hys) z hzx' hzy')
    · have hbeq : (x == y) = false := beq_false_of_ne hxy
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : x < y
      · simp only [hlt, ↓reduceIte]
        have hzx' : z ∈ xs := by
          rcases List.mem_cons.mp hzx with rfl | hmem
          · exfalso
            rcases List.mem_cons.mp hzy with h1 | h2
            · omega
            · have := isStrictlySorted_head_lt hys z h2; omega
          · exact hmem
        exact sortedInterFuel_mem f xs (y :: ys) (by simp only [List.length_cons] at hf ⊢; omega)
          (isStrictlySorted_tail hxs) hys z hzx' hzy
      · simp only [hlt, ↓reduceIte]
        have hzy' : z ∈ ys := by
          rcases List.mem_cons.mp hzy with rfl | hmem
          · exfalso
            rcases List.mem_cons.mp hzx with h1 | h2
            · omega
            · have := isStrictlySorted_head_lt hxs z h2; omega
          · exact hmem
        exact sortedInterFuel_mem f (x :: xs) ys (by simp only [List.length_cons] at hf ⊢; omega)
          hxs (isStrictlySorted_tail hys) z hzx hzy'

private theorem sortedDiffFuel_mem :
    ∀ (f : Nat) (xs ys : List Nat),
      xs.length + ys.length ≤ f →
      isStrictlySorted xs = true →
      isStrictlySorted ys = true →
      ∀ z, z ∈ xs → z ∉ ys → z ∈ sortedDiffFuel f xs ys
  | 0, xs, ys, hf, _, _, z, hzx, _ => by
    cases xs with
    | nil => simp at hzx
    | cons _ _ => simp at hf
  | f + 1, [], _, _, _, _, z, hzx, _ => by simp at hzx
  | f + 1, x :: xs, [], _, _, _, z, hzx, _ => hzx
  | f + 1, x :: xs, y :: ys, hf, hxs, hys, z, hzx, hzy => by
    unfold sortedDiffFuel
    by_cases hxy : x = y
    · subst y
      simp only [beq_self_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hzx with rfl | hzx'
      · exact (hzy (List.mem_cons_self ..)).elim
      · exact sortedDiffFuel_mem f xs ys (by simp at hf; omega)
          (isStrictlySorted_tail hxs) (isStrictlySorted_tail hys) z hzx'
          (fun h => hzy (List.mem_cons_of_mem _ h))
    · have hbeq : (x == y) = false := beq_false_of_ne hxy
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : x < y
      · simp only [hlt, ↓reduceIte, List.mem_cons]
        rcases List.mem_cons.mp hzx with rfl | hzx'
        · exact Or.inl rfl
        · exact Or.inr (sortedDiffFuel_mem f xs (y :: ys) (by simp only [List.length_cons] at hf ⊢; omega)
            (isStrictlySorted_tail hxs) hys z hzx' hzy)
      · simp only [hlt, ↓reduceIte]
        exact sortedDiffFuel_mem f (x :: xs) ys (by simp only [List.length_cons] at hf ⊢; omega)
          hxs (isStrictlySorted_tail hys) z hzx
          (fun h => hzy (List.mem_cons_of_mem _ h))

private theorem isStrictlySorted_filter (p : Nat → Bool) :
    ∀ xs, isStrictlySorted xs = true → isStrictlySorted (xs.filter p) = true
  | [], _ => rfl
  | x :: xs, h => by
    have htail := isStrictlySorted_filter p xs (isStrictlySorted_tail h)
    unfold List.filter
    split
    · cases hfilt : xs.filter p with
      | nil => rfl
      | cons y ys =>
        unfold isStrictlySorted
        rw [hfilt] at htail
        have hy_mem : y ∈ xs := (List.mem_filter.mp (by rw [hfilt]; exact List.mem_cons_self ..)).1
        have hlt : x < y := isStrictlySorted_head_lt h y hy_mem
        simp [hlt, htail]
    · exact htail

private theorem isStrictlySorted_cands (shift : Nat) :
    ∀ bucket, isStrictlySorted bucket = true →
      (∀ b ∈ bucket, shift ≤ 3 * b) →
      isStrictlySorted (bucket.flatMap (fun b => [3 * b - shift, 3 * b + 1 - shift, 3 * b + 2 - shift])) = true
  | [], _, _ => rfl
  | b :: rest, hsort, hge => by
    have hge_b : shift ≤ 3 * b := hge b (List.mem_cons_self ..)
    have hrec := isStrictlySorted_cands shift rest (isStrictlySorted_tail hsort)
      (fun x hx => hge x (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    cases rest with
    | nil =>
      simp only [List.flatMap_nil]
      simp [isStrictlySorted, show 3 * b - shift < 3 * b + 1 - shift by omega,
            show 3 * b + 1 - shift < 3 * b + 2 - shift by omega]
    | cons b2 rest2 =>
      have hlt : b < b2 := isStrictlySorted_head_lt hsort b2 (List.mem_cons_self ..)
      have hge_b2 : shift ≤ 3 * b2 := hge b2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only [List.flatMap_cons, List.cons_append, List.nil_append] at hrec ⊢
      have hstep3 : ∀ x y z w rest', x < y → y < z → z < w → isStrictlySorted (w :: rest') = true →
          isStrictlySorted (x :: y :: z :: w :: rest') = true := by
        intro x y z w rest' h1 h2 h3 h4
        show (decide (x < y) && (decide (y < z) && (decide (z < w) && isStrictlySorted (w :: rest')))) = true
        simp [h1, h2, h3, h4]
      exact hstep3 _ _ _ _ _ (by omega) (by omega) (by omega) hrec

private theorem isStrictlySorted_sortedInterFuel :
    ∀ f xs ys, isStrictlySorted xs = true → isStrictlySorted (sortedInterFuel f xs ys) = true
  | 0, _, _, _ => rfl
  | _ + 1, [], _, _ => rfl
  | _ + 1, _ :: _, [], _ => rfl
  | f + 1, x :: xs, y :: ys, hxs => by
    unfold sortedInterFuel
    split
    · have hrec := isStrictlySorted_sortedInterFuel f xs ys (isStrictlySorted_tail hxs)
      cases hres : sortedInterFuel f xs ys with
      | nil => rfl
      | cons z zs =>
        unfold isStrictlySorted
        rw [hres] at hrec
        have hmem_xs : ∀ f' a b w, w ∈ sortedInterFuel f' a b → w ∈ a := by
          intro f'
          induction f' with
          | zero => intro _ _ _ hw; simp [sortedInterFuel] at hw
          | succ f' ih' =>
            intro a b w hw
            cases a with
            | nil => simp [sortedInterFuel] at hw
            | cons ha ta =>
              cases b with
              | nil => simp [sortedInterFuel] at hw
              | cons hb tb =>
                unfold sortedInterFuel at hw
                split at hw
                · rcases List.mem_cons.mp hw with rfl | hw'
                  · exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem _ (ih' ta tb w hw')
                · split at hw
                  · exact List.mem_cons_of_mem _ (ih' ta (hb :: tb) w hw)
                  · exact ih' (ha :: ta) tb w hw
        have hz_in : z ∈ xs := hmem_xs f xs ys z (by rw [hres]; exact List.mem_cons_self ..)
        simp [isStrictlySorted_head_lt hxs z hz_in, hrec]
    · split
      · exact isStrictlySorted_sortedInterFuel f xs (y :: ys) (isStrictlySorted_tail hxs)
      · exact isStrictlySorted_sortedInterFuel f (x :: xs) ys hxs

private theorem isStrictlySorted_map_add (c : Nat) :
    ∀ xs, isStrictlySorted xs = true → isStrictlySorted (xs.map (· + c)) = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
    unfold isStrictlySorted at h ⊢
    simp only [List.map_cons, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨by omega, isStrictlySorted_map_add c (b :: rest) h.2⟩

private theorem isStrictlySorted_append_of_lt :
    ∀ xs ys, isStrictlySorted xs = true → isStrictlySorted ys = true →
      (∀ x ∈ xs, ∀ y ∈ ys, x < y) → isStrictlySorted (xs ++ ys) = true
  | [], _, _, hys, _ => hys
  | [a], [], _, _, _ => rfl
  | [a], b :: bs, _, hys, hlt => by
    unfold isStrictlySorted
    simp [hlt a (List.mem_cons_self ..) b (List.mem_cons_self ..), hys]
  | a :: b :: rest, ys, hxs, hys, hlt => by
    unfold isStrictlySorted at hxs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hxs
    have hrec := isStrictlySorted_append_of_lt (b :: rest) ys hxs.2 hys
      (fun x hx y hy => hlt x (List.mem_cons_of_mem _ hx) y hy)
    simp only [List.cons_append] at hrec ⊢
    unfold isStrictlySorted
    simp [hxs.1, hrec]

private theorem mem_sortedInterFuel_left :
    ∀ f xs ys w, w ∈ sortedInterFuel f xs ys → w ∈ xs
  | 0, _, _, _, hw => by simp [sortedInterFuel] at hw
  | _ + 1, [], _, _, hw => by simp [sortedInterFuel] at hw
  | _ + 1, _ :: _, [], _, hw => by simp [sortedInterFuel] at hw
  | f + 1, x :: xs, y :: ys, w, hw => by
    unfold sortedInterFuel at hw
    split at hw
    · rcases List.mem_cons.mp hw with rfl | hw'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_sortedInterFuel_left f xs ys w hw')
    · split at hw
      · exact List.mem_cons_of_mem _ (mem_sortedInterFuel_left f xs (y :: ys) w hw)
      · exact mem_sortedInterFuel_left f (x :: xs) ys w hw

private theorem stepLegal_mem (M : Nat) (hM3 : M % 3 = 0) (prev bans : List Nat)
    (hprev : isStrictlySorted prev = true) (hbans : isStrictlySorted bans = true)
    (b s : Nat) (hb : b ∈ prev) (hs : s < 3) (hb_lt : b < M)
    (hsuf : (3 * b + s) % M ∈ prev) (hnban : 3 * b + s ∉ bans) :
    3 * b + s ∈ stepLegal M prev bans := by
  unfold stepLegal
  dsimp only
  let m3 := M / 3
  have hm3 : 3 * m3 = M := by omega
  let b0 := prev.filter (fun x => decide (x < m3))
  let b1 := prev.filter (fun x => decide (m3 ≤ x) && decide (x < 2 * m3))
  let b2 := prev.filter (fun x => decide (2 * m3 ≤ x))
  have hs0 : isStrictlySorted (stepLegalBucket 0 b0 prev) = true :=
    isStrictlySorted_map_add 0 _ (isStrictlySorted_sortedInterFuel _ _ _
      (isStrictlySorted_cands 0 b0 (isStrictlySorted_filter _ prev hprev) (fun _ _ => by omega)))
  have hs1 : isStrictlySorted (stepLegalBucket M b1 prev) = true :=
    isStrictlySorted_map_add M _ (isStrictlySorted_sortedInterFuel _ _ _
      (isStrictlySorted_cands M b1 (isStrictlySorted_filter _ prev hprev) (fun x hx => by
        have h := (List.mem_filter.mp hx).2; simp at h; omega)))
  have hs2 : isStrictlySorted (stepLegalBucket (2 * M) b2 prev) = true :=
    isStrictlySorted_map_add (2 * M) _ (isStrictlySorted_sortedInterFuel _ _ _
      (isStrictlySorted_cands (2 * M) b2 (isStrictlySorted_filter _ prev hprev) (fun x hx => by
        have h := (List.mem_filter.mp hx).2; simp at h; omega)))
  have hmem_bkt : ∀ shift bkt x, x ∈ stepLegalBucket shift bkt prev →
      ∃ c ∈ bkt, ∃ d < 3, x = (3 * c + d - shift) + shift := by
    intro shift bkt x hx
    unfold stepLegalBucket at hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    have hyc := mem_sortedInterFuel_left _ _ prev y hy
    rcases List.mem_flatMap.mp hyc with ⟨c, hc, hyd⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hyd
    rcases hyd with rfl | rfl | rfl
    · exact ⟨c, hc, 0, by omega, by simp⟩
    · exact ⟨c, hc, 1, by omega, rfl⟩
    · exact ⟨c, hc, 2, by omega, rfl⟩
  have h01 : ∀ x ∈ stepLegalBucket 0 b0 prev, ∀ y ∈ stepLegalBucket M b1 prev, x < y := by
    intro x hx y hy
    obtain ⟨c0, hc0, d0, hd0, rfl⟩ := hmem_bkt 0 b0 x hx
    obtain ⟨c1, hc1, d1, hd1, rfl⟩ := hmem_bkt M b1 y hy
    have h0 := (List.mem_filter.mp hc0).2
    have h1 := (List.mem_filter.mp hc1).2
    simp at h0 h1; omega
  have h12 : ∀ x ∈ stepLegalBucket M b1 prev, ∀ y ∈ stepLegalBucket (2 * M) b2 prev, x < y := by
    intro x hx y hy
    obtain ⟨c1, hc1, d1, hd1, rfl⟩ := hmem_bkt M b1 x hx
    obtain ⟨c2, hc2, d2, hd2, rfl⟩ := hmem_bkt (2 * M) b2 y hy
    have h1 := (List.mem_filter.mp hc1).2
    have h2 := (List.mem_filter.mp hc2).2
    simp at h1 h2; omega
  have h02 : ∀ x ∈ stepLegalBucket 0 b0 prev, ∀ y ∈ stepLegalBucket (2 * M) b2 prev, x < y := by
    intro x hx y hy
    obtain ⟨c0, hc0, d0, hd0, rfl⟩ := hmem_bkt 0 b0 x hx
    obtain ⟨c2, hc2, d2, hd2, rfl⟩ := hmem_bkt (2 * M) b2 y hy
    have h0 := (List.mem_filter.mp hc0).2
    have h2 := (List.mem_filter.mp hc2).2
    simp at h0 h2; omega
  have hraw_sort : isStrictlySorted
      (stepLegalBucket 0 b0 prev ++ stepLegalBucket M b1 prev ++ stepLegalBucket (2 * M) b2 prev) = true := by
    apply isStrictlySorted_append_of_lt
    · exact isStrictlySorted_append_of_lt _ _ hs0 hs1 h01
    · exact hs2
    · intro x hx y hy
      rcases List.mem_append.mp hx with hx0 | hx1
      · exact h02 x hx0 y hy
      · exact h12 x hx1 y hy
  have hraw_mem : 3 * b + s ∈
      stepLegalBucket 0 b0 prev ++ stepLegalBucket M b1 prev ++ stepLegalBucket (2 * M) b2 prev := by
    have hin : ∀ shift bkt, b ∈ bkt → shift ≤ 3 * b → (3 * b + s) % M = 3 * b + s - shift →
        (∀ c ∈ bkt, shift ≤ 3 * c) → isStrictlySorted bkt = true →
        3 * b + s ∈ stepLegalBucket shift bkt prev := by
      intro shift bkt hbbkt hge hmod hge_all hbkt_sort
      unfold stepLegalBucket
      apply List.mem_map.mpr
      refine ⟨3 * b + s - shift, ?_, by omega⟩
      apply sortedInterFuel_mem _ _ _ (Nat.le_refl _)
        (isStrictlySorted_cands shift bkt hbkt_sort hge_all) hprev _ _ (by rwa [← hmod])
      apply List.mem_flatMap.mpr
      refine ⟨b, hbbkt, ?_⟩
      match s with
      | 0 => simp
      | 1 => simp
      | 2 => simp
      | _ + 3 => omega
    by_cases hlt1 : b < m3
    · apply List.mem_append.mpr; left; apply List.mem_append.mpr; left
      exact hin 0 b0 (List.mem_filter.mpr ⟨hb, by simp [hlt1]⟩) (by omega)
        (by rw [Nat.mod_eq_of_lt (by omega)]; omega) (fun _ _ => by omega)
        (isStrictlySorted_filter _ prev hprev)
    · by_cases hlt2 : b < 2 * m3
      · apply List.mem_append.mpr; left; apply List.mem_append.mpr; right
        exact hin M b1 (List.mem_filter.mpr ⟨hb, by simp [show m3 ≤ b by omega, hlt2]⟩) (by omega)
          (by have hmod1 : (3 * b + s) % M = (3 * b + s - M) % M := by
                rw [← Nat.add_mod_right (3 * b + s - M) M, show 3 * b + s - M + M = 3 * b + s by omega]
              rw [hmod1, Nat.mod_eq_of_lt (by omega)])
          (fun x hx => by have h := (List.mem_filter.mp hx).2; simp at h; omega)
          (isStrictlySorted_filter _ prev hprev)
      · apply List.mem_append.mpr; right
        exact hin (2 * M) b2 (List.mem_filter.mpr ⟨hb, by simp [show 2 * m3 ≤ b by omega]⟩) (by omega)
          (by have hmod2 : (3 * b + s) % M = (3 * b + s - 2 * M) % M := by
                rw [← Nat.add_mul_mod_self_left (3 * b + s - 2 * M) M 2,
                    show 3 * b + s - 2 * M + M * 2 = 3 * b + s by omega]
              rw [hmod2, Nat.mod_eq_of_lt (by omega)])
          (fun x hx => by have h := (List.mem_filter.mp hx).2; simp at h; omega)
          (isStrictlySorted_filter _ prev hprev)
  exact sortedDiffFuel_mem _ _ _ (Nat.le_refl _) hraw_sort hbans _ hraw_mem hnban

private theorem step_legal_of_check {X : Nat → Int → Bool} (hX : IsR30 X)
    (L : Nat) (hL3 : 3 ≤ L) (hL10 : L ≤ 10)
    (prev next bans : List Nat)
    (hprev : ∀ t0, eastSeqCode X t0 L ∈ prev)
    (hchk : checkStepEq (3 ^ L) prev next bans = true)
    (hban_sub : ∀ b ∈ bans, (b / 3 ^ (L + 1 - 4), (toSymsFwd (L + 1) b).drop 4) ∈ allBansTagged) :
    ∀ t0, eastSeqCode X t0 (L + 1) ∈ next := by
  unfold checkStepEq at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨hsp, hsb⟩, heq⟩ := hchk
  intro t0
  rw [← heq]
  have hM3 : 3 ^ L % 3 = 0 := by
    have h1 : L = (L - 1) + 1 := by omega
    rw [h1, Nat.pow_succ]; omega
  have hcode : eastSeqCode X t0 (L + 1) = 3 * eastSeqCode X t0 L + eastSym X (t0 + L) := by
    change eastSeqCode X t0 L * 3 + eastSym X (t0 + L) = _; omega
  rw [hcode]
  apply stepLegal_mem (3 ^ L) hM3 prev bans hsp hsb
    (eastSeqCode X t0 L) (eastSym X (t0 + L))
    (hprev t0) (eastSym_lt_3 X (t0 + L)) (eastSeqCode_lt X t0 L)
  · rw [← hcode, eastSeqCode_shift_mod X t0 L]; exact hprev (t0 + 1)
  · intro hmem_ban
    rw [← hcode] at hmem_ban
    exact not_mem_allBansTagged hX t0 (L + 1) (by omega) (by omega) (hban_sub _ hmem_ban)

private theorem eastSeqCode_mem_legal10 {X : Nat → Int → Bool} (hX : IsR30 X) :
    ∀ t0, eastSeqCode X t0 10 ∈ legal10List := by
  have h3 : ∀ t0, eastSeqCode X t0 3 ∈ legal3List := fun t0 => (east_boundary_elementary_bans hX t0).2.2
  have h4 : ∀ t0, eastSeqCode X t0 4 ∈ legal4List :=
    step_legal_of_check hX 3 (by omega) (by omega) _ _ bans4List h3 sftSteps_true.1
      (fun b hb => by
        unfold allBansTagged; simp only [List.mem_append, List.mem_map]
        left; left; left; left; left; left; left; exact ⟨b, hb, by simp⟩)
  have h5 : ∀ t0, eastSeqCode X t0 5 ∈ legal5List :=
    step_legal_of_check hX 4 (by omega) (by omega) _ _ bans5List h4 sftSteps_true.2.1
      (fun b hb => by
        unfold allBansTagged; simp only [List.mem_append, List.mem_map]
        left; left; left; left; left; left; right; exact ⟨b, hb, rfl⟩)
  have h6 : ∀ t0, eastSeqCode X t0 6 ∈ legal6List :=
    step_legal_of_check hX 5 (by omega) (by omega) _ _ bans6List h5 sftSteps_true.2.2.1
      (fun b hb => by
        unfold allBansTagged; simp only [List.mem_append, List.mem_map]
        left; left; left; left; left; right; exact ⟨b, hb, rfl⟩)
  have h7 : ∀ t0, eastSeqCode X t0 7 ∈ legal7List :=
    step_legal_of_check hX 6 (by omega) (by omega) _ _ bans7List h6 sftSteps_true.2.2.2.1
      (fun b hb => by
        unfold allBansTagged; simp only [List.mem_append, List.mem_map]
        left; left; left; left; right; exact ⟨b, hb, rfl⟩)
  have h8 : ∀ t0, eastSeqCode X t0 8 ∈ legal8List :=
    step_legal_of_check hX 7 (by omega) (by omega) _ _ bans8List h7 sftSteps_true.2.2.2.2.1
      (fun b hb => by
        unfold allBansTagged; simp only [List.mem_append, List.mem_map]
        left; left; left; right; exact ⟨b, hb, rfl⟩)
  have h9 : ∀ t0, eastSeqCode X t0 9 ∈ legal9List :=
    step_legal_of_check hX 8 (by omega) (by omega) _ _ bans9List h8 sftSteps_true.2.2.2.2.2.1
      (fun b hb => by
        unfold allBansTagged; simp only [List.mem_append, List.mem_map]
        left; left; right; exact ⟨b, hb, rfl⟩)
  exact step_legal_of_check hX 9 (by omega) (by omega) _ _ bans10List h9 sftSteps_true.2.2.2.2.2.2
    (fun b hb => by
      unfold allBansTagged; simp only [List.mem_append, List.mem_map]
      left; right; exact ⟨b, hb, rfl⟩)

/-- Adjacency function for the `1,792`-vertex `L = 11` SFT graph. -/
def adj11Fn (u : Nat) : List Nat := adj11List.getD u []

/-- Unique vertex index `u < 1792` of `eastSeqCode X t0 10` in `legal10List` via `v11Tree`. -/
def vertexIdx11 (X : Nat → Int → Bool) (t0 : Nat) : Nat :=
  (bstLookup v11Tree (eastSeqCode X t0 10)).getD 0

private theorem checkTreeMatches_go_sound (t : NatBST) :
    ∀ (xs : List Nat) (i : Nat),
      checkTreeMatches.go t i xs = true →
      ∀ j, j < xs.length → bstLookup t (xs.getD j 0) = some (i + j)
  | [], _, _, _, hj => by simp at hj
  | x :: rest, i, hchk, j, hj => by
    unfold checkTreeMatches.go at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    cases j with
    | zero => simpa using hchk.1
    | succ j' =>
      have hrec := checkTreeMatches_go_sound t rest (i + 1) hchk.2 j' (by simp at hj; omega)
      simpa [show i + 1 + j' = i + (j' + 1) by omega] using hrec

private theorem checkWTreeMatches_go_sound (t : NatBST) :
    ∀ (ws : List Nat) (i : Nat),
      checkWTreeMatches.go t i ws = true →
      ∀ j, j < ws.length → bstLookup t (i + j) = some (ws.getD j 0)
  | [], _, _, _, hj => by simp at hj
  | w :: rest, i, hchk, j, hj => by
    unfold checkWTreeMatches.go at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    cases j with
    | zero => simpa using hchk.1
    | succ j' =>
      have hrec := checkWTreeMatches_go_sound t rest (i + 1) hchk.2 j' (by simp at hj; omega)
      simpa [show i + 1 + j' = i + (j' + 1) by omega] using hrec

private theorem checkB11Tree_go_sound (bs : List Nat) :
    ∀ (t : NatBST), checkB11Tree.go bs t = true → ∀ x, bstHas t x = true → x ∈ bs
  | .empty, _, x, h => by simp [bstHas, bstLookup] at h
  | .node k v l r, hchk, x, h => by
    unfold checkB11Tree.go at hchk
    simp only [Bool.and_eq_true] at hchk
    unfold bstHas bstLookup at h
    split at h
    · rename_i hxk
      have hx := beq_iff_eq.mp hxk; subst hx
      exact List.contains_iff_mem.mp hchk.1.1
    · split at h
      · exact checkB11Tree_go_sound bs l hchk.1.2 x h
      · exact checkB11Tree_go_sound bs r hchk.2 x h

/-- Sum of `f u` over all `u < n`. -/
def sumUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumUpTo f n + f n

private theorem checkSftAndCW11_go_sound :
    ∀ (us : List Nat) (adjs : List (List Nat)) (ws : List Nat) (u sumW edgeCnt : Nat),
      checkSftAndCW11.go u sumW edgeCnt us adjs ws = true →
      us.length = adjs.length ∧ us.length = ws.length ∧
      u + us.length = 1792 ∧
      sumW + sumUpTo (fun i => ws.getD i 0) us.length = 64869920 ∧
      ∀ i, i < us.length →
        let uCode := us.getD i 0
        let nbrs := adjs.getD i []
        let wu := ws.getD i 0
        (∀ v ∈ nbrs, v < 1792) ∧
        5046 ≤ wu ∧
        10000 * listSum w11Lookup nbrs ≤ 18545 * wu ∧
        ∀ s, s < 3 → ∀ vIdx,
          bstLookup v11Tree ((3 * uCode + s) % 59049) = some vIdx →
          vIdx ∈ nbrs ∨ bstHas b11Tree (3 * uCode + s) = true
  | [], [], [], u, sumW, edgeCnt, hchk => by
    unfold checkSftAndCW11.go at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    refine ⟨rfl, rfl, by simp; omega, by simp [sumUpTo]; omega, fun _ hi => by simp at hi⟩
  | uCode :: us, nbrs :: adjs, wu :: ws, u, sumW, edgeCnt, hchk => by
    unfold checkSftAndCW11.go at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨hclosed, ⟨hmin, hcw⟩⟩, hstep⟩, hrest⟩ := hchk
    obtain ⟨hl1, hl2, htot, hsum, hall⟩ :=
      checkSftAndCW11_go_sound us adjs ws (u + 1) (sumW + wu) (edgeCnt + nbrs.length) hrest
    refine ⟨by simp [hl1], by simp [hl2], by simp; omega, ?_, fun i hi => ?_⟩
    · have hshift : ∀ (n : Nat) (f : Nat → Nat),
          sumUpTo f (n + 1) = f 0 + sumUpTo (fun j => f (j + 1)) n := by
        intro n f
        induction n with
        | zero => simp [sumUpTo]
        | succ n ih =>
          unfold sumUpTo; rw [ih]; omega
      simp only [List.length_cons]
      rw [hshift us.length (fun i => (wu :: ws).getD i 0)]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      omega
    · cases i with
      | zero =>
        simp only [List.getD_cons_zero]
        refine ⟨fun v hv => decide_eq_true_eq.mp (List.all_eq_true.mp hclosed v hv), hmin, hcw,
          fun s hs vIdx hv => ?_⟩
        have hs_mem : s ∈ ([0, 1, 2] : List Nat) := by
          match s with | 0 | 1 | 2 => simp | _ + 3 => omega
        have hst := List.all_eq_true.mp hstep s hs_mem
        rw [hv] at hst
        rw [Bool.or_eq_true] at hst
        rcases hst with hmem | hban
        · exact Or.inl (List.contains_iff_mem.mp hmem)
        · exact Or.inr hban
      | succ i' =>
        simp only [List.getD_cons_succ, List.length_cons] at hi ⊢
        exact hall i' (by omega)
  | [], _ :: _, _, _, _, _, hchk => by unfold checkSftAndCW11.go at hchk; contradiction
  | [], [], _ :: _, _, _, _, hchk => by unfold checkSftAndCW11.go at hchk; contradiction
  | _ :: _, [], _, _, _, _, hchk => by unfold checkSftAndCW11.go at hchk; contradiction
  | _ :: _, _ :: _, [], _, _, _, hchk => by unfold checkSftAndCW11.go at hchk; contradiction

private theorem sftAndCW11_parts :
    legal10List.length = 1792 ∧
    adj11List.length = 1792 ∧
    weights11List.length = 1792 ∧
    (∀ j, j < 1792 → bstLookup v11Tree (legal10List.getD j 0) = some j) ∧
    (∀ j, j < 1792 → w11Lookup j = weights11List.getD j 0) ∧
    (∀ x, bstHas b11Tree x = true → x ∈ bans11List) ∧
    sumUpTo w11Lookup 1792 = 64869920 ∧
    (∀ u, u < 1792 →
      (∀ v ∈ adj11Fn u, v < 1792) ∧
      5046 ≤ w11Lookup u ∧
      10000 * listSum w11Lookup (adj11Fn u) ≤ 18545 * w11Lookup u ∧
      ∀ s, s < 3 → ∀ vIdx,
        bstLookup v11Tree ((3 * legal10List.getD u 0 + s) % 59049) = some vIdx →
        vIdx ∈ adj11Fn u ∨ bstHas b11Tree (3 * legal10List.getD u 0 + s) = true) := by
  have h := sftAndCW11_true
  unfold checkSftAndCW11 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨_, hvTree⟩, hwTree⟩, hbTree⟩, hgo⟩ := h
  obtain ⟨hl1, hl2, htot, hsum, hall⟩ := checkSftAndCW11_go_sound legal10List adj11List weights11List 0 0 0 hgo
  have hlen10 : legal10List.length = 1792 := by omega
  have hlenA : adj11List.length = 1792 := by omega
  have hlenW : weights11List.length = 1792 := by omega
  have hv_ok : ∀ j, j < 1792 → bstLookup v11Tree (legal10List.getD j 0) = some j := by
    intro j hj
    simpa using checkTreeMatches_go_sound v11Tree legal10List 0 hvTree j (by omega)
  have hw_ok : ∀ j, j < 1792 → w11Lookup j = weights11List.getD j 0 := by
    intro j hj
    have hk := checkWTreeMatches_go_sound wTree11 weights11List 0 hwTree j (by omega)
    simp only [Nat.zero_add] at hk
    unfold w11Lookup; rw [hk]; rfl
  have hsum_eq : sumUpTo w11Lookup 1792 = 64869920 := by
    have hcongr : ∀ n, n ≤ 1792 → sumUpTo w11Lookup n = sumUpTo (fun i => weights11List.getD i 0) n := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn; unfold sumUpTo; rw [ih (by omega), hw_ok n (by omega)]
    rw [hcongr 1792 (Nat.le_refl _), ← hlen10]; omega
  refine ⟨hlen10, hlenA, hlenW, hv_ok, hw_ok, checkB11Tree_go_sound bans11List b11Tree hbTree, hsum_eq, ?_⟩
  intro u hu
  have hu' := hall u (by omega)
  rw [← hw_ok u hu] at hu'
  exact hu'

private theorem mem_iff_exists_getD {xs : List Nat} {x : Nat} :
    x ∈ xs → ∃ i, i < xs.length ∧ xs.getD i 0 = x := by
  intro hx
  induction xs with
  | nil => simp at hx
  | cons a rest ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨i, hi, heq⟩ := ih hx'
      exact ⟨i + 1, by simp; omega, by simpa using heq⟩

/-- **Headline 4:** Exact `L = 11` SFT graph walk soundness on every `IsR30 X`:
    for every `t0 : Nat`, `vertexIdx11 X t0 < 1792`, `legal10List.getD (vertexIdx11 X t0) 0 = eastSeqCode X t0 10`,
    and the next step `vertexIdx11 X (t0 + 1)` is a directed edge in `adj11Fn (vertexIdx11 X t0)`. -/
theorem east_sft11_walk_sound {X : Nat → Int → Bool} (hX : IsR30 X) (t0 : Nat) :
    vertexIdx11 X t0 < 1792 ∧
    legal10List.getD (vertexIdx11 X t0) 0 = eastSeqCode X t0 10 ∧
    vertexIdx11 X (t0 + 1) ∈ adj11Fn (vertexIdx11 X t0) := by
  obtain ⟨hlen10, _, _, hv_ok, _, hb_ok, _, hall⟩ := sftAndCW11_parts
  have hmem0 := eastSeqCode_mem_legal10 hX t0
  have hmem1 := eastSeqCode_mem_legal10 hX (t0 + 1)
  obtain ⟨u, hu_lt, hu_eq⟩ := mem_iff_exists_getD hmem0
  obtain ⟨v, hv_lt, hv_eq⟩ := mem_iff_exists_getD hmem1
  have hu_lt' : u < 1792 := by omega
  have hv_lt' : v < 1792 := by omega
  have hlu : bstLookup v11Tree (eastSeqCode X t0 10) = some u := by
    rw [← hu_eq]; exact hv_ok u hu_lt'
  have hlv : bstLookup v11Tree (eastSeqCode X (t0 + 1) 10) = some v := by
    rw [← hv_eq]; exact hv_ok v hv_lt'
  have hidx0 : vertexIdx11 X t0 = u := by unfold vertexIdx11; rw [hlu]; rfl
  have hidx1 : vertexIdx11 X (t0 + 1) = v := by unfold vertexIdx11; rw [hlv]; rfl
  refine ⟨by omega, by rw [hidx0, hu_eq], ?_⟩
  rw [hidx0, hidx1]
  have hstep := (hall u hu_lt').2.2.2 (eastSym X (t0 + 10)) (eastSym_lt_3 X (t0 + 10)) v
  have hcode11 : 3 * legal10List.getD u 0 + eastSym X (t0 + 10) = eastSeqCode X t0 11 := by
    rw [hu_eq]
    change 3 * eastSeqCode X t0 10 + eastSym X (t0 + 10) = eastSeqCode X t0 10 * 3 + eastSym X (t0 + 10)
    omega
  have hmod : (3 * legal10List.getD u 0 + eastSym X (t0 + 10)) % 59049 = eastSeqCode X (t0 + 1) 10 := by
    rw [hcode11, show (59049 : Nat) = 3 ^ 10 by decide]
    exact eastSeqCode_shift_mod X t0 10
  rcases hstep (by rw [hmod]; exact hlv) with hmem | hban
  · exact hmem
  · exfalso
    rw [hcode11] at hban
    have hmem_ban := hb_ok _ hban
    apply not_mem_allBansTagged hX t0 11 (by omega) (by omega)
    unfold allBansTagged
    simp only [List.mem_append, List.mem_map]
    right
    exact ⟨eastSeqCode X t0 11, hmem_ban, by rfl⟩

/-! ## Section 6: General Collatz–Wielandt walk-count theorem & `L = 11` capacity bound -/

/-- Number of `k`-step directed walks in `adj` starting at vertex `u`. -/
def walkCountIdx (adj : Nat → List Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, u => listSum (walkCountIdx adj k) (adj u)

/-- Weighted sum of `k`-step walks in `adj` starting at vertex `u`. -/
def walkWeightIdx (adj : Nat → List Nat) (w : Nat → Nat) : Nat → Nat → Nat
  | 0, u => w u
  | k + 1, u => listSum (walkWeightIdx adj w k) (adj u)

/-- Total number of `k`-step directed walks over vertices `0 .. V - 1`. -/
def totalWalksIdx (V : Nat) (adj : Nat → List Nat) (k : Nat) : Nat :=
  sumUpTo (walkCountIdx adj k) V

private theorem listSum_mono (f g : Nat → Nat) (l : List Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    listSum f l ≤ listSum g l := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons hd tl ih =>
    unfold listSum
    have h1 := h hd (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem listSum_mul_left (c : Nat) (f : Nat → Nat) (l : List Nat) :
    c * listSum f l = listSum (fun x => c * f x) l := by
  induction l with
  | nil => simp [listSum]
  | cons hd tl ih =>
    unfold listSum; rw [Nat.mul_add, ih]

private theorem sumUpTo_mono (f g : Nat → Nat) (n : Nat) (h : ∀ u, u < n → f u ≤ g u) :
    sumUpTo f n ≤ sumUpTo g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    unfold sumUpTo
    have h1 := ih (fun u hu => h u (by omega))
    have h2 := h n (by omega)
    omega

private theorem sumUpTo_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    c * sumUpTo f n = sumUpTo (fun u => c * f u) n := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih =>
    unfold sumUpTo; rw [Nat.mul_add, ih]

/-- **Headline 5:** Reusable pure-integer Collatz–Wielandt walk-count bound for any directed graph
    `(V, adj)` and vertex weights `w`: if `vMin ≤ w u` and `q * ∑_{v ∈ adj u} w v ≤ p * w u` for
    all `u < V`, then `vMin * q ^ k * totalWalksIdx V adj k ≤ p ^ k * sumUpTo w V` for every `k`. -/
theorem cw_totalWalksIdx_bound (V : Nat) (adj : Nat → List Nat) (w : Nat → Nat) (p q vMin : Nat)
    (hclosed : ∀ u, u < V → ∀ v ∈ adj u, v < V)
    (hvMin : ∀ u, u < V → vMin ≤ w u)
    (hCW : ∀ u, u < V → q * listSum w (adj u) ≤ p * w u) :
    ∀ k, vMin * q ^ k * totalWalksIdx V adj k ≤ p ^ k * sumUpTo w V := by
  have hwt : ∀ k u, u < V → q ^ k * walkWeightIdx adj w k u ≤ p ^ k * w u := by
    intro k
    induction k with
    | zero => intro u _; simp [walkWeightIdx]
    | succ k ih =>
      intro u hu
      unfold walkWeightIdx
      have hstep : q ^ k * listSum (walkWeightIdx adj w k) (adj u) ≤ p ^ k * listSum w (adj u) := by
        rw [listSum_mul_left, listSum_mul_left]
        exact listSum_mono _ _ (adj u) (fun v hv => ih v (hclosed u hu v hv))
      calc
        q ^ (k + 1) * listSum (walkWeightIdx adj w k) (adj u)
            = q * (q ^ k * listSum (walkWeightIdx adj w k) (adj u)) := by
              rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm]
        _ ≤ q * (p ^ k * listSum w (adj u)) := Nat.mul_le_mul_left q hstep
        _ = p ^ k * (q * listSum w (adj u)) := by rw [Nat.mul_left_comm]
        _ ≤ p ^ k * (p * w u) := Nat.mul_le_mul_left (p ^ k) (hCW u hu)
        _ = p ^ (k + 1) * w u := by rw [Nat.pow_succ, Nat.mul_assoc]
  have hcnt : ∀ k u, u < V → vMin * walkCountIdx adj k u ≤ walkWeightIdx adj w k u := by
    intro k
    induction k with
    | zero => intro u hu; unfold walkCountIdx walkWeightIdx; simpa using hvMin u hu
    | succ k ih =>
      intro u hu
      unfold walkCountIdx walkWeightIdx
      rw [listSum_mul_left]
      exact listSum_mono _ _ (adj u) (fun v hv => ih v (hclosed u hu v hv))
  intro k
  unfold totalWalksIdx
  rw [sumUpTo_mul_left, sumUpTo_mul_left]
  refine sumUpTo_mono _ _ V fun u hu => ?_
  calc
    vMin * q ^ k * walkCountIdx adj k u
        = q ^ k * (vMin * walkCountIdx adj k u) := by rw [Nat.mul_comm vMin (q ^ k), Nat.mul_assoc]
    _ ≤ q ^ k * walkWeightIdx adj w k u := Nat.mul_le_mul_left (q ^ k) (hcnt k u hu)
    _ ≤ p ^ k * w u := hwt k u hu

/-- **Headline 6:** Pure-integer `L = 11` Collatz–Wielandt walk-count bound (`1,792` vertices,
    `3,263` edges, `p = 18545`, `q = 10000`, `vMin = 5046`, `sumV = 64869920`):
    for every `k : Nat`, `5046 * 10000 ^ k * totalWalksIdx 1792 adj11Fn k ≤ 18545 ^ k * 64869920`,
    with `18545 ^ 4 < 12 * 10000 ^ 4 < 14 * 10000 ^ 4` (giving rate `≤ 0.44552` bits/tick,
    strictly tighter than `log₂(14) / 8 ≈ 0.47592` bits/tick). -/
theorem east_capacity_L11_cw_bound :
    (∀ k, 5046 * 10000 ^ k * totalWalksIdx 1792 adj11Fn k ≤ 18545 ^ k * 64869920) ∧
    (18545 ^ 4 < 12 * 10000 ^ 4) ∧
    (18545 ^ 4 < 14 * 10000 ^ 4) := by
  obtain ⟨_, _, _, _, _, _, hsum, hall⟩ := sftAndCW11_parts
  refine ⟨?_, by decide, by decide⟩
  rw [← hsum]
  exact cw_totalWalksIdx_bound 1792 adj11Fn w11Lookup 18545 10000 5046
    (fun u hu => (hall u hu).1)
    (fun u hu => (hall u hu).2.1)
    (fun u hu => (hall u hu).2.2.1)

/-! ## Section 7: Direct center-word & edge-class counting bounds (`≤ 0.44552` bits/tick) -/

/-- Explicit list of all `k`-step walks in `adj` starting at `u`. -/
def walksFrom (adj : Nat → List Nat) : Nat → Nat → List (List Nat)
  | 0, u => [[u]]
  | k + 1, u => (adj u).flatMap fun v => (walksFrom adj k v).map (u :: ·)

/-- Explicit list of all `k`-step walks in `(V, adj)`. -/
def allWalks (V : Nat) (adj : Nat → List Nat) (k : Nat) : List (List Nat) :=
  (List.range V).flatMap fun u => walksFrom adj k u

private theorem length_flatMap_eq_listSum {α : Type} (f : Nat → List α) :
    ∀ l : List Nat, (l.flatMap f).length = listSum (fun x => (f x).length) l
  | [] => rfl
  | x :: xs => by
    simp only [List.flatMap_cons, List.length_append, listSum, length_flatMap_eq_listSum f xs]

private theorem length_walksFrom (adj : Nat → List Nat) :
    ∀ k u, (walksFrom adj k u).length = walkCountIdx adj k u
  | 0, _ => rfl
  | k + 1, u => by
    unfold walksFrom walkCountIdx
    rw [length_flatMap_eq_listSum]
    have hcongr : ∀ l, listSum (fun v => ((walksFrom adj k v).map (u :: ·)).length) l =
        listSum (walkCountIdx adj k) l := by
      intro l
      induction l with
      | nil => rfl
      | cons hd tl ih =>
        unfold listSum; rw [List.length_map, length_walksFrom adj k hd, ih]
    exact hcongr (adj u)

private theorem length_allWalks (V : Nat) (adj : Nat → List Nat) (k : Nat) :
    (allWalks V adj k).length = totalWalksIdx V adj k := by
  unfold allWalks totalWalksIdx
  have hgen : ∀ n, ((List.range n).flatMap fun u => walksFrom adj k u).length =
      sumUpTo (walkCountIdx adj k) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih,
          List.flatMap_singleton, length_walksFrom]
      rfl
  exact hgen V

/-- The `k`-step vertex walk of `X` in the `L = 11` SFT graph starting at time `0`. -/
def eastWalk11 (X : Nat → Int → Bool) (k : Nat) : List Nat :=
  (List.range (k + 1)).map fun i => vertexIdx11 X i

private theorem eastWalk11_mem_walksFrom {X : Nat → Int → Bool} (hX : IsR30 X) :
    ∀ k t0, ((List.range (k + 1)).map fun i => vertexIdx11 X (t0 + i)) ∈
      walksFrom adj11Fn k (vertexIdx11 X t0)
  | 0, t0 => by simp [walksFrom]
  | k + 1, t0 => by
    have hstep := (east_sft11_walk_sound hX t0).2.2
    have hrec := eastWalk11_mem_walksFrom hX k (t0 + 1)
    unfold walksFrom
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero]
    apply List.mem_flatMap.mpr
    refine ⟨vertexIdx11 X (t0 + 1), hstep, ?_⟩
    apply List.mem_map.mpr
    refine ⟨(List.range (k + 1)).map fun i => vertexIdx11 X (t0 + 1 + i), hrec, ?_⟩
    congr 1
    apply List.map_congr_left
    intro i _
    simp [Function.comp_apply, Nat.add_assoc, Nat.add_comm 1 i]

private theorem eastWalk11_mem_allWalks {X : Nat → Int → Bool} (hX : IsR30 X) (k : Nat) :
    eastWalk11 X k ∈ allWalks 1792 adj11Fn k := by
  unfold allWalks eastWalk11
  apply List.mem_flatMap.mpr
  refine ⟨vertexIdx11 X 0, List.mem_range.mpr (east_sft11_walk_sound hX 0).1, ?_⟩
  simpa using eastWalk11_mem_walksFrom hX k 0

private theorem eastSym_eq_of_eastSeqCode_eq {X Y : Nat → Int → Bool} {t0 : Nat} :
    ∀ {L : Nat}, eastSeqCode X t0 L = eastSeqCode Y t0 L →
      ∀ j, j < L → eastSym X (t0 + j) = eastSym Y (t0 + j)
  | 0, _, _, hj => by omega
  | L + 1, heq, j, hj => by
    have hdiv : eastSeqCode X t0 L = eastSeqCode Y t0 L := by
      have hx := (eastSeqCode_div_mod X t0 L).1
      have hy := (eastSeqCode_div_mod Y t0 L).1
      rw [heq] at hx; rw [← hx, hy]
    have hmod : eastSym X (t0 + L) = eastSym Y (t0 + L) := by
      have hx := (eastSeqCode_div_mod X t0 L).2
      have hy := (eastSeqCode_div_mod Y t0 L).2
      rw [heq] at hx; rw [← hx, hy]
    by_cases hlt : j < L
    · exact eastSym_eq_of_eastSeqCode_eq hdiv j hlt
    · have hjeq : j = L := by omega
      subst j; exact hmod

private theorem eastSym_eq_of_eastWalk11_eq {X Y : Nat → Int → Bool}
    (hX : IsR30 X) (hY : IsR30 Y) {k : Nat}
    (hw : eastWalk11 X k = eastWalk11 Y k) :
    ∀ t, t < 10 + k → eastSym X t = eastSym Y t := by
  have hidx : ∀ i, i ≤ k → vertexIdx11 X i = vertexIdx11 Y i := by
    intro i hi
    have h := congrArg (fun l => l[i]?) hw
    simp [eastWalk11, show i < k + 1 by omega] at h
    exact h
  intro t ht
  by_cases ht10 : t < 10
  · have h0 := hidx 0 (Nat.zero_le k)
    have hseq : eastSeqCode X 0 10 = eastSeqCode Y 0 10 := by
      rw [← (east_sft11_walk_sound hX 0).2.1, ← (east_sft11_walk_sound hY 0).2.1, h0]
    simpa using eastSym_eq_of_eastSeqCode_eq hseq t ht10
  · let i := t - 9
    have hi : i ≤ k := by omega
    have hseq : eastSeqCode X i 10 = eastSeqCode Y i 10 := by
      rw [← (east_sft11_walk_sound hX i).2.1, ← (east_sft11_walk_sound hY i).2.1, hidx i hi]
    have hsym := eastSym_eq_of_eastSeqCode_eq hseq 9 (by omega)
    simpa [show i + 9 = t by omega] using hsym

/-- Finite cover of all length-`T` center words beside a fixed left half `x₀`, of length
    `totalWalksIdx 1792 adj11Fn (T / 2 - 9)`. -/
theorem centreWord_cover_L11 (x₀ : Int → Bool) (T : Nat) :
    ∃ W : List (List Bool),
      W.length = totalWalksIdx 1792 adj11Fn (T / 2 - 9) ∧
      ∀ x : Int → Bool, (∀ p : Int, p ≤ 0 → x p = x₀ p) → centreWord x T ∈ W := by
  let k := T / 2 - 9
  let pick : List Nat → List Bool := fun w =>
    @dite (List Bool)
      (∃ x : Int → Bool, (∀ p : Int, p ≤ 0 → x p = x₀ p) ∧ eastWalk11 (evol x) k = w)
      (Classical.propDecidable _)
      (fun h => centreWord (Classical.choose h) T)
      (fun _ => [])
  refine ⟨(allWalks 1792 adj11Fn k).map pick, ?_, ?_⟩
  · rw [List.length_map, length_allWalks]
  · intro x hx
    have hmem : eastWalk11 (evol x) k ∈ allWalks 1792 adj11Fn k :=
      eastWalk11_mem_allWalks (evol_isR30 x) k
    have hex : ∃ y : Int → Bool, (∀ p : Int, p ≤ 0 → y p = x₀ p) ∧ eastWalk11 (evol y) k = eastWalk11 (evol x) k :=
      ⟨x, hx, rfl⟩
    have hpick : pick (eastWalk11 (evol x) k) = centreWord (Classical.choose hex) T := by
      simp [pick, hex]
    have hchoose := Classical.choose_spec hex
    have hsym : ∀ t, t < 10 + k → eastSym (evol (Classical.choose hex)) t = eastSym (evol x) t :=
      eastSym_eq_of_eastWalk11_eq (evol_isR30 _) (evol_isR30 _) hchoose.2
    have hc : centreWord (Classical.choose hex) T = centreWord x T := by
      unfold centreWord
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      exact (east_boundary_determines_center_column (evol_isR30 _) (evol_isR30 _)).2 T
        (fun p hp => by show Classical.choose hex p = x p; rw [hchoose.1 p hp, hx p hp])
        (fun t ht => hsym t (by omega))
        (fun t ht => (eastSym_eq_iff_bits (hsym t (by omega))).1)
        (i + 1) (by omega)
    rw [← hc, ← hpick]
    exact List.mem_map_of_mem hmem

/-- **Headline 7:** Direct `L = 11` center-word counting bound beside every fixed left half
    (tightening `Rule30FreeRightWords.nodup_prefix_le` from `0.47592` to `≤ 0.44552` bits/tick):
    every duplicate-free list `l` of length-`T` center words occurring beside `x₀` satisfies
    `l.length ≤ totalWalksIdx 1792 adj11Fn (T / 2 - 9)` and
    `5046 * 10000 ^ (T / 2 - 9) * l.length ≤ 18545 ^ (T / 2 - 9) * 64869920`. -/
theorem nodup_centreWord_le_L11 (x₀ : Int → Bool) (T : Nat) (l : List (List Bool)) (hl : l.Nodup)
    (hocc : ∀ w ∈ l, ∃ x : Int → Bool, (∀ p : Int, p ≤ 0 → x p = x₀ p) ∧ centreWord x T = w) :
    l.length ≤ totalWalksIdx 1792 adj11Fn (T / 2 - 9) ∧
    5046 * 10000 ^ (T / 2 - 9) * l.length ≤ 18545 ^ (T / 2 - 9) * 64869920 := by
  obtain ⟨W, hWlen, hW⟩ := centreWord_cover_L11 x₀ T
  have hle : l.length ≤ totalWalksIdx 1792 adj11Fn (T / 2 - 9) := by
    rw [← hWlen]
    refine List.Nodup.length_le_of_subset hl fun w hw => ?_
    obtain ⟨x, hx, rfl⟩ := hocc w hw
    exact hW x hx
  refine ⟨hle, Nat.le_trans (Nat.mul_le_mul_left _ hle) (east_capacity_L11_cw_bound.1 (T / 2 - 9))⟩

private def edgeLeft (m n : Nat) (p : Int) : Bool :=
  if p < -(m : Int) then false
  else if p = -(m : Int) then true
  else n.testBit (p + (m : Int) - 1).toNat

private theorem exists_testBit : ∀ (m : Nat) (f : Nat → Bool),
    ∃ n, n < 2 ^ m ∧ ∀ i, i < m → n.testBit i = f i
  | 0, _ => ⟨0, by decide, fun _ hi => by omega⟩
  | m + 1, f => by
    obtain ⟨n, hn, hnf⟩ := exists_testBit m f
    refine ⟨if f m then n ||| (1 <<< m) else n, ?_, fun i hi => ?_⟩
    · split
      · exact Nat.or_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (by omega)))
          (by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega))
      · exact Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (by omega))
    · by_cases him : i < m
      · split
        · rw [Nat.testBit_or, Nat.testBit_shiftLeft]
          simp [show ¬ m ≤ i by omega, hnf i him]
        · exact hnf i him
      · have hieq : i = m := by omega
        subst i
        have hhi : n.testBit m = false := Nat.testBit_lt_two_pow hn
        split
        · rename_i hfm; rw [Nat.testBit_or, Nat.testBit_shiftLeft, hhi, hfm]; simp
        · rename_i hfm
          cases h : f m
          · exact hhi
          · exact (hfm h).elim

private theorem length_flatMap_le {α β : Type} {U : Nat} (f : α → List β) :
    ∀ (l : List α), (∀ a ∈ l, (f a).length ≤ U) → (l.flatMap f).length ≤ l.length * U
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := length_flatMap_le f l (fun b hb => h b (List.mem_cons_of_mem _ hb))
    omega

/-- **Headline 8:** Direct `L = 11` left-edge class counting bound (tightening
    `Rule30FreeRightWords.nodup_edge_class_le` from `2 ^ m * 14 ^ ⌈T / 8⌉` to `≤ 0.44552` bits/tick):
    over all configurations with leftmost black cell at `-m`, every duplicate-free list `l` of
    center columns `columnWord x T` satisfies
    `l.length ≤ 2 ^ m * totalWalksIdx 1792 adj11Fn (T / 2 - 9)` and
    `5046 * 10000 ^ (T / 2 - 9) * l.length ≤ 2 ^ m * 18545 ^ (T / 2 - 9) * 64869920`. -/
theorem nodup_edge_class_le_L11 (m T : Nat) (l : List (List Bool)) (hl : l.Nodup)
    (hocc : ∀ w ∈ l, ∃ x : Int → Bool,
      (x (-(m : Int)) = true ∧ ∀ p : Int, p < -(m : Int) → x p = false) ∧ columnWord x T = w) :
    l.length ≤ 2 ^ m * totalWalksIdx 1792 adj11Fn (T / 2 - 9) ∧
    5046 * 10000 ^ (T / 2 - 9) * l.length ≤ 2 ^ m * 18545 ^ (T / 2 - 9) * 64869920 := by
  obtain ⟨F, hF⟩ := Classical.axiomOfChoice fun y => centreWord_cover_L11 y T
  let W := (List.range (2 ^ m)).flatMap fun n => (F (edgeLeft m n)).map (edgeLeft m n 0 :: ·)
  have hWlen : W.length ≤ 2 ^ m * totalWalksIdx 1792 adj11Fn (T / 2 - 9) := by
    have h := length_flatMap_le (U := totalWalksIdx 1792 adj11Fn (T / 2 - 9))
      (fun n => (F (edgeLeft m n)).map (edgeLeft m n 0 :: ·)) (List.range (2 ^ m))
      (fun n _ => by rw [List.length_map, (hF _).1]; exact Nat.le_refl _)
    rwa [List.length_range] at h
  have hle : l.length ≤ 2 ^ m * totalWalksIdx 1792 adj11Fn (T / 2 - 9) := by
    refine Nat.le_trans (List.Nodup.length_le_of_subset hl fun w hw => ?_) hWlen
    obtain ⟨x, ⟨hlo, hwhite⟩, rfl⟩ := hocc w hw
    obtain ⟨n, hn, hnx⟩ := exists_testBit m fun i => x ((i : Int) + 1 - (m : Int))
    have hagree : ∀ p : Int, p ≤ 0 → x p = edgeLeft m n p := by
      intro p hp
      unfold edgeLeft
      by_cases h1 : p < -(m : Int)
      · simp only [h1, ↓reduceIte]; exact hwhite p h1
      · simp only [h1, ↓reduceIte]
        by_cases h2 : p = -(m : Int)
        · simp only [h2, ↓reduceIte]; exact hlo
        · simp only [h2, ↓reduceIte]
          rw [hnx _ (by omega)]
          congr 1; omega
    have hcol : columnWord x T = x 0 :: centreWord x T := by
      simp only [columnWord, centreWord, List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    rw [hcol, hagree 0 (Int.le_refl 0)]
    exact List.mem_flatMap.2 ⟨n, List.mem_range.2 hn, List.mem_map_of_mem ((hF _).2 x hagree)⟩
  refine ⟨hle, ?_⟩
  calc
    5046 * 10000 ^ (T / 2 - 9) * l.length
        ≤ 5046 * 10000 ^ (T / 2 - 9) * (2 ^ m * totalWalksIdx 1792 adj11Fn (T / 2 - 9)) :=
          Nat.mul_le_mul_left _ hle
    _ = 2 ^ m * (5046 * 10000 ^ (T / 2 - 9) * totalWalksIdx 1792 adj11Fn (T / 2 - 9)) := by
          rw [Nat.mul_left_comm]
    _ ≤ 2 ^ m * (18545 ^ (T / 2 - 9) * 64869920) :=
          Nat.mul_le_mul_left _ (east_capacity_L11_cw_bound.1 (T / 2 - 9))
    _ = 2 ^ m * 18545 ^ (T / 2 - 9) * 64869920 := by
          rw [Nat.mul_assoc]

/-! ## Section 8: Exact all-`N` third-from-right Boolean influence `Inf_{+(N-2)}(F_N) = (2 * N - 1) * 2^{-N}` -/

/-! ### Exact physical bridge for `Inf_{+(N-2)}(F_N) = (2 * N - 1) * 2^{-N}` (ALL `N ≥ 2`) -/

/-- Scaled Markov sequence `cSeq N = ∑_{s ∈ {16..19}} (A_2^N r)(s) = 4^(N + 1) * Inf_{+(N-2)}(F_N)`. -/
def cSeq (N : Nat) : Int :=
  let v := applyA2Iter N rVec
  v 16 + v 17 + v 18 + v 19

private theorem applyA2_add (u v : Nat → Int) (s : Nat) :
    applyA2 (fun x => u x + v x) s = applyA2 u s + applyA2 v s := by
  dsimp only [applyA2]; omega

private theorem applyA2_sub (u v : Nat → Int) (s : Nat) :
    applyA2 (fun x => u x - v x) s = applyA2 u s - applyA2 v s := by
  dsimp only [applyA2]; omega

private theorem applyA2_mul (c : Int) (v : Nat → Int) (s : Nat) :
    applyA2 (fun x => c * v x) s = c * applyA2 v s := by
  unfold applyA2; rw [Int.mul_add, Int.mul_add, Int.mul_add]

private theorem applyA2_congr (u v : Nat → Int) (h : ∀ s, s < 32 → u s = v s) :
    ∀ s, s < 32 → applyA2 u s = applyA2 v s := by
  intro s hs
  have hlt := List.all_eq_true.mp m2Step_bits_lt_32 s (List.mem_range.mpr hs)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
  unfold applyA2
  rw [h _ hlt.1.1.1, h _ hlt.1.1.2, h _ hlt.1.2, h _ hlt.2]

private theorem applyA2Tab_spec (v : Nat → Int) (tab : List Int)
    (htab : ∀ s, s < 32 → tab.getD s 0 = v s) :
    ∀ s, s < 32 → (applyA2Tab tab).getD s 0 = applyA2 v s := by
  intro s hs
  have hlt := List.all_eq_true.mp m2Step_bits_lt_32 s (List.mem_range.mpr hs)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
  unfold applyA2Tab applyA2
  have hget : ((List.range 32).map (fun x =>
      tab.getD (m2Step x 0 0) 0 + tab.getD (m2Step x 0 1) 0 +
      tab.getD (m2Step x 1 0) 0 + tab.getD (m2Step x 1 1) 0)).getD s 0 =
      tab.getD (m2Step s 0 0) 0 + tab.getD (m2Step s 0 1) 0 +
      tab.getD (m2Step s 1 0) 0 + tab.getD (m2Step s 1 1) 0 := by
    rw [List.getD_eq_getElem?_getD]; simp [hs]
  rw [hget, htab _ hlt.1.1.1, htab _ hlt.1.1.2, htab _ hlt.1.2, htab _ hlt.2]

private theorem applyA2_rec_zero (s : Nat) (hs : s < 32) :
    applyA2Iter 4 rVec s - 4 * applyA2Iter 3 rVec s + 4 * applyA2Iter 2 rVec s = 0 := by
  have hr0 : ∀ x, x < 32 → rVecTab.getD x 0 = rVec x := by
    intro x hx; unfold rVecTab; rw [List.getD_eq_getElem?_getD]; simp [hx]
  have hr1 : ∀ x, x < 32 → a1Tab.getD x 0 = applyA2Iter 1 rVec x := applyA2Tab_spec _ _ hr0
  have hr2 : ∀ x, x < 32 → a2Tab.getD x 0 = applyA2Iter 2 rVec x := applyA2Tab_spec _ _ hr1
  have hr3 : ∀ x, x < 32 → a3Tab.getD x 0 = applyA2Iter 3 rVec x := applyA2Tab_spec _ _ hr2
  have hr4 : ∀ x, x < 32 → a4Tab.getD x 0 = applyA2Iter 4 rVec x := applyA2Tab_spec _ _ hr3
  have h0 := beq_iff_eq.mp (List.all_eq_true.mp checkA2AnnihilatorTab_true s (List.mem_range.mpr hs))
  rw [hr4 s hs, hr3 s hs, hr2 s hs] at h0
  exact h0

private theorem applyA2Iter_rec_all :
    ∀ k s, s < 32 →
      applyA2Iter (k + 4) rVec s =
        4 * applyA2Iter (k + 3) rVec s - 4 * applyA2Iter (k + 2) rVec s
  | 0, s, hs => by have h := applyA2_rec_zero s hs; simp only [Nat.zero_add]; omega
  | k + 1, s, hs => by
    have h1 : applyA2Iter (k + 1 + 4) rVec s = applyA2 (applyA2Iter (k + 4) rVec) s := rfl
    rw [h1, applyA2_congr _ _ (applyA2Iter_rec_all k) s hs, applyA2_sub, applyA2_mul, applyA2_mul]
    rfl

private theorem cSeq_rec : ∀ n, 2 ≤ n → cSeq (n + 2) = 4 * cSeq (n + 1) - 4 * cSeq n := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  dsimp only [cSeq]
  rw [show k + 2 + 2 = k + 4 by omega, show k + 2 + 1 = k + 3 by omega]
  have h16 := applyA2Iter_rec_all k 16 (by omega)
  have h17 := applyA2Iter_rec_all k 17 (by omega)
  have h18 := applyA2Iter_rec_all k 18 (by omega)
  have h19 := applyA2Iter_rec_all k 19 (by omega)
  omega

private theorem cSeq_2 : cSeq 2 = 48 := by decide +kernel
private theorem cSeq_3 : cSeq 3 = 160 := by decide +kernel

/-- Exact closed form `cSeq N = 4 * 2 ^ N * (2 * N - 1)` for all `N ≥ 2`. -/
theorem cSeq_closed_form : ∀ N : Nat, 2 ≤ N → cSeq N = 4 * ((2 ^ N : Nat) : Int) * (2 * (N : Int) - 1) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro hN
    cases N with
    | zero => omega
    | succ N1 =>
      cases N1 with
      | zero => omega
      | succ N2 =>
        cases N2 with
        | zero => exact cSeq_2
        | succ N3 =>
          cases N3 with
          | zero => exact cSeq_3
          | succ m =>
            have hrec := cSeq_rec (m + 2) (by omega)
            have ih1 := ih (m + 3) (by omega) (by omega)
            have ih0 := ih (m + 2) (by omega) (by omega)
            rw [show m + 1 + 1 + 1 + 1 = m + 2 + 2 by omega, hrec,
                show m + 2 + 1 = m + 3 by omega, ih1, ih0]
            have hp1 : ((2 ^ (m + 3) : Nat) : Int) = 2 * ((2 ^ (m + 2) : Nat) : Int) := by
              rw [Nat.pow_succ]; omega
            have hp2 : ((2 ^ (m + 2 + 2) : Nat) : Int) = 4 * ((2 ^ (m + 2) : Nat) : Int) := by
              rw [Nat.pow_succ, Nat.pow_succ]; omega
            rw [hp1, hp2]
            generalize ((2 ^ (m + 2) : Nat) : Int) = P
            have hm : ((m + 3 : Nat) : Int) = ((m + 2 : Nat) : Int) + 1 := by omega
            have hm2 : ((m + 2 + 2 : Nat) : Int) = ((m + 2 : Nat) : Int) + 2 := by omega
            rw [hm, hm2]
            generalize ((m + 2 : Nat) : Int) = M
            have hA : 4 * (4 * (2 * P) * (2 * (M + 1) - 1)) = 16 * P * (2 * (2 * M + 1)) := by
              rw [show 2 * (M + 1) - 1 = 2 * M + 1 by omega]
              rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm 2 P, ← Int.mul_assoc 4 4]
              rfl
            have hB : 4 * (4 * P * (2 * M - 1)) = 16 * P * (2 * M - 1) := by
              rw [← Int.mul_assoc 4 (4 * P), ← Int.mul_assoc 4 4 P]; rfl
            rw [hA, hB, ← Int.mul_sub,
                show 2 * (2 * M + 1) - (2 * M - 1) = 2 * (M + 2) - 1 by omega,
                show 4 * (4 * P) = 16 * P by omega]

/-- Decode a `(2 * N + 1)`-bit word `w < 2 ^ (2 * N + 1)` into an initial configuration on `[-N, N]`
    (white outside `[-N, N]`). -/
def cfgOfBits (N w : Nat) : Int → Bool :=
  fun p => if -(N : Int) ≤ p ∧ p ≤ (N : Int) then w.testBit (p + (N : Int)).toNat else false

/-- Exact count of `2 ^ (2 * N + 1)` initial configurations on `[-N, N]` for which flipping site
    `+(N - 2)` flips the center cell `evol x N 0`. -/
def infCountNm2 (N : Nat) : Nat :=
  ((List.range (2 ^ (2 * N + 1))).filter
    (fun w => decide (evol (cfgOfBits N w) N 0 ≠ evol (flipSite ((N : Int) - 2) (cfgOfBits N w)) N 0))).length

/-- Coupled 5-bit state `(d0, d1, d2, x1, x2) < 32` along the eastern boundary of the backward cone
    of `(N, 0)` when comparing `x` against `flipSite (N - 2) x`. -/
def stateM2 (x : Int → Bool) (N t : Nat) : Nat :=
  let y := flipSite ((N : Int) - 2) x
  let d0 := (evol x t ((N : Int) - (t : Int) - 2) ^^ evol y t ((N : Int) - (t : Int) - 2)).toNat
  let d1 := (evol x t ((N : Int) - (t : Int) - 1) ^^ evol y t ((N : Int) - (t : Int) - 1)).toNat
  let d2 := (evol x t ((N : Int) - (t : Int))     ^^ evol y t ((N : Int) - (t : Int))).toNat
  let x1 := (evol x t ((N : Int) - (t : Int) - 1)).toNat
  let x2 := (evol x t ((N : Int) - (t : Int))).toNat
  (d0 <<< 4) ||| (d1 <<< 3) ||| (d2 <<< 2) ||| (x1 <<< 1) ||| x2

private theorem flipSite_left_agree (x : Int → Bool) (N : Nat) :
    ∀ (t : Nat) (p : Int), p < (N : Int) - (t : Int) - 2 →
      evol x t p = evol (flipSite ((N : Int) - 2) x) t p
  | 0, p, hp => by
    dsimp only [evol, flipSite]; simp [show p ≠ (N : Int) - 2 by omega]
  | t + 1, p, hp => by
    rw [evol_isR30 x t p, evol_isR30 _ t p,
        flipSite_left_agree x N t (p - 1) (by omega),
        flipSite_left_agree x N t p (by omega),
        flipSite_left_agree x N t (p + 1) (by omega)]

private theorem stateM2_zero (x : Int → Bool) (N : Nat) :
    stateM2 x N 0 = 16 + 2 * (x ((N : Int) - 1)).toNat + (x (N : Int)).toNat := by
  unfold stateM2 evol flipSite
  simp only [Int.ofNat_zero, Int.sub_zero, ↓reduceIte,
    show (N : Int) - 1 ≠ (N : Int) - 2 by omega,
    show (N : Int) ≠ (N : Int) - 2 by omega]
  cases x ((N : Int) - 2) <;> cases x ((N : Int) - 1) <;> cases x (N : Int) <;> decide

private theorem stateM2_step (x : Int → Bool) (N t : Nat) :
    stateM2 x N (t + 1) =
      m2Step (stateM2 x N t)
        (evol x t ((N : Int) - (t : Int) - 3)).toNat
        (evol x t ((N : Int) - (t : Int) - 2)).toNat := by
  let y := flipSite ((N : Int) - 2) x
  have hL4 : evol x t ((N : Int) - (t : Int) - 4) = evol y t ((N : Int) - (t : Int) - 4) :=
    flipSite_left_agree x N t _ (by omega)
  have hL3 : evol x t ((N : Int) - (t : Int) - 3) = evol y t ((N : Int) - (t : Int) - 3) :=
    flipSite_left_agree x N t _ (by omega)
  unfold stateM2 m2Step
  dsimp only
  rw [show (N : Int) - ((t + 1 : Nat) : Int) - 2 = (N : Int) - (t : Int) - 3 by omega,
      show (N : Int) - ((t + 1 : Nat) : Int) - 1 = (N : Int) - (t : Int) - 2 by omega,
      show (N : Int) - ((t + 1 : Nat) : Int) = (N : Int) - (t : Int) - 1 by omega]
  rw [evol_isR30 x t ((N : Int) - (t : Int) - 3),
      evol_isR30 y t ((N : Int) - (t : Int) - 3),
      evol_isR30 x t ((N : Int) - (t : Int) - 2),
      evol_isR30 y t ((N : Int) - (t : Int) - 2),
      evol_isR30 x t ((N : Int) - (t : Int) - 1),
      evol_isR30 y t ((N : Int) - (t : Int) - 1)]
  rw [show (N : Int) - (t : Int) - 3 - 1 = (N : Int) - (t : Int) - 4 by omega,
      show (N : Int) - (t : Int) - 3 + 1 = (N : Int) - (t : Int) - 2 by omega,
      show (N : Int) - (t : Int) - 2 - 1 = (N : Int) - (t : Int) - 3 by omega,
      show (N : Int) - (t : Int) - 2 + 1 = (N : Int) - (t : Int) - 1 by omega,
      show (N : Int) - (t : Int) - 1 - 1 = (N : Int) - (t : Int) - 2 by omega,
      show (N : Int) - (t : Int) - 1 + 1 = (N : Int) - (t : Int) by omega]
  rw [← hL4, ← hL3]
  generalize evol x t ((N : Int) - (t : Int) - 4) = b4
  generalize evol x t ((N : Int) - (t : Int) - 3) = u
  generalize evol x t ((N : Int) - (t : Int) - 2) = x0
  generalize evol y t ((N : Int) - (t : Int) - 2) = y0
  generalize evol x t ((N : Int) - (t : Int) - 1) = x1
  generalize evol y t ((N : Int) - (t : Int) - 1) = y1
  generalize evol x t ((N : Int) - (t : Int)) = x2
  generalize evol y t ((N : Int) - (t : Int)) = y2
  cases b4 <;> cases u <;> cases x0 <;> cases y0 <;> cases x1 <;> cases y1 <;> cases x2 <;> cases y2 <;> rfl

private theorem rVec_stateM2_N (x : Int → Bool) (N : Nat) :
    rVec (stateM2 x N N) =
      if evol x N 0 ≠ evol (flipSite ((N : Int) - 2) x) N 0 then 1 else 0 := by
  unfold rVec stateM2
  simp only [Int.sub_self]
  generalize evol x N (0 - 2) = a0; generalize evol (flipSite ((N : Int) - 2) x) N (0 - 2) = b0
  generalize evol x N (0 - 1) = a1; generalize evol (flipSite ((N : Int) - 2) x) N (0 - 1) = b1
  generalize evol x N 0 = a2; generalize evol (flipSite ((N : Int) - 2) x) N 0 = b2
  cases a0 <;> cases b0 <;> cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> decide

/-- Sum `g x` over all `2 ^ k` Boolean assignments to the `k` consecutive sites `[a, a + k - 1]`,
    leaving `f` unchanged outside `[a, a + k - 1]`. -/
def sumOverSites : Nat → Int → (Int → Bool) → ((Int → Bool) → Int) → Int
  | 0, _, f, g => g f
  | k + 1, a, f, g =>
    sumOverSites k (a + 1) (fun p => if p = a then false else f p) g +
    sumOverSites k (a + 1) (fun p => if p = a then true else f p) g

private theorem sumOverSites_congr (k : Nat) (a : Int) (f : Int → Bool) (g1 g2 : (Int → Bool) → Int)
    (h : ∀ x, (∀ p : Int, p < a ∨ a + (k : Int) ≤ p → x p = f p) → g1 x = g2 x) :
    sumOverSites k a f g1 = sumOverSites k a f g2 := by
  induction k generalizing a f with
  | zero =>
    exact h f (fun _ _ => rfl)
  | succ k ih =>
    unfold sumOverSites
    congr 1
    · apply ih (a + 1) _
      intro x hx
      apply h x
      intro p hp
      have hp' : p < a + 1 ∨ a + 1 + (k : Int) ≤ p := by omega
      rw [hx p hp']
      simp [show p ≠ a by omega]
    · apply ih (a + 1) _
      intro x hx
      apply h x
      intro p hp
      have hp' : p < a + 1 ∨ a + 1 + (k : Int) ≤ p := by omega
      rw [hx p hp']
      simp [show p ≠ a by omega]

private theorem sumOverSites_add_const (k : Nat) (a : Int) (f : Int → Bool) (g1 g2 : (Int → Bool) → Int) :
    sumOverSites k a f (fun x => g1 x + g2 x) = sumOverSites k a f g1 + sumOverSites k a f g2 := by
  induction k generalizing a f with
  | zero => rfl
  | succ k ih =>
    unfold sumOverSites
    rw [ih, ih]; omega

private theorem sumOverSites_split (k1 k2 : Nat) (a : Int) (f : Int → Bool) (g : (Int → Bool) → Int) :
    sumOverSites (k1 + k2) a f g =
      sumOverSites k1 a f (fun x => sumOverSites k2 (a + (k1 : Int)) x g) := by
  induction k1 generalizing a f with
  | zero => simp [sumOverSites]
  | succ k1 ih =>
    rw [show k1 + 1 + k2 = (k1 + k2) + 1 by omega]
    unfold sumOverSites
    rw [ih (a + 1), ih (a + 1)]
    simp only [show a + 1 + (k1 : Int) = a + ((k1 + 1 : Nat) : Int) by omega]

private theorem sumOverSites_swap (k : Nat) (a c : Int) (hc : a < c) (b : Bool)
    (f : Int → Bool) (g : (Int → Bool) → Int) :
    sumOverSites k c (fun p => if p = a then b else f p) g =
      sumOverSites k c f (fun x => g (fun p => if p = a then b else x p)) := by
  induction k generalizing c f with
  | zero => rfl
  | succ k ih =>
    unfold sumOverSites
    have hsw : ∀ b1 : Bool,
        (fun p => if p = c then b1 else if p = a then b else f p) =
        (fun p => if p = a then b else if p = c then b1 else f p) := by
      intro b1; funext p
      by_cases h1 : p = c
      · subst p; simp [show c ≠ a by omega]
      · simp [h1]
    rw [hsw false, hsw true, ih (c + 1) (by omega), ih (c + 1) (by omega)]

private theorem stateM2_depends_on_right {x y : Int → Bool} (N : Nat) :
    ∀ t : Nat,
      (∀ q : Int, (N : Int) - 2 * (t : Int) - 1 ≤ q → q ≤ (N : Int) → x q = y q) →
      stateM2 x N t = stateM2 y N t
  | 0, h => by
    rw [stateM2_zero, stateM2_zero, h ((N : Int) - 1) (by omega) (by omega), h (N : Int) (by omega) (by omega)]
  | t + 1, h => by
    rw [stateM2_step, stateM2_step,
        stateM2_depends_on_right N t (fun q hq1 hq2 => h q (by omega) hq2),
        evol_cone t x y ((N : Int) - (t : Int) - 3) (fun q hq1 hq2 => h q (by omega) (by omega)),
        evol_cone t x y ((N : Int) - (t : Int) - 2) (fun q hq1 hq2 => h q (by omega) (by omega))]

private theorem bool_pair_sum_eq_applyA2 (s : Nat) (v : Nat → Int)
    (u0 u1 x00 x01 : Bool) (hu : u0 ≠ u1) (hx : x00 ≠ x01) :
    v (m2Step s u0.toNat x00.toNat) + v (m2Step s u1.toNat x00.toNat) +
    (v (m2Step s u0.toNat x01.toNat) + v (m2Step s u1.toNat x01.toNat)) =
    applyA2 v s := by
  unfold applyA2
  cases u0 <;> cases u1 <;> cases x00 <;> cases x01 <;>
    simp_all <;> omega

private theorem left_flip_shifted (x : Int → Bool) (t : Nat) (p : Int) :
    evol (fun q => if q = p - (t : Int) then false else x q) t p ≠
    evol (fun q => if q = p - (t : Int) then true else x q) t p := by
  cases t with
  | zero =>
    simp [evol]
  | succ k =>
    let u : Nat → Int → Bool :=
      fun s q => evol (fun r => if r = p - ((k + 1 : Nat) : Int) then false else x r) s (q + p)
    let v : Nat → Int → Bool :=
      fun s q => evol (fun r => if r = p - ((k + 1 : Nat) : Int) then true else x r) s (q + p)
    have hu : IsR30 u := fun s q => by
      dsimp only [u]; rw [evol_isR30, show q + p - 1 = q - 1 + p by omega, show q + p + 1 = q + 1 + p by omega]
    have hv : IsR30 v := fun s q => by
      dsimp only [v]; rw [evol_isR30, show q + p - 1 = q - 1 + p by omega, show q + p + 1 = q + 1 + p by omega]
    have hcone := r30_lightcone_agree hu hv (-(k : Int)) ((k + 2 : Nat) : Int)
      (fun q ha _ => by dsimp only [u, v, evol]; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
    have hwd0 : westFirstDiff u v 0 k :=
      ⟨fun j hj1 hjk => by dsimp only [u, v, evol]; rw [ite_eq_right (by omega), ite_eq_right (by omega)],
       by dsimp only [u, v, evol]; rw [ite_eq_left (by omega), ite_eq_left (by omega)]; decide⟩
    have hwdK := westFirstDiff_march u v hu hv k k (Nat.le_refl k) hwd0
      (fun i hi => hcone i 0 (by omega) (by omega))
    have hL : u k (-1) ≠ v k (-1) := by simpa using hwdK.2
    have hC : u k 0 = v k 0 := hcone k 0 (by omega) (by omega)
    have hR : u k 1 = v k 1 := hcone k 1 (by omega) (by omega)
    have hres : u (k + 1) 0 ≠ v (k + 1) 0 := by
      rw [hu k 0, hv k 0, show (0 : Int) - 1 = -1 by omega, show (0 : Int) + 1 = 1 by omega, hC, hR]
      intro hrule
      apply hL
      cases h1 : u k (-1) <;> cases h2 : v k (-1) <;> cases h3 : v k 0 <;> cases h4 : v k 1 <;>
        simp_all [rule]
    simpa [u, v] using hres

/-- Left-permutivity Markov induction: summing `v (stateM2 x N t)` over the `2 * t + 2` sites
    `[N - 2t - 1, N]` equals `∑_{s ∈ {16..19}} (A_2^t v)(s)` for every `t` and every `v`. -/
private theorem sumOverSites_stateM2 (N : Nat) :
    ∀ (t : Nat) (v : Nat → Int) (f : Int → Bool),
      sumOverSites (2 * t + 2) ((N : Int) - 2 * (t : Int) - 1) f (fun x => v (stateM2 x N t)) =
        applyA2Iter t v 16 + applyA2Iter t v 17 + applyA2Iter t v 18 + applyA2Iter t v 19
  | 0, v, f => by
    change sumOverSites 2 ((N : Int) - 1) f (fun x => v (stateM2 x N 0)) =
      v 16 + v 17 + v 18 + v 19
    unfold sumOverSites; unfold sumOverSites; unfold sumOverSites
    simp only [stateM2_zero, show (N : Int) - 1 + 1 = (N : Int) by omega]
    simp only [show (N : Int) - 1 ≠ (N : Int) by omega, ↓reduceIte, Bool.toNat_false, Bool.toNat_true,
               Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.reduceAdd]
    omega
  | t + 1, v, f => by
    let a : Int := (N : Int) - 2 * ((t + 1 : Nat) : Int) - 1
    have ha_eq : a + 2 = (N : Int) - 2 * (t : Int) - 1 := by dsimp only [a]; omega
    have hsplit : sumOverSites (2 * (t + 1) + 2) a f (fun x => v (stateM2 x N (t + 1))) =
        sumOverSites (2 * t + 2) (a + 2) f (fun x =>
          let xF := fun p => if p = a + 1 then false else x p
          let xT := fun p => if p = a + 1 then true else x p
          v (stateM2 (fun p => if p = a then false else xF p) N (t + 1)) +
          v (stateM2 (fun p => if p = a then true else xF p) N (t + 1)) +
          (v (stateM2 (fun p => if p = a then false else xT p) N (t + 1)) +
           v (stateM2 (fun p => if p = a then true else xT p) N (t + 1)))) := by
      have h1 := sumOverSites_split 2 (2 * t + 2) a f (fun x => v (stateM2 x N (t + 1)))
      rw [show 2 + (2 * t + 2) = 2 * (t + 1) + 2 by omega] at h1
      have h2 : sumOverSites 2 a f (fun x => sumOverSites (2 * t + 2) (a + (2 : Nat)) x (fun x => v (stateM2 x N (t + 1)))) =
          (sumOverSites (2 * t + 2) (a + 2) (fun p => if p = a + 1 then false else if p = a then false else f p) (fun x => v (stateM2 x N (t + 1))) +
           sumOverSites (2 * t + 2) (a + 2) (fun p => if p = a + 1 then true else if p = a then false else f p) (fun x => v (stateM2 x N (t + 1)))) +
          (sumOverSites (2 * t + 2) (a + 2) (fun p => if p = a + 1 then false else if p = a then true else f p) (fun x => v (stateM2 x N (t + 1))) +
           sumOverSites (2 * t + 2) (a + 2) (fun p => if p = a + 1 then true else if p = a then true else f p) (fun x => v (stateM2 x N (t + 1)))) := rfl
      rw [h1, h2]
      repeat rw [sumOverSites_swap (2 * t + 2) (a + 1) (a + 2) (by omega)]
      repeat rw [sumOverSites_swap (2 * t + 2) a (a + 2) (by omega)]
      rw [← sumOverSites_add_const, ← sumOverSites_add_const, ← sumOverSites_add_const]
      apply sumOverSites_congr
      intro x _
      have hcomm : ∀ b0 b1 : Bool,
          (fun p => if p = a + 1 then b1 else if p = a then b0 else x p) =
          (fun p => if p = a then b0 else if p = a + 1 then b1 else x p) := by
        intro b0 b1; funext p
        by_cases h1 : p = a + 1
        · subst p; simp [show a + 1 ≠ a by omega]
        · simp [h1]
      rw [hcomm false false, hcomm false true, hcomm true false, hcomm true true]
      dsimp only
      omega
    rw [hsplit, ha_eq]
    have hinner : ∀ x : Int → Bool,
        (let xF := fun p => if p = a + 1 then false else x p
         let xT := fun p => if p = a + 1 then true else x p
         v (stateM2 (fun p => if p = a then false else xF p) N (t + 1)) +
         v (stateM2 (fun p => if p = a then true else xF p) N (t + 1)) +
         (v (stateM2 (fun p => if p = a then false else xT p) N (t + 1)) +
          v (stateM2 (fun p => if p = a then true else xT p) N (t + 1)))) =
        applyA2 v (stateM2 x N t) := by
      intro x
      dsimp only
      rw [stateM2_step, stateM2_step, stateM2_step, stateM2_step]
      have hst : ∀ b0 b1 : Bool,
          stateM2 (fun p => if p = a then b0 else if p = a + 1 then b1 else x p) N t =
          stateM2 x N t := by
        intro b0 b1
        apply stateM2_depends_on_right N t
        intro q hq1 _
        have hne1 : q ≠ a := by dsimp only [a]; omega
        have hne2 : q ≠ a + 1 := by dsimp only [a]; omega
        simp [hne1, hne2]
      have hx0_indep : ∀ b0 b1 : Bool,
          evol (fun p => if p = a then b0 else if p = a + 1 then b1 else x p) t ((N : Int) - (t : Int) - 2) =
          evol (fun p => if p = a + 1 then b1 else x p) t ((N : Int) - (t : Int) - 2) := by
        intro b0 b1
        apply evol_cone t _ _ _
        intro q hq1 _
        have hne : q ≠ a := by dsimp only [a]; omega
        simp [hne]
      rw [hst false false, hst true false, hst false true, hst true true,
          hx0_indep false false, hx0_indep true false, hx0_indep false true, hx0_indep true true]
      have huF :
          evol (fun p => if p = a then false else if p = a + 1 then false else x p) t ((N : Int) - (t : Int) - 3) ≠
          evol (fun p => if p = a then true else if p = a + 1 then false else x p) t ((N : Int) - (t : Int) - 3) := by
        have h := left_flip_shifted (fun p => if p = a + 1 then false else x p) t ((N : Int) - (t : Int) - 3)
        rwa [show (N : Int) - (t : Int) - 3 - (t : Int) = a by dsimp only [a]; omega] at h
      have huT :
          evol (fun p => if p = a then false else if p = a + 1 then true else x p) t ((N : Int) - (t : Int) - 3) ≠
          evol (fun p => if p = a then true else if p = a + 1 then true else x p) t ((N : Int) - (t : Int) - 3) := by
        have h := left_flip_shifted (fun p => if p = a + 1 then true else x p) t ((N : Int) - (t : Int) - 3)
        rwa [show (N : Int) - (t : Int) - 3 - (t : Int) = a by dsimp only [a]; omega] at h
      have hx0_ne :
          evol (fun p => if p = a + 1 then false else x p) t ((N : Int) - (t : Int) - 2) ≠
          evol (fun p => if p = a + 1 then true else x p) t ((N : Int) - (t : Int) - 2) := by
        have h := left_flip_shifted x t ((N : Int) - (t : Int) - 2)
        rwa [show (N : Int) - (t : Int) - 2 - (t : Int) = a + 1 by dsimp only [a]; omega] at h
      have hpair : ∀ (u0 u1 : Bool) (xb : Bool), u0 ≠ u1 →
          v (m2Step (stateM2 x N t) u0.toNat xb.toNat) + v (m2Step (stateM2 x N t) u1.toNat xb.toNat) =
          v (m2Step (stateM2 x N t) 0 xb.toNat) + v (m2Step (stateM2 x N t) 1 xb.toNat) := by
        intro u0 u1 xb hne
        cases u0 <;> cases u1 <;> simp_all <;> omega
      rw [hpair _ _ _ huF, hpair _ _ _ huT]
      exact bool_pair_sum_eq_applyA2 (stateM2 x N t) v false true _ _ (by decide) hx0_ne
    rw [sumOverSites_congr _ _ _ _ (fun x => applyA2 v (stateM2 x N t)) (fun x _ => hinner x)]
    have hrec := sumOverSites_stateM2 N t (applyA2 v) f
    have hiter_shift : ∀ (n : Nat) (w : Nat → Int) (s : Nat),
        applyA2Iter n (applyA2 w) s = applyA2Iter (n + 1) w s := by
      intro n
      induction n with
      | zero => intro _ _; rfl
      | succ n ih =>
        intro w s
        change applyA2 (applyA2Iter n (applyA2 w)) s = applyA2 (applyA2Iter (n + 1) w) s
        congr 1; funext x; exact ih w x
    rw [hrec, hiter_shift, hiter_shift, hiter_shift, hiter_shift]

private theorem sumOverSites_eq_range_bits (N : Nat) :
    sumOverSites (2 * N + 1) (-(N : Int)) (fun _ => false)
      (fun x => if evol x N 0 ≠ evol (flipSite ((N : Int) - 2) x) N 0 then (1 : Int) else 0) =
    (infCountNm2 N : Int) := by
  let g : (Int → Bool) → Bool := fun x =>
    decide (evol x N 0 ≠ evol (flipSite ((N : Int) - 2) x) N 0)
  have hgen : ∀ k (a : Int) (base : Int → Bool),
      sumOverSites k a base (fun x => if g x then (1 : Int) else 0) =
      (((List.range (2 ^ k)).filter (fun w =>
        g (fun p => if a ≤ p ∧ p < a + (k : Int) then w.testBit (p - a).toNat else base p))).length : Int) := by
    intro k
    induction k with
    | zero =>
      intro a base
      unfold sumOverSites
      have hfn : (fun p => if a ≤ p ∧ p < a + ((0 : Nat) : Int) then (0 : Nat).testBit (p - a).toNat else base p) = base := by
        funext p
        have hnot : ¬ (a ≤ p ∧ p < a + ((0 : Nat) : Int)) := by omega
        simp only [hnot, ↓reduceIte]
      have hfilt0 : ((List.range (2 ^ 0)).filter (fun w =>
          g (fun p => if a ≤ p ∧ p < a + ((0 : Nat) : Int) then w.testBit (p - a).toNat else base p))) =
          if g base then [0] else [] := by
        simp only [Nat.pow_zero, List.range_one, List.filter_cons, List.filter_nil, hfn]
      rw [hfilt0]
      dsimp only
      cases g base <;> simp
    | succ k ih =>
      intro a base
      unfold sumOverSites
      rw [ih (a + 1), ih (a + 1)]
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      -- Split `List.range (2 ^ (k + 1))` into even (`2 * w`, bit 0 = false) and odd (`2 * w + 1`, bit 0 = true)!
      have hsplit_len : ∀ n (P : Nat → Bool),
          ((List.range (2 * n)).filter P).length =
          ((List.range n).filter (fun w => P (2 * w))).length +
          ((List.range n).filter (fun w => P (2 * w + 1))).length := by
        intro n P
        induction n with
        | zero => rfl
        | succ n ihn =>
          rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
              List.range_succ, List.range_succ, List.range_succ,
              List.filter_append, List.filter_append, List.filter_append, List.filter_append,
              List.length_append, List.length_append, List.length_append, List.length_append, ihn]
          simp only [List.filter_cons, List.filter_nil]
          cases P (2 * n) <;> cases P (2 * n + 1) <;> simp <;> omega
      rw [show 2 ^ (k + 1) = 2 * 2 ^ k by omega, hsplit_len]
      have heven : ∀ w,
          (fun p => if a ≤ p ∧ p < a + ((k + 1 : Nat) : Int) then (2 * w).testBit (p - a).toNat else base p) =
          (fun p => if a + 1 ≤ p ∧ p < a + 1 + (k : Int) then w.testBit (p - (a + 1)).toNat else
            if p = a then false else base p) := by
        intro w; funext p
        by_cases hpa : p = a
        · subst p
          have h0 : (2 * w).testBit 0 = false := by simp [Nat.testBit_zero]
          have h1 : a ≤ a ∧ a < a + ((k + 1 : Nat) : Int) := by omega
          have h2 : ¬ (a + 1 ≤ a ∧ a < a + 1 + (k : Int)) := by omega
          rw [ite_eq_left_iff.mpr (fun hn => (hn h1).elim),
              ite_eq_right_iff.mpr (fun hp => (h2 hp).elim),
              ite_eq_left_iff.mpr (fun hn => (hn rfl).elim), Int.sub_self, Int.toNat_zero, h0]
        · by_cases hrange : a + 1 ≤ p ∧ p < a + 1 + (k : Int)
          · have hsub : (p - a).toNat = (p - (a + 1)).toNat + 1 := by omega
            have htb : (2 * w).testBit ((p - (a + 1)).toNat + 1) = w.testBit (p - (a + 1)).toNat := by
              rw [show 2 * w = w <<< 1 by rw [Nat.shiftLeft_eq]; omega, Nat.testBit_shiftLeft]; simp
            have h1 : a ≤ p ∧ p < a + ((k + 1 : Nat) : Int) := by omega
            rw [ite_eq_left_iff.mpr (fun hn => (hn h1).elim),
                ite_eq_left_iff.mpr (fun hn => (hn hrange).elim), hsub, htb]
          · have h1 : ¬ (a ≤ p ∧ p < a + ((k + 1 : Nat) : Int)) := by omega
            rw [ite_eq_right_iff.mpr (fun hp => (h1 hp).elim),
                ite_eq_right_iff.mpr (fun hp => (hrange hp).elim),
                ite_eq_right_iff.mpr (fun hp => (hpa hp).elim)]
      have hodd : ∀ w,
          (fun p => if a ≤ p ∧ p < a + ((k + 1 : Nat) : Int) then (2 * w + 1).testBit (p - a).toNat else base p) =
          (fun p => if a + 1 ≤ p ∧ p < a + 1 + (k : Int) then w.testBit (p - (a + 1)).toNat else
            if p = a then true else base p) := by
        intro w; funext p
        by_cases hpa : p = a
        · subst p
          have h0 : (2 * w + 1).testBit 0 = true := by simp [Nat.testBit_zero]
          have h1 : a ≤ a ∧ a < a + ((k + 1 : Nat) : Int) := by omega
          have h2 : ¬ (a + 1 ≤ a ∧ a < a + 1 + (k : Int)) := by omega
          rw [ite_eq_left_iff.mpr (fun hn => (hn h1).elim),
              ite_eq_right_iff.mpr (fun hp => (h2 hp).elim),
              ite_eq_left_iff.mpr (fun hn => (hn rfl).elim), Int.sub_self, Int.toNat_zero, h0]
        · by_cases hrange : a + 1 ≤ p ∧ p < a + 1 + (k : Int)
          · have hsub : (p - a).toNat = (p - (a + 1)).toNat + 1 := by omega
            have htb : (2 * w + 1).testBit ((p - (a + 1)).toNat + 1) = w.testBit (p - (a + 1)).toNat := by
              rw [Nat.testBit_succ, show (2 * w + 1) / 2 = w by omega]
            have h1 : a ≤ p ∧ p < a + ((k + 1 : Nat) : Int) := by omega
            rw [ite_eq_left_iff.mpr (fun hn => (hn h1).elim),
                ite_eq_left_iff.mpr (fun hn => (hn hrange).elim), hsub, htb]
          · have h1 : ¬ (a ≤ p ∧ p < a + ((k + 1 : Nat) : Int)) := by omega
            rw [ite_eq_right_iff.mpr (fun hp => (h1 hp).elim),
                ite_eq_right_iff.mpr (fun hp => (hrange hp).elim),
                ite_eq_right_iff.mpr (fun hp => (hpa hp).elim)]
      have hfe : (fun w => g (fun p => if a ≤ p ∧ p < a + ((k + 1 : Nat) : Int) then (2 * w).testBit (p - a).toNat else base p)) =
          (fun w => g (fun p => if a + 1 ≤ p ∧ p < a + 1 + (k : Int) then w.testBit (p - (a + 1)).toNat else if p = a then false else base p)) :=
        funext fun w => congrArg g (heven w)
      have hfo : (fun w => g (fun p => if a ≤ p ∧ p < a + ((k + 1 : Nat) : Int) then (2 * w + 1).testBit (p - a).toNat else base p)) =
          (fun w => g (fun p => if a + 1 ≤ p ∧ p < a + 1 + (k : Int) then w.testBit (p - (a + 1)).toNat else if p = a then true else base p)) :=
        funext fun w => congrArg g (hodd w)
      rw [hfe, hfo]
      omega
  have h0 := hgen (2 * N + 1) (-(N : Int)) (fun _ => false)
  have hcfg : ∀ w,
      (fun p => if -(N : Int) ≤ p ∧ p < -(N : Int) + ((2 * N + 1 : Nat) : Int) then w.testBit (p - -(N : Int)).toNat else false) =
      cfgOfBits N w := by
    intro w; funext p; unfold cfgOfBits
    by_cases h : -(N : Int) ≤ p ∧ p ≤ (N : Int)
    · have h1 : -(N : Int) ≤ p ∧ p < -(N : Int) + ((2 * N + 1 : Nat) : Int) := by omega
      rw [ite_eq_left_iff.mpr (fun hn => (hn h1).elim),
          ite_eq_left_iff.mpr (fun hn => (hn h).elim),
          show p - -(N : Int) = p + (N : Int) by omega]
    · have h1 : ¬ (-(N : Int) ≤ p ∧ p < -(N : Int) + ((2 * N + 1 : Nat) : Int)) := by omega
      rw [ite_eq_right_iff.mpr (fun hp => (h1 hp).elim),
          ite_eq_right_iff.mpr (fun hp => (h hp).elim)]
  have hfilt : (fun w => g (fun p => if -(N : Int) ≤ p ∧ p < -(N : Int) + ((2 * N + 1 : Nat) : Int) then w.testBit (p - -(N : Int)).toNat else false)) =
      (fun w => g (cfgOfBits N w)) := funext fun w => congrArg g (hcfg w)
  rw [hfilt] at h0
  simpa [g, infCountNm2] using h0

/-- Exact all-`N` third-from-right Boolean influence: Exact third-from-right Boolean influence `Inf_{+(N-2)}(F_N) = (2 * N - 1) * 2^{-N}`
    for every `N ≥ 2`, fully bridged to `Rule30Realization.evol`:
    1. `m2ReachMask` is closed on exactly `28` reachable states,
    2. `A_2 = 4 * M_2` satisfies the exact annihilator `A_2^2 (A_2 - 2 I)^2 r = 0` on all `32` states,
    3. `cSeq N = 4 * 2 ^ N * (2 * N - 1)` for every `N ≥ 2`,
    4. `infCountNm2 N = (2 * N - 1) * 2 ^ (N + 1)` out of `2 ^ (2 * N + 1)` initial configurations
       on `[-N, N]` for every `N ≥ 2`. -/
theorem fareast_inf_Nm2_exact_physical :
    (m2ReachStep m2ReachMask = m2ReachMask ∧ popcount32 m2ReachMask = 28) ∧
    (∀ s, s < 32 → applyA2Iter 4 rVec s - 4 * applyA2Iter 3 rVec s + 4 * applyA2Iter 2 rVec s = 0) ∧
    (∀ N : Nat, 2 ≤ N → cSeq N = 4 * ((2 ^ N : Nat) : Int) * (2 * (N : Int) - 1)) ∧
    (∀ N : Nat, 2 ≤ N → infCountNm2 N = (2 * N - 1) * 2 ^ (N + 1)) := by
  refine ⟨m2_reachable_28_closed, applyA2_rec_zero, cSeq_closed_form, fun N hN => ?_⟩
  have hM := sumOverSites_stateM2 N N rVec (fun _ => false)
  change sumOverSites (2 * N + 2) ((N : Int) - 2 * (N : Int) - 1) (fun _ => false)
    (fun x => rVec (stateM2 x N N)) = cSeq N at hM
  rw [show 2 * N + 2 = (2 * N + 1) + 1 by omega,
      show (N : Int) - 2 * (N : Int) - 1 = -(N : Int) - 1 by omega] at hM
  unfold sumOverSites at hM
  rw [show -(N : Int) - 1 + 1 = -(N : Int) by omega] at hM
  have hindep : ∀ b : Bool,
      sumOverSites (2 * N + 1) (-(N : Int)) (fun p => if p = -(N : Int) - 1 then b else false)
        (fun x => rVec (stateM2 x N N)) =
      sumOverSites (2 * N + 1) (-(N : Int)) (fun _ => false)
        (fun x => if evol x N 0 ≠ evol (flipSite ((N : Int) - 2) x) N 0 then (1 : Int) else 0) := by
    intro b
    rw [sumOverSites_swap (2 * N + 1) (-(N : Int) - 1) (-(N : Int)) (by omega)]
    apply sumOverSites_congr
    intro x _
    rw [rVec_stateM2_N]
    have hx : evol (fun p => if p = -(N : Int) - 1 then b else x p) N 0 = evol x N 0 :=
      evol_cone N _ _ 0 (fun q hq1 _ => by simp [show q ≠ -(N : Int) - 1 by omega])
    have hy : evol (flipSite ((N : Int) - 2) (fun p => if p = -(N : Int) - 1 then b else x p)) N 0 =
        evol (flipSite ((N : Int) - 2) x) N 0 := by
      apply evol_cone N _ _ 0
      intro q hq1 _
      unfold flipSite
      simp [show q ≠ -(N : Int) - 1 by omega]
    rw [hx, hy]
  rw [hindep false, hindep true, sumOverSites_eq_range_bits N, cSeq_closed_form N hN] at hM
  have hsub : (2 * (N : Int) - 1) = ((2 * N - 1 : Nat) : Int) := by omega
  have hcast : ((2 * infCountNm2 N : Nat) : Int) = ((4 * 2 ^ N * (2 * N - 1) : Nat) : Int) := by
    rw [hsub] at hM
    simp only [Int.natCast_mul]
    change (2 : Int) * (infCountNm2 N : Int) = (4 : Int) * ((2 ^ N : Nat) : Int) * ((2 * N - 1 : Nat) : Int)
    omega
  have hnat : 2 * infCountNm2 N = 4 * 2 ^ N * (2 * N - 1) := Int.ofNat.inj hcast
  have hpow : 4 * 2 ^ N * (2 * N - 1) = 2 * ((2 * N - 1) * 2 ^ (N + 1)) := by
    rw [Nat.pow_succ, Nat.mul_comm (2 * N - 1), ← Nat.mul_assoc 2,
        show 2 * (2 ^ N * 2) = 4 * 2 ^ N by omega]
  omega

end Ruliology.CellularAutomata.Rule30EastChannelCapacity

end
