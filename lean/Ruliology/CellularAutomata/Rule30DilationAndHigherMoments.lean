module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Moving dilation shells, all-degree polynomial moments, iterated Cesaro sums, and spin-OR Problem 2 equivalences

Establishes five exact equivalences and structural identities for Rule 30 `Problem2` built purely
over `Rule30Prize`:

## Headlines

1. `moving_dilation_and_rational_shell_equivalences`: for every integer dilation ratio `c >= 2`,
   `Problem2` holds iff `centerDiscDm (c * n) - centerDiscDm n = o(n)`; and for every integer
   `q >= 1`, `Problem2` holds iff `centerDiscDm ((q + 1) * n) - centerDiscDm (q * n) = o(n)`.
   (Unlike balance restricted to fixed power-of-two shells `[2^j, 2 * 2^j)`—which for general
   Boolean sequences does not imply density `1 / 2`, as shown by
   `Rule30P2Bridge.dyadicEndpoints_bridge_fails`—balance across moving `[n, c * n)` or
   `[q * n, (q + 1) * n)` shells as `n -> infinity` is necessary and sufficient.)
2. `higher_polynomial_moment_abel_and_shell_bounds`: for every Boolean sequence `f : Nat -> Bool`
   and every degree `p : Nat`, proves the exact discrete Abel summation-by-parts identity relating
   the degree-`p` spin moment `sum_{t < N} t^p * s(t)` to cumulative discrepancies, together with
   explicit shell-trapping bounds on `[q * n, (q + 1) * n)`.
3. `problem2_all_degree_polynomial_moment_equivalence`: for every polynomial degree `p : Nat`,
   `Problem2` holds if and only if `sum_{t < N} t^p * spin(center t) = o(N^(p + 1))`.
4. `problem2_all_order_iterated_cesaro_equivalence`: for every summation order `p : Nat`,
   `Problem2` holds if and only if the `p`-fold iterated sum of the center discrepancy satisfies
   `iterDiscSumDm p N = o(N^(p + 1))`.
5. `rule30_spin_or_factorization_and_parity_equivalences`: translates `rule a b c = xor a (b || c)`
   into the exact `+-1` spin identity `s(t + 1, i) = -s(t, i - 1) * OR(t, i)`, decomposes
   `centerDiscDm (2 * M) = evenCenterSumDm M - westOrCorrDm M`, and characterizes `Problem2` via
   `evenCenterSumDm M - westOrCorrDm M = o(M)`.

## How the proofs work

- **Geometric telescoping for moving dilations.** The forward implication from `D(N) = o(N)` to
  `D(c * n) - D(n) = o(n)` and `D((q + 1) * n) - D(q * n) = o(n)` follows from the triangle
  inequality. Conversely, if `|D(c * m) - D(m)| <= eps * m` for all `m >= N0` (`c >= 2`), writing
  `D(N)` along the geometric ladder `N, N / c, N / c^2, ...` down to `N0` (controlling integer
  division rounding `c * (m / c)` vs `m` via `|D(t + 1) - D(t)| = 1`) bounds `|D(N)|` by an `O(N0)`
  prefix term plus `eps * N * (1 + 1/c + 1/c^2 + ...) <= (c / (c - 1)) * eps * N`. For rational
  shells `[q * n, (q + 1) * n)`, summing `q` consecutive shells `[m * n, (m + 1) * n)` for
  `q <= m < 2 * q` recovers `[q * n, 2 * q * n)` and reduces to `c = 2`.
- **Discrete summation by parts for polynomial moments.** Summing `(t + 1)^p - t^p` against `D(t)`
  rewrites `M_p(N) = sum_{t < N} t^p * s(t)` as `N^p * D(N) - sum_{t < N} ((t + 1)^p - t^p) * D(t + 1)`,
  yielding `M_p(N) = o(N^(p + 1))` whenever `D(N) = o(N)`. Conversely, comparing
  `M_p((q + 1) * n) - M_p(q * n)` with `(q * n)^p * (D((q + 1) * n) - D(q * n))` isolates an
  internal weight-variation error bounded by `((q + 1)^p - q^p) * n^(p + 1)`; dividing by
  `q^p * n^(p + 1)` and choosing `q` large makes `(q + 1)^p / q^p - 1` arbitrarily small, forcing
  rational-shell balance and hence `Problem2` by Headline 1.
- **Unit-step Lipschitz descent for iterated sums.** Because `D(t + 1) - D(t) in {-1, +1}`, short
  forward differences `S_{p + 1}(N + h) - S_{p + 1}(N) = sum_{j < h} S_p(N + j)` over proportional
  windows `h = floor(delta * N)` control `h * S_p(N)` up to second-order drift, turning
  `S_{p + 1}(N) = o(N^(p + 2))` into `S_p(N) = o(N^(p + 1))` inductively down to `S_0(N) = D(N)`.

## Relation to the kit and scope

`Rule30P2Bridge` formalizes the kit's `Problem2` characterizations via asymptotic density,
dyadic-shell maxima, and block energies, together with `dyadicEndpoints_bridge_fails` showing that
balance at powers of two alone does not imply density `1 / 2` for general Boolean sequences. This
module adds moving dilation ratios, all-degree polynomial moments, and all-order iterated Cesaro
sums. Headlines 1-4 hold for arbitrary `+-1` sequences whose discrepancy moves by `1` per step
(with Rule 30 entering through `center`), whereas Headline 5 incorporates the single-step Rule 30
dynamic to rewrite `centerDiscDm (2 * M)` in terms of `westOrCorrDm M` without claiming an
unconditional bound on that correlation. `Problem2` itself remains open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DilationAndHigherMoments
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize

/-! ### 1. Signed Trace Discrepancy, Moving Dilations `[n, c * n)`, & Rational Shells `[q * n, (q + 1) * n)` -/

def spinValDm (b : Bool) : Int := if b then 1 else -1

private theorem natAbs_mul_spinValDm (X : Int) (b : Bool) : (X * spinValDm b).natAbs = X.natAbs := by
  unfold spinValDm; cases b <;> simp

def onesUpToDm (f : Nat -> Bool) : Nat -> Nat
  | 0 => 0
  | n + 1 => onesUpToDm f n + (if f n then 1 else 0)

def traceDiscDm (f : Nat -> Bool) : Nat -> Int
  | 0 => 0
  | n + 1 => traceDiscDm f n + spinValDm (f n)

theorem onesUpToDm_center_eq_blackCount : forall n : Nat, onesUpToDm center n = blackCount n
  | 0 => rfl
  | n + 1 => by
    have ih := onesUpToDm_center_eq_blackCount n
    unfold blackCount at ih ⊢
    rw [List.range_succ, List.filter_append, List.length_append, ← ih]
    dsimp only [onesUpToDm, List.filter, List.length]
    cases center n <;> simp

theorem traceDiscDm_eq_two_ones_sub (f : Nat -> Bool) :
    forall n : Nat, traceDiscDm f n = 2 * (onesUpToDm f n : Int) - (n : Int)
  | 0 => rfl
  | n + 1 => by
    dsimp only [traceDiscDm, onesUpToDm, spinValDm]
    rw [traceDiscDm_eq_two_ones_sub f n]
    cases f n <;> simp <;> omega

def centerDiscDm (n : Nat) : Int := traceDiscDm center n

theorem centerDiscDm_eq_prize (n : Nat) : centerDiscDm n = 2 * (blackCount n : Int) - (n : Int) := by
  unfold centerDiscDm; rw [traceDiscDm_eq_two_ones_sub, onesUpToDm_center_eq_blackCount]

theorem traceDiscDm_natAbs_le (f : Nat -> Bool) : forall n : Nat, (traceDiscDm f n).natAbs ≤ n
  | 0 => by simp [traceDiscDm]
  | n + 1 => by
    dsimp only [traceDiscDm, spinValDm]
    have ih := traceDiscDm_natAbs_le f n
    cases f n <;> omega

theorem traceDiscDm_lip_add (f : Nat -> Bool) (a : Nat) :
    forall d : Nat, (traceDiscDm f (a + d) - traceDiscDm f a).natAbs ≤ d
  | 0 => by rw [Nat.add_zero, Int.sub_self]; simp
  | d + 1 => by
    rw [← Nat.add_assoc]; dsimp only [traceDiscDm, spinValDm]
    have ih := traceDiscDm_lip_add f a d
    cases f (a + d) <;> omega

private theorem traceDiscDm_lip_le (f : Nat -> Bool) {a b : Nat} (h : a ≤ b) :
    (traceDiscDm f b - traceDiscDm f a).natAbs ≤ b - a := by
  have h1 := traceDiscDm_lip_add f a (b - a)
  rwa [show a + (b - a) = b by omega] at h1

private theorem mul_q_pow_le_succ_pow_dm (q : Nat) :
    forall R : Nat, R * (q ^ R) ≤ q * ((q + 1) ^ R)
  | 0 => by rw [Nat.zero_mul]; exact Nat.zero_le _
  | R + 1 => by
    have ih := mul_q_pow_le_succ_pow_dm q R
    have hqp : q ^ R ≤ (q + 1) ^ R := Nat.pow_le_pow_left (by omega) R
    have h1 : (R * (q ^ R)) * q ≤ (q * ((q + 1) ^ R)) * q := Nat.mul_le_mul_right q ih
    have h2 : q * (q ^ R) ≤ q * ((q + 1) ^ R) := Nat.mul_le_mul_left q hqp
    rw [Nat.mul_assoc R (q ^ R) q, ← Nat.pow_succ] at h1
    rw [Nat.mul_comm q (q ^ R), ← Nat.pow_succ] at h2
    calc (R + 1) * (q ^ (R + 1))
        = R * (q ^ (R + 1)) + q ^ (R + 1) := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (q * ((q + 1) ^ R)) * q + q * ((q + 1) ^ R) := Nat.add_le_add h1 h2
      _ = (q * ((q + 1) ^ R)) * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = q * ((q + 1) ^ (R + 1)) := by rw [Nat.mul_assoc, ← Nat.pow_succ]

private theorem ratio_pow_kill_dm (q K : Nat) (hq : 1 ≤ q) :
    K * (q ^ (K * q)) ≤ (q + 1) ^ (K * q) := by
  let R := K * q
  have h0 := mul_q_pow_le_succ_pow_dm q R
  have hl : q * (K * (q ^ R)) = R * (q ^ R) := by
    dsimp only [R]; rw [← Nat.mul_assoc q K _, Nat.mul_comm q K]
  rw [← hl] at h0
  exact Nat.le_of_mul_le_mul_left h0 (by omega)

def iterStepQDm (q : Nat) : Nat -> Nat -> Nat
  | 0, N => N
  | r + 1, N => iterStepQDm q r (q * (N / (q + 1)))

private theorem stepQ_le_self_dm (q N : Nat) : q * (N / (q + 1)) ≤ N := by
  have h1 : q * (N / (q + 1)) ≤ (q + 1) * (N / (q + 1)) := Nat.mul_le_mul_right _ (by omega)
  exact Nat.le_trans h1 (Nat.mul_div_le N (q + 1))

private theorem iterStepQDm_le_self (q : Nat) : forall r N : Nat, iterStepQDm q r N ≤ N
  | 0, _ => Nat.le_refl _
  | r + 1, N => Nat.le_trans (iterStepQDm_le_self q r _) (stepQ_le_self_dm q N)

private theorem iterStepQDm_pow_bound (q : Nat) :
    forall r N : Nat, (q + 1) ^ r * iterStepQDm q r N ≤ q ^ r * N
  | 0, N => by rw [Nat.pow_zero, Nat.pow_zero, Nat.one_mul, Nat.one_mul]; exact Nat.le_refl N
  | r + 1, N => by
    dsimp only [iterStepQDm]
    let N1 := q * (N / (q + 1))
    have ih := iterStepQDm_pow_bound q r N1
    have hm : (q + 1) * ((q + 1) ^ r * iterStepQDm q r N1) ≤ (q + 1) * (q ^ r * N1) := Nat.mul_le_mul_left _ ih
    have hl : (q + 1) * ((q + 1) ^ r * iterStepQDm q r N1) = (q + 1) ^ (r + 1) * iterStepQDm q r N1 := by
      rw [← Nat.mul_assoc, Nat.mul_comm (q + 1) ((q + 1) ^ r), ← Nat.pow_succ]
    have hN1 : (q + 1) * N1 ≤ q * N := by
      dsimp only [N1]; rw [← Nat.mul_assoc (q + 1) q _, Nat.mul_comm (q + 1) q, Nat.mul_assoc]
      exact Nat.mul_le_mul_left q (Nat.mul_div_le N (q + 1))
    have hr : (q + 1) * (q ^ r * N1) ≤ q ^ (r + 1) * N := by
      calc (q + 1) * (q ^ r * N1) = q ^ r * ((q + 1) * N1) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (q + 1) (q ^ r), Nat.mul_assoc]
        _ ≤ q ^ r * (q * N) := Nat.mul_le_mul_left _ hN1
        _ = q ^ (r + 1) * N := by rw [← Nat.mul_assoc, ← Nat.pow_succ]
    rw [← hl]; exact Nat.le_trans hm hr

theorem rational_shell_single_accuracy_contraction (f : Nat -> Bool) {q k0 M0 : Nat}
    (hq : 1 ≤ q) (_hk0 : 0 < k0)
    (hshell : forall m : Nat, M0 ≤ m -> (4 * k0) * (traceDiscDm f ((q + 1) * m) - traceDiscDm f (q * m)).natAbs ≤ m) :
    exists N0 : Nat, forall N : Nat, N0 ≤ N -> k0 * (traceDiscDm f N).natAbs ≤ N := by
  have hone : forall N : Nat,
      (4 * k0) * (traceDiscDm f N - traceDiscDm f (q * (N / (q + 1)))).natAbs ≤
        ((4 * k0) * q + (4 * k0) * M0) + (N - q * (N / (q + 1))) := by
    intro N
    let m := N / (q + 1)
    have hqm_le : (q + 1) * m ≤ N := Nat.mul_div_le N (q + 1)
    have hrem_le : N - (q + 1) * m ≤ q := by
      have hd := Nat.div_add_mod N (q + 1); have hm := Nat.mod_lt N (show 0 < q + 1 by omega); dsimp only [m] at *; omega
    have hlip1 : (traceDiscDm f N - traceDiscDm f ((q + 1) * m)).natAbs ≤ q :=
      Nat.le_trans (traceDiscDm_lip_le f hqm_le) hrem_le
    have hm_diff : m ≤ N - q * m := by rw [Nat.add_mul, Nat.one_mul] at hqm_le; omega
    have htri : (traceDiscDm f N - traceDiscDm f (q * m)).natAbs ≤
        (traceDiscDm f N - traceDiscDm f ((q + 1) * m)).natAbs + (traceDiscDm f ((q + 1) * m) - traceDiscDm f (q * m)).natAbs := by omega
    have hmul_tri := Nat.mul_le_mul_left (4 * k0) htri
    rw [Nat.mul_add] at hmul_tri
    have hpart1 : (4 * k0) * (traceDiscDm f N - traceDiscDm f ((q + 1) * m)).natAbs ≤ (4 * k0) * q := Nat.mul_le_mul_left _ hlip1
    by_cases hmM : M0 ≤ m
    · have hpart2 := Nat.le_trans (hshell m hmM) hm_diff
      have hsum := Nat.le_trans hmul_tri (Nat.add_le_add hpart1 hpart2)
      dsimp only [m] at hsum; omega
    · have hlip2 : (traceDiscDm f ((q + 1) * m) - traceDiscDm f (q * m)).natAbs ≤ M0 := by
        have hle_qm : q * m ≤ (q + 1) * m := Nat.mul_le_mul_right m (by omega)
        have hl := traceDiscDm_lip_le f hle_qm
        have hdiff_m : (q + 1) * m - q * m = m := by rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
        have _ := Nat.zero_le m
        rw [hdiff_m] at hl; omega
      have hpart2 : (4 * k0) * (traceDiscDm f ((q + 1) * m) - traceDiscDm f (q * m)).natAbs ≤ (4 * k0) * M0 := Nat.mul_le_mul_left _ hlip2
      have hsum := Nat.le_trans hmul_tri (Nat.add_le_add hpart1 hpart2)
      dsimp only [m] at hsum; omega
  let C_step := (4 * k0) * q + (4 * k0) * M0
  have hiter : forall (r N : Nat),
      (4 * k0) * (traceDiscDm f N - traceDiscDm f (iterStepQDm q r N)).natAbs ≤
        r * C_step + (N - iterStepQDm q r N) := by
    intro r; induction r with
    | zero => intro N; dsimp only [iterStepQDm]; rw [Int.sub_self, Nat.zero_mul]; simp
    | succ r' ih =>
      intro N; dsimp only [iterStepQDm]
      have h1 := hone N; change _ ≤ C_step + _ at h1
      have h2 := ih (q * (N / (q + 1)))
      have hle1 : q * (N / (q + 1)) ≤ N := stepQ_le_self_dm q N
      have hle2 : iterStepQDm q r' (q * (N / (q + 1))) ≤ q * (N / (q + 1)) := iterStepQDm_le_self q r' _
      have htri : (traceDiscDm f N - traceDiscDm f (iterStepQDm q r' (q * (N / (q + 1))))).natAbs ≤
          (traceDiscDm f N - traceDiscDm f (q * (N / (q + 1)))).natAbs + (traceDiscDm f (q * (N / (q + 1))) - traceDiscDm f (iterStepQDm q r' (q * (N / (q + 1))))).natAbs := by omega
      have hmt := Nat.le_trans (Nat.mul_le_mul_left (4 * k0) htri) (by rw [Nat.mul_add]; exact Nat.add_le_add h1 h2)
      rw [Nat.succ_mul r' C_step]; omega
  let R := (4 * k0) * q
  let C_rem := R * C_step
  refine ⟨C_rem, fun N hN => ?_⟩
  have htel := hiter R N
  have hkill := ratio_pow_kill_dm q (4 * k0) hq
  have hpbound := iterStepQDm_pow_bound q R N
  have htail_small : (4 * k0) * iterStepQDm q R N ≤ N := by
    have hm1 : (q + 1) ^ R * ((4 * k0) * iterStepQDm q R N) ≤ (q + 1) ^ R * N := by
      calc (q + 1) ^ R * ((4 * k0) * iterStepQDm q R N)
          = (4 * k0) * ((q + 1) ^ R * iterStepQDm q R N) := by
            rw [← Nat.mul_assoc, Nat.mul_comm ((q + 1) ^ R) (4 * k0), Nat.mul_assoc]
        _ ≤ (4 * k0) * (q ^ R * N) := Nat.mul_le_mul_left _ hpbound
        _ = ((4 * k0) * q ^ R) * N := (Nat.mul_assoc _ _ _).symm
        _ ≤ (q + 1) ^ R * N := Nat.mul_le_mul_right N hkill
    exact Nat.le_of_mul_le_mul_left hm1 (Nat.pow_pos (by omega))
  have htail_disc : (4 * k0) * (traceDiscDm f (iterStepQDm q R N)).natAbs ≤ N :=
    Nat.le_trans (Nat.mul_le_mul_left _ (traceDiscDm_natAbs_le f _)) htail_small
  have habs : (traceDiscDm f N).natAbs ≤
      (traceDiscDm f N - traceDiscDm f (iterStepQDm q R N)).natAbs + (traceDiscDm f (iterStepQDm q R N)).natAbs := by omega
  have h4N : (4 * k0) * (traceDiscDm f N).natAbs ≤ 4 * N := by
    have hm_abs := Nat.le_trans (Nat.mul_le_mul_left (4 * k0) habs) (by rw [Nat.mul_add]; exact Nat.add_le_add htel htail_disc)
    dsimp only [C_rem] at hN; omega
  rw [Nat.mul_assoc 4 k0 _] at h4N
  exact Nat.le_of_mul_le_mul_left h4N (by decide)

def iterStepCDm (c : Nat) : Nat -> Nat -> Nat
  | 0, N => N
  | r + 1, N => iterStepCDm c r (N / c)

private theorem iterStepCDm_le_self (c : Nat) : forall r N : Nat, iterStepCDm c r N ≤ N
  | 0, _ => Nat.le_refl _
  | r + 1, N => Nat.le_trans (iterStepCDm_le_self c r _) (Nat.div_le_self N c)

private theorem iterStepCDm_pow_bound (c : Nat) : forall r N : Nat, c ^ r * iterStepCDm c r N ≤ N
  | 0, N => by rw [Nat.pow_zero, Nat.one_mul]; exact Nat.le_refl N
  | r + 1, N => by
    dsimp only [iterStepCDm]
    have ih := Nat.mul_le_mul_left c (iterStepCDm_pow_bound c r (N / c))
    rw [← Nat.mul_assoc, Nat.mul_comm c (c ^ r), ← Nat.pow_succ] at ih
    exact Nat.le_trans ih (Nat.mul_div_le N c)

private theorem self_le_pow_ge_two_dm (c : Nat) (hc : 2 ≤ c) : forall r : Nat, r ≤ c ^ r
  | 0 => Nat.zero_le _
  | r + 1 => by
    have ih := self_le_pow_ge_two_dm c hc r
    have hpos : 1 ≤ c ^ r := Nat.pow_pos (by omega)
    have h2 : 2 * (c ^ r) ≤ (c ^ r) * c := by rw [Nat.mul_comm (c ^ r) c]; exact Nat.mul_le_mul_right _ hc
    rw [Nat.pow_succ]; omega

/-- Moving integer-dilation `[n, c * n)` (`c >= 2`) and rational-ratio shell `[q * n, (q + 1) * n)`
(`q >= 1`) characterizations of `Problem2` (`moving_dilation_and_rational_shell_equivalences`). -/
theorem moving_dilation_and_rational_shell_equivalences :
    (forall c : Nat, 2 ≤ c ->
      (Problem2 ↔ forall k : Nat, 0 < k -> exists N0 : Nat, forall n : Nat, N0 ≤ n ->
        k * (centerDiscDm (c * n) - centerDiscDm n).natAbs ≤ n)) ∧
    (forall q : Nat, 1 ≤ q ->
      (Problem2 ↔ forall k : Nat, 0 < k -> exists N0 : Nat, forall n : Nat, N0 ≤ n ->
        k * (centerDiscDm ((q + 1) * n) - centerDiscDm (q * n)).natAbs ≤ n)) := by
  have hp2_iff : Problem2 ↔ forall k : Nat, 0 < k -> exists N0 : Nat, forall n : Nat, N0 ≤ n -> k * (centerDiscDm n).natAbs ≤ n := by
    unfold Problem2; simp only [centerDiscDm_eq_prize]
  refine ⟨fun c hc => ?_, fun q hq => ?_⟩
  · rw [hp2_iff]
    refine Iff.intro (fun hp2 k hk => ?_) (fun hdil k0 hk0 => ?_)
    · obtain ⟨N0, hN0⟩ := hp2 ((c + 1) * k) (Nat.mul_pos (by omega) hk)
      refine ⟨N0, fun n hn => ?_⟩
      have hcn : N0 ≤ c * n := Nat.le_trans hn (Nat.le_mul_of_pos_left n (by omega))
      have h1 := hN0 (c * n) hcn
      have h2 := hN0 n hn
      have htri : (centerDiscDm (c * n) - centerDiscDm n).natAbs ≤ (centerDiscDm (c * n)).natAbs + (centerDiscDm n).natAbs := by omega
      have hm := Nat.le_trans (Nat.mul_le_mul_left ((c + 1) * k) htri) (by rw [Nat.mul_add]; exact Nat.add_le_add h1 h2)
      have hr : c * n + n = (c + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
      rw [hr, Nat.mul_assoc (c + 1) k _] at hm
      exact Nat.le_of_mul_le_mul_left hm (by omega)
    · obtain ⟨M0, hM0⟩ := hdil (4 * k0) (by omega)
      let C_step := (4 * k0) * c + (4 * k0) * (c * M0)
      have hone : forall N : Nat,
          (4 * k0) * (centerDiscDm N - centerDiscDm (N / c)).natAbs ≤ C_step + (N - N / c) := by
        intro N; let m := N / c
        have hcm_le : c * m ≤ N := Nat.mul_div_le N c
        have hrem_le : N - c * m ≤ c := by
          have hd := Nat.div_add_mod N c; have hm := Nat.mod_lt N (show 0 < c by omega); dsimp only [m] at *; omega
        have hlip1 : (centerDiscDm N - centerDiscDm (c * m)).natAbs ≤ c :=
          Nat.le_trans (traceDiscDm_lip_le center hcm_le) hrem_le
        have hm_diff : m ≤ N - m := by have h2m : 2 * m ≤ c * m := Nat.mul_le_mul_right m hc; omega
        have htri : (centerDiscDm N - centerDiscDm m).natAbs ≤
            (centerDiscDm N - centerDiscDm (c * m)).natAbs + (centerDiscDm (c * m) - centerDiscDm m).natAbs := by omega
        have hp1 : (4 * k0) * (centerDiscDm N - centerDiscDm (c * m)).natAbs ≤ (4 * k0) * c := Nat.mul_le_mul_left _ hlip1
        by_cases hmM : M0 ≤ m
        · have hp2' := Nat.le_trans (hM0 m hmM) hm_diff
          have hsum := Nat.le_trans (Nat.mul_le_mul_left (4 * k0) htri) (by rw [Nat.mul_add]; exact Nat.add_le_add hp1 hp2')
          dsimp only [m, C_step] at hsum ⊢; omega
        · have hlip2 : (centerDiscDm (c * m) - centerDiscDm m).natAbs ≤ c * M0 := by
            have hl : (centerDiscDm (c * m) - centerDiscDm m).natAbs ≤ c * m - m :=
              traceDiscDm_lip_le center (Nat.le_mul_of_pos_left m (show 0 < c by omega))
            have _ := Nat.zero_le m; have hcm_b : c * m ≤ c * M0 := Nat.mul_le_mul_left c (by omega)
            exact Nat.le_trans hl (Nat.le_trans (Nat.sub_le _ _) hcm_b)
          have hp2' := Nat.mul_le_mul_left (4 * k0) hlip2
          have hsum := Nat.le_trans (Nat.mul_le_mul_left (4 * k0) htri) (by rw [Nat.mul_add]; exact Nat.add_le_add hp1 hp2')
          dsimp only [m, C_step] at hsum ⊢; omega
      have hiter : forall r N : Nat,
          (4 * k0) * (centerDiscDm N - centerDiscDm (iterStepCDm c r N)).natAbs ≤
            r * C_step + (N - iterStepCDm c r N) := by
        intro r; induction r with
        | zero => intro N; dsimp only [iterStepCDm]; rw [Int.sub_self, Nat.zero_mul]; simp
        | succ r' ih =>
          intro N; dsimp only [iterStepCDm]
          have h1 := hone N; have h2 := ih (N / c)
          have hle1 : N / c ≤ N := Nat.div_le_self N c
          have hle2 : iterStepCDm c r' (N / c) ≤ N / c := iterStepCDm_le_self c r' (N / c)
          have htri : (centerDiscDm N - centerDiscDm (iterStepCDm c r' (N / c))).natAbs ≤
              (centerDiscDm N - centerDiscDm (N / c)).natAbs + (centerDiscDm (N / c) - centerDiscDm (iterStepCDm c r' (N / c))).natAbs := by omega
          have hmt := Nat.le_trans (Nat.mul_le_mul_left (4 * k0) htri) (by rw [Nat.mul_add]; exact Nat.add_le_add h1 h2)
          rw [Nat.succ_mul r' C_step]; omega
      let R := 4 * k0
      let C_rem := R * C_step
      refine ⟨C_rem, fun N hN => ?_⟩
      have htel := hiter R N
      have hpow_le : (4 * k0) * iterStepCDm c R N ≤ N :=
        Nat.le_trans (Nat.mul_le_mul_right _ (self_le_pow_ge_two_dm c hc R)) (iterStepCDm_pow_bound c R N)
      have htail_d : (4 * k0) * (centerDiscDm (iterStepCDm c R N)).natAbs ≤ N :=
        Nat.le_trans (Nat.mul_le_mul_left _ (traceDiscDm_natAbs_le center _)) hpow_le
      have habs : (centerDiscDm N).natAbs ≤
          (centerDiscDm N - centerDiscDm (iterStepCDm c R N)).natAbs + (centerDiscDm (iterStepCDm c R N)).natAbs := by omega
      have h4N : (4 * k0) * (centerDiscDm N).natAbs ≤ 4 * N := by
        have hm_abs := Nat.le_trans (Nat.mul_le_mul_left (4 * k0) habs) (by rw [Nat.mul_add]; exact Nat.add_le_add htel htail_d)
        dsimp only [C_rem] at hN; omega
      rw [Nat.mul_assoc 4 k0 _] at h4N
      exact Nat.le_of_mul_le_mul_left h4N (by decide)
  · rw [hp2_iff]
    refine Iff.intro (fun hp2 k hk => ?_) (fun hsh k0 hk0 => ?_)
    · obtain ⟨N0, hN0⟩ := hp2 ((2 * q + 1) * k) (Nat.mul_pos (by omega) hk)
      refine ⟨N0, fun n hn => ?_⟩
      have hqn : N0 ≤ q * n := Nat.le_trans hn (Nat.le_mul_of_pos_left n (by omega))
      have hq1n : N0 ≤ (q + 1) * n := Nat.le_trans hn (Nat.le_mul_of_pos_left n (by omega))
      have h1 := hN0 ((q + 1) * n) hq1n
      have h2 := hN0 (q * n) hqn
      have htri : (centerDiscDm ((q + 1) * n) - centerDiscDm (q * n)).natAbs ≤
          (centerDiscDm ((q + 1) * n)).natAbs + (centerDiscDm (q * n)).natAbs := by omega
      have hm := Nat.le_trans (Nat.mul_le_mul_left ((2 * q + 1) * k) htri) (by rw [Nat.mul_add]; exact Nat.add_le_add h1 h2)
      have hr : (q + 1) * n + q * n = (2 * q + 1) * n := by
        rw [← Nat.add_mul, show (q + 1) + q = 2 * q + 1 by omega]
      rw [hr, Nat.mul_assoc (2 * q + 1) k _] at hm
      exact Nat.le_of_mul_le_mul_left hm (by omega)
    · obtain ⟨M0, hM0⟩ := hsh (4 * k0) (by omega)
      exact rational_shell_single_accuracy_contraction center hq hk0 hM0

/-! ### 2. All-Degree Polynomial Moments (`polyMomentDm`), Abelian Identity, & Tauberian Equivalence (Headlines 2 & 3) -/

def polyMomentDm (f : Nat -> Bool) (p : Nat) : Nat -> Int
  | 0 => 0
  | n + 1 => polyMomentDm f p n + ((n ^ p : Nat) : Int) * spinValDm (f n)

def abelTailDm (f : Nat -> Bool) (p : Nat) : Nat -> Int
  | 0 => 0
  | m + 1 => abelTailDm f p m + ((((m + 1) ^ p : Nat) : Int) - ((m ^ p : Nat) : Int)) * traceDiscDm f (m + 1)

private theorem mul_pow_dm (a b : Nat) : forall p : Nat, (a * b) ^ p = a ^ p * b ^ p
  | 0 => by simp
  | p + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, mul_pow_dm a b p]
    calc ((a ^ p * b ^ p) * (a * b))
        = a ^ p * (b ^ p * (a * b)) := Nat.mul_assoc _ _ _
      _ = a ^ p * (a * (b ^ p * b)) := by congr 1; rw [← Nat.mul_assoc (b ^ p) a b, Nat.mul_comm (b ^ p) a, Nat.mul_assoc]
      _ = (a ^ p * a) * (b ^ p * b) := (Nat.mul_assoc _ _ _).symm

/-- Exact all-degree Abelian summation-by-parts identity and homogeneous shell increment bound
for arbitrary Boolean traces (`higher_polynomial_moment_abel_and_shell_bounds`). -/
theorem higher_polynomial_moment_abel_and_shell_bounds (f : Nat -> Bool) (p : Nat) :
    (forall M : Nat,
      polyMomentDm f p (M + 1) + abelTailDm f p M = ((M ^ p : Nat) : Int) * traceDiscDm f (M + 1)) ∧
    (forall q n : Nat,
      ((polyMomentDm f p ((q + 1) * n) - polyMomentDm f p (q * n)) -
        (((q * n) ^ p : Nat) : Int) * (traceDiscDm f ((q + 1) * n) - traceDiscDm f (q * n))).natAbs ≤
        ((q + 1) ^ p - q ^ p) * (n ^ (p + 1))) := by
  refine ⟨?_, ?_⟩
  · intro M; induction M with
    | zero =>
      dsimp only [polyMomentDm, abelTailDm, traceDiscDm]
      rw [Int.zero_add, Int.add_zero, Int.zero_add]
    | succ M' ih =>
      dsimp only [polyMomentDm, abelTailDm, traceDiscDm]
      have hring : forall (A B D S : Int), (A * D + B * S) + ((B - A) * D) = B * (D + S) := by
        intro A B D S; rw [Int.sub_mul, Int.mul_add]; omega
      calc (polyMomentDm f p (M' + 1) + (((M' + 1) ^ p : Nat) : Int) * spinValDm (f (M' + 1))) +
             (abelTailDm f p M' + ((((M' + 1) ^ p : Nat) : Int) - ((M' ^ p : Nat) : Int)) * traceDiscDm f (M' + 1))
          = ((polyMomentDm f p (M' + 1) + abelTailDm f p M') + (((M' + 1) ^ p : Nat) : Int) * spinValDm (f (M' + 1))) +
             ((((M' + 1) ^ p : Nat) : Int) - ((M' ^ p : Nat) : Int)) * traceDiscDm f (M' + 1) := by omega
        _ = (((M' ^ p : Nat) : Int) * traceDiscDm f (M' + 1) + (((M' + 1) ^ p : Nat) : Int) * spinValDm (f (M' + 1))) +
             ((((M' + 1) ^ p : Nat) : Int) - ((M' ^ p : Nat) : Int)) * traceDiscDm f (M' + 1) := by rw [ih]
        _ = (((M' + 1) ^ p : Nat) : Int) * (traceDiscDm f (M' + 1) + spinValDm (f (M' + 1))) := hring _ _ _ _
  · intro q n
    have hstep : forall (j : Nat), j ≤ n ->
        ((polyMomentDm f p (q * n + j) - polyMomentDm f p (q * n)) -
          (((q * n) ^ p : Nat) : Int) * (traceDiscDm f (q * n + j) - traceDiscDm f (q * n))).natAbs ≤
          j * (((q + 1) * n) ^ p - (q * n) ^ p) := by
      intro j; induction j with
      | zero => intro _; rw [Nat.add_zero, Int.sub_self, Int.sub_self, Int.mul_zero, Int.sub_self, Nat.zero_mul]; simp
      | succ j' ih =>
        intro hj
        have ih0 := ih (by omega)
        rw [← Nat.add_assoc]; dsimp only [polyMomentDm, traceDiscDm]
        let W0 : Int := (((q * n) ^ p : Nat) : Int)
        let Wj : Int := (((q * n + j') ^ p : Nat) : Int)
        let S : Int := spinValDm (f (q * n + j'))
        let Prev : Int := (polyMomentDm f p (q * n + j') - polyMomentDm f p (q * n)) - W0 * (traceDiscDm f (q * n + j') - traceDiscDm f (q * n))
        change Prev.natAbs ≤ _ at ih0
        have hsplit : (polyMomentDm f p (q * n + j') + Wj * S - polyMomentDm f p (q * n)) -
            W0 * (traceDiscDm f (q * n + j') + S - traceDiscDm f (q * n)) = Prev + (Wj - W0) * S := by
          dsimp only [Prev]; rw [Int.mul_sub, Int.mul_add, Int.mul_sub, Int.sub_mul]; omega
        rw [hsplit]
        have hlo : (q * n) ^ p ≤ (q * n + j') ^ p := Nat.pow_le_pow_left (by omega) p
        have hhi : (q * n + j') ^ p ≤ ((q + 1) * n) ^ p := Nat.pow_le_pow_left (by rw [Nat.add_mul, Nat.one_mul]; omega) p
        have hterm : ((Wj - W0) * S).natAbs ≤ ((q + 1) * n) ^ p - (q * n) ^ p := by
          dsimp only [S]; rw [natAbs_mul_spinValDm]; dsimp only [Wj, W0]; omega
        have htri : (Prev + (Wj - W0) * S).natAbs ≤ Prev.natAbs + ((Wj - W0) * S).natAbs := by omega
        rw [Nat.succ_mul]; exact Nat.le_trans htri (Nat.add_le_add ih0 hterm)
    have hfull := hstep n (Nat.le_refl n)
    rw [show q * n + n = (q + 1) * n by rw [Nat.add_mul, Nat.one_mul]] at hfull
    have hhom : n * (((q + 1) * n) ^ p - (q * n) ^ p) = ((q + 1) ^ p - q ^ p) * (n ^ (p + 1)) := by
      rw [mul_pow_dm (q + 1) n p, mul_pow_dm q n p, ← Nat.sub_mul]
      calc n * (((q + 1) ^ p - q ^ p) * n ^ p)
          = ((q + 1) ^ p - q ^ p) * (n ^ p * n) := by
            rw [← Nat.mul_assoc, Nat.mul_comm n ((q + 1) ^ p - q ^ p), Nat.mul_assoc, Nat.mul_comm n (n ^ p)]
        _ = ((q + 1) ^ p - q ^ p) * (n ^ (p + 1)) := by rw [← Nat.pow_succ]
    rwa [hhom] at hfull

private theorem pow_diff_bound_dm (q : Nat) (hq : 1 ≤ q) :
    forall p : Nat, q * ((q + 1) ^ p - q ^ p) ≤ (p * (2 ^ p)) * (q ^ p)
  | 0 => by simp
  | p + 1 => by
    have ih := pow_diff_bound_dm q hq p
    have hqp_le : q ^ p ≤ (q + 1) ^ p := Nat.pow_le_pow_left (by omega) p
    have hexp : (q + 1) ^ (p + 1) - q ^ (p + 1) = ((q + 1) ^ p - q ^ p) * (q + 1) + q ^ p := by
      rw [Nat.pow_succ (q + 1) p, Nat.pow_succ q p, Nat.sub_mul,
          Nat.mul_add ((q + 1) ^ p) q 1, Nat.mul_add (q ^ p) q 1, Nat.mul_one, Nat.mul_one]
      have hq_mul : q ^ p * q ≤ (q + 1) ^ p * q := Nat.mul_le_mul_right q hqp_le
      omega
    rw [hexp, Nat.mul_add]
    have h1 : q * (((q + 1) ^ p - q ^ p) * (q + 1)) ≤ ((p * (2 ^ p)) * (q ^ p)) * (2 * q) := by
      rw [← Nat.mul_assoc q _ (q + 1)]
      exact Nat.mul_le_mul ih (by omega : q + 1 ≤ 2 * q)
    have h1_rw : ((p * (2 ^ p)) * (q ^ p)) * (2 * q) = (p * (2 ^ (p + 1))) * (q ^ (p + 1)) := by
      calc ((p * (2 ^ p)) * (q ^ p)) * (2 * q)
          = (p * (2 ^ p)) * ((q ^ p) * (2 * q)) := Nat.mul_assoc _ _ _
        _ = (p * (2 ^ p)) * (2 * (q ^ p * q)) := by
            congr 1; rw [← Nat.mul_assoc (q ^ p) 2 q, Nat.mul_comm (q ^ p) 2, Nat.mul_assoc]
        _ = ((p * (2 ^ p)) * 2) * (q ^ (p + 1)) := by rw [← Nat.mul_assoc, ← Nat.pow_succ]
        _ = (p * (2 ^ (p + 1))) * (q ^ (p + 1)) := by rw [Nat.mul_assoc p (2 ^ p) 2, ← Nat.pow_succ]
    rw [h1_rw] at h1
    have h2 : q * (q ^ p) ≤ (1 * (2 ^ (p + 1))) * (q ^ (p + 1)) := by
      rw [Nat.mul_comm q (q ^ p), ← Nat.pow_succ, Nat.one_mul]
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    calc q * (((q + 1) ^ p - q ^ p) * (q + 1)) + q * (q ^ p)
        ≤ (p * (2 ^ (p + 1))) * (q ^ (p + 1)) + (1 * (2 ^ (p + 1))) * (q ^ (p + 1)) := Nat.add_le_add h1 h2
      _ = ((p + 1) * (2 ^ (p + 1))) * (q ^ (p + 1)) := by rw [← Nat.add_mul, ← Nat.add_mul]

private theorem choose_q_pow_diff_dm (p K : Nat) :
    let q := K * (p * (2 ^ p)) + 1
    K * ((q + 1) ^ p - q ^ p) ≤ q ^ p := by
  dsimp only
  let q := K * (p * (2 ^ p)) + 1
  have hpd := pow_diff_bound_dm q (by dsimp only [q]; omega) p
  have hm : q * (K * ((q + 1) ^ p - q ^ p)) ≤ q * (q ^ p) := by
    calc q * (K * ((q + 1) ^ p - q ^ p))
        = K * (q * ((q + 1) ^ p - q ^ p)) := by rw [← Nat.mul_assoc, Nat.mul_comm q K, Nat.mul_assoc]
      _ ≤ K * ((p * (2 ^ p)) * (q ^ p)) := Nat.mul_le_mul_left K hpd
      _ = (K * (p * (2 ^ p))) * (q ^ p) := (Nat.mul_assoc _ _ _).symm
      _ ≤ q * (q ^ p) := Nat.mul_le_mul_right _ (by dsimp only [q]; omega)
  exact Nat.le_of_mul_le_mul_left hm (by dsimp only [q]; omega)

/-- Universal all-degree polynomial moment Tauberian equivalence (`problem2_all_degree_polynomial_moment_equivalence`):
for every polynomial degree `p : Nat`, `Problem2` holds if and only if
`sum_{t < N} t^p * spinCell t 0 = o(N^(p + 1))`. -/
theorem problem2_all_degree_polynomial_moment_equivalence (p : Nat) :
    Problem2 ↔ forall k : Nat, 0 < k -> exists N0 : Nat, forall N : Nat, N0 ≤ N ->
      k * (polyMomentDm center p N).natAbs ≤ N ^ (p + 1) := by
  have hp2_iff : Problem2 ↔ forall k : Nat, 0 < k -> exists N0 : Nat, forall n : Nat, N0 ≤ n -> k * (centerDiscDm n).natAbs ≤ n := by
    unfold Problem2; simp only [centerDiscDm_eq_prize]
  have ⟨habel, hshell_id⟩ := higher_polynomial_moment_abel_and_shell_bounds center p
  refine Iff.intro (fun hp2 k hk => ?_) (fun hmom => ?_)
  · obtain ⟨N1, hN1⟩ := hp2_iff.mp hp2 (3 * k) (by omega)
    have htail_inc : forall d : Nat,
        (3 * k) * (abelTailDm center p (N1 + d) - abelTailDm center p N1).natAbs ≤
          ((N1 + d) ^ p - N1 ^ p) * (N1 + d + 1) := by
      intro d; induction d with
      | zero => rw [Nat.add_zero, Int.sub_self, Nat.sub_self, Nat.zero_mul]; simp
      | succ d' ih =>
        let m := N1 + d'
        rw [show N1 + (d' + 1) = m + 1 by dsimp only [m]; omega, show m + 1 + 1 = m + 2 by omega]
        dsimp only [abelTailDm]
        change (3 * k) * (abelTailDm center p m + ((((m + 1) ^ p : Nat) : Int) - ((m ^ p : Nat) : Int)) * centerDiscDm (m + 1) - abelTailDm center p N1).natAbs ≤ _
        have hmp : m ^ p ≤ (m + 1) ^ p := Nat.pow_le_pow_left (by omega) p
        have hNp : N1 ^ p ≤ m ^ p := Nat.pow_le_pow_left (by dsimp only [m]; omega) p
        have hdisc : (3 * k) * (centerDiscDm (m + 1)).natAbs ≤ m + 1 := hN1 (m + 1) (by dsimp only [m]; omega)
        have hterm : (3 * k) * (((((m + 1) ^ p : Nat) : Int) - ((m ^ p : Nat) : Int)) * centerDiscDm (m + 1)).natAbs ≤
            ((m + 1) ^ p - m ^ p) * (m + 2) := by
          have hnat : (((((m + 1) ^ p : Nat) : Int) - ((m ^ p : Nat) : Int)) * centerDiscDm (m + 1)).natAbs =
              ((m + 1) ^ p - m ^ p) * (centerDiscDm (m + 1)).natAbs := by
            rw [Int.natAbs_mul]
            have hd_abs : ((((m + 1) ^ p : Nat) : Int) - ((m ^ p : Nat) : Int)).natAbs = (m + 1) ^ p - m ^ p := by omega
            rw [hd_abs]
          rw [hnat, ← Nat.mul_assoc, Nat.mul_comm (3 * k) ((m + 1) ^ p - m ^ p), Nat.mul_assoc]
          exact Nat.mul_le_mul_left _ (Nat.le_trans hdisc (by omega))
        have ih' : (3 * k) * (abelTailDm center p m - abelTailDm center p N1).natAbs ≤ (m ^ p - N1 ^ p) * (m + 2) :=
          Nat.le_trans ih (Nat.mul_le_mul_left _ (by dsimp only [m]; omega))
        have htri : (abelTailDm center p m + ((((m + 1) ^ p : Nat) : Int) - ((m ^ p : Nat) : Int)) * centerDiscDm (m + 1) - abelTailDm center p N1).natAbs ≤
            (abelTailDm center p m - abelTailDm center p N1).natAbs + (((((m + 1) ^ p : Nat) : Int) - ((m ^ p : Nat) : Int)) * centerDiscDm (m + 1)).natAbs := by omega
        have hcomb : (m ^ p - N1 ^ p) * (m + 2) + ((m + 1) ^ p - m ^ p) * (m + 2) = ((m + 1) ^ p - N1 ^ p) * (m + 2) := by
          rw [← Nat.add_mul]; congr 1; omega
        rw [← hcomb]
        exact Nat.le_trans (Nat.mul_le_mul_left (3 * k) htri) (by rw [Nat.mul_add]; exact Nat.add_le_add ih' hterm)
    let C0 := (3 * k) * (abelTailDm center p N1).natAbs + N1 + 1
    refine ⟨C0, fun N hN => ?_⟩
    have hN_pos : 1 ≤ N := by dsimp only [C0] at hN; omega
    let M := N - 1
    have hMN : M + 1 = N := by omega
    have hM_ge : N1 ≤ M := by dsimp only [M, C0] at *; omega
    have hid := habel M; rw [hMN] at hid
    have habs_pm : (polyMomentDm center p N).natAbs ≤
        (((M ^ p : Nat) : Int) * centerDiscDm N).natAbs + (abelTailDm center p M - abelTailDm center p N1).natAbs + (abelTailDm center p N1).natAbs := by
      change (polyMomentDm center p N).natAbs ≤ (((M ^ p : Nat) : Int) * traceDiscDm center N).natAbs + _ + _
      omega
    have hm_pm := Nat.mul_le_mul_left (3 * k) habs_pm
    rw [Nat.mul_add, Nat.mul_add] at hm_pm
    have h1 : (3 * k) * (((M ^ p : Nat) : Int) * centerDiscDm N).natAbs ≤ N ^ (p + 1) := by
      rw [Int.natAbs_mul, show ((M ^ p : Nat) : Int).natAbs = M ^ p by rfl]
      rw [← Nat.mul_assoc, Nat.mul_comm (3 * k) (M ^ p), Nat.mul_assoc]
      have hdN : (3 * k) * (centerDiscDm N).natAbs ≤ N := hN1 N (by omega)
      have hMp : M ^ p ≤ N ^ p := Nat.pow_le_pow_left (by omega) p
      calc (M ^ p) * ((3 * k) * (centerDiscDm N).natAbs) ≤ (N ^ p) * N := Nat.mul_le_mul hMp hdN
        _ = N ^ (p + 1) := (Nat.pow_succ N p).symm
    have h2 : (3 * k) * (abelTailDm center p M - abelTailDm center p N1).natAbs ≤ N ^ (p + 1) := by
      have ht := htail_inc (M - N1)
      rw [show N1 + (M - N1) = M by omega, hMN] at ht
      have hMp : M ^ p - N1 ^ p ≤ N ^ p := Nat.le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_left (by omega) p)
      exact Nat.le_trans ht (by rw [Nat.pow_succ]; exact Nat.mul_le_mul_right N hMp)
    have h3 : (3 * k) * (abelTailDm center p N1).natAbs ≤ N ^ (p + 1) := by
      have hc_le : (3 * k) * (abelTailDm center p N1).natAbs ≤ N := by dsimp only [C0] at hN; omega
      have hN_pow : N ≤ N ^ (p + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.le_mul_of_pos_right N (Nat.pow_pos hN_pos)
      exact Nat.le_trans hc_le hN_pow
    have htot : 3 * (k * (polyMomentDm center p N).natAbs) ≤ 3 * (N ^ (p + 1)) := by
      rw [← Nat.mul_assoc 3 k _]; omega
    exact Nat.le_of_mul_le_mul_left htot (by omega)
  · rw [hp2_iff]; intro k0 hk0
    let K := 8 * k0
    let q := K * (p * (2 ^ p)) + 1
    have hq1 : 1 ≤ q := by dsimp only [q]; omega
    have hq_diff : K * ((q + 1) ^ p - q ^ p) ≤ q ^ p := choose_q_pow_diff_dm p K
    let K_mom := 2 * K * ((q + 1) ^ (p + 1))
    obtain ⟨N_m, hN_m⟩ := hmom K_mom (Nat.mul_pos (by dsimp only [K]; omega) (Nat.pow_pos (by omega)))
    let M0 := max 1 N_m
    apply rational_shell_single_accuracy_contraction center hq1 hk0 (M0 := M0)
    intro m hm
    have hm1 : 1 ≤ m := Nat.le_trans (Nat.le_max_left 1 N_m) hm
    have hm_Nm : N_m ≤ m := Nat.le_trans (Nat.le_max_right 1 N_m) hm
    have hqm_Nm : N_m ≤ q * m := Nat.le_trans hm_Nm (Nat.le_mul_of_pos_left m (by omega))
    have hq1m_Nm : N_m ≤ (q + 1) * m := Nat.le_trans hm_Nm (Nat.le_mul_of_pos_left m (by omega))
    have hsh := hshell_id q m
    have habs_q : (((q * m) ^ p : Nat) : Int).natAbs * (centerDiscDm ((q + 1) * m) - centerDiscDm (q * m)).natAbs ≤
        ((polyMomentDm center p ((q + 1) * m)).natAbs + (polyMomentDm center p (q * m)).natAbs) + ((q + 1) ^ p - q ^ p) * (m ^ (p + 1)) := by
      rw [← Int.natAbs_mul]; change ((((q * m) ^ p : Nat) : Int) * (traceDiscDm center ((q + 1) * m) - traceDiscDm center (q * m))).natAbs ≤ _
      omega
    rw [show (((q * m) ^ p : Nat) : Int).natAbs = q ^ p * m ^ p by exact mul_pow_dm q m p] at habs_q
    have hm1_b := hN_m ((q + 1) * m) hq1m_Nm
    have hm2_b := hN_m (q * m) hqm_Nm
    have hm2_up : K_mom * (polyMomentDm center p (q * m)).natAbs ≤ ((q + 1) * m) ^ (p + 1) :=
      Nat.le_trans hm2_b (Nat.pow_le_pow_left (Nat.mul_le_mul_right m (by omega)) (p + 1))
    have hsum_mom : K * ((polyMomentDm center p ((q + 1) * m)).natAbs + (polyMomentDm center p (q * m)).natAbs) ≤ q ^ p * (m ^ (p + 1)) := by
      have h2K : (2 * ((q + 1) ^ (p + 1))) * (K * ((polyMomentDm center p ((q + 1) * m)).natAbs + (polyMomentDm center p (q * m)).natAbs)) ≤
          (2 * ((q + 1) ^ (p + 1))) * (m ^ (p + 1)) := by
        have hl : (2 * ((q + 1) ^ (p + 1))) * (K * ((polyMomentDm center p ((q + 1) * m)).natAbs + (polyMomentDm center p (q * m)).natAbs)) =
            K_mom * (polyMomentDm center p ((q + 1) * m)).natAbs + K_mom * (polyMomentDm center p (q * m)).natAbs := by
          calc (2 * ((q + 1) ^ (p + 1))) * (K * ((polyMomentDm center p ((q + 1) * m)).natAbs + (polyMomentDm center p (q * m)).natAbs))
              = ((2 * ((q + 1) ^ (p + 1))) * K) * ((polyMomentDm center p ((q + 1) * m)).natAbs + (polyMomentDm center p (q * m)).natAbs) := (Nat.mul_assoc _ _ _).symm
            _ = K_mom * ((polyMomentDm center p ((q + 1) * m)).natAbs + (polyMomentDm center p (q * m)).natAbs) := by
                congr 1; dsimp only [K_mom]; rw [Nat.mul_assoc 2 ((q + 1) ^ (p + 1)) K, Nat.mul_comm ((q + 1) ^ (p + 1)) K, ← Nat.mul_assoc 2 K _]
            _ = K_mom * (polyMomentDm center p ((q + 1) * m)).natAbs + K_mom * (polyMomentDm center p (q * m)).natAbs := Nat.mul_add _ _ _
        have hr_pow : (2 * ((q + 1) ^ (p + 1))) * (m ^ (p + 1)) = ((q + 1) * m) ^ (p + 1) + ((q + 1) * m) ^ (p + 1) := by
          rw [Nat.mul_assoc 2 ((q + 1) ^ (p + 1)) (m ^ (p + 1)), ← mul_pow_dm (q + 1) m (p + 1), Nat.two_mul]
        rw [hl, hr_pow]; exact Nat.add_le_add hm1_b hm2_up
      have h1_le : K * ((polyMomentDm center p ((q + 1) * m)).natAbs + (polyMomentDm center p (q * m)).natAbs) ≤ m ^ (p + 1) :=
        Nat.le_of_mul_le_mul_left h2K (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
      exact Nat.le_trans h1_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos hq1))
    have hr2 : K * (((q + 1) ^ p - q ^ p) * (m ^ (p + 1))) ≤ q ^ p * (m ^ (p + 1)) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hq_diff
    have h2qp : K * ((q ^ p * m ^ p) * (centerDiscDm ((q + 1) * m) - centerDiscDm (q * m)).natAbs) ≤ (2 * (q ^ p)) * (m ^ (p + 1)) := by
      have hK_all := Nat.mul_le_mul_left K habs_q
      rw [Nat.mul_add K ((polyMomentDm center p ((q + 1) * m)).natAbs + (polyMomentDm center p (q * m)).natAbs) _] at hK_all
      have hsum2 := Nat.add_le_add hsum_mom hr2
      rw [← Nat.add_mul (q ^ p) (q ^ p) (m ^ (p + 1)), ← Nat.two_mul (q ^ p)] at hsum2
      exact Nat.le_trans hK_all hsum2
    have hl_eq : K * ((q ^ p * m ^ p) * (centerDiscDm ((q + 1) * m) - centerDiscDm (q * m)).natAbs) =
        (2 * (q ^ p * m ^ p)) * ((4 * k0) * (centerDiscDm ((q + 1) * m) - centerDiscDm (q * m)).natAbs) := by
      dsimp only [K]
      calc (8 * k0) * ((q ^ p * m ^ p) * (centerDiscDm ((q + 1) * m) - centerDiscDm (q * m)).natAbs)
          = ((2 * (4 * k0)) * (q ^ p * m ^ p)) * (centerDiscDm ((q + 1) * m) - centerDiscDm (q * m)).natAbs := by
            rw [← Nat.mul_assoc (8 * k0) _ _, show 8 * k0 = 2 * (4 * k0) by omega]
        _ = (2 * (q ^ p * m ^ p)) * ((4 * k0) * (centerDiscDm ((q + 1) * m) - centerDiscDm (q * m)).natAbs) := by
            rw [Nat.mul_assoc 2 (4 * k0) _, Nat.mul_comm (4 * k0) (q ^ p * m ^ p), ← Nat.mul_assoc 2 _ (4 * k0), Nat.mul_assoc]
    have hr_eq : (2 * (q ^ p)) * (m ^ (p + 1)) = (2 * (q ^ p * m ^ p)) * m := by
      rw [Nat.pow_succ m p, ← Nat.mul_assoc (2 * (q ^ p)) (m ^ p) m, Nat.mul_assoc 2 (q ^ p) (m ^ p)]
    rw [hl_eq, hr_eq] at h2qp
    exact Nat.le_of_mul_le_mul_left h2qp (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos hq1) (Nat.pow_pos hm1)))

/-! ### 3. All-Order Hardy-Littlewood Iterated `(C, p)` Cesaro Hierarchy (Headline 4) -/

def sumPrefixIntDm (g : Nat -> Int) : Nat -> Int
  | 0 => 0
  | n + 1 => sumPrefixIntDm g n + g n

def iterCesaroDm (f : Nat -> Bool) : Nat -> Nat -> Int
  | 0 => traceDiscDm f
  | p + 1 => sumPrefixIntDm (iterCesaroDm f p)

theorem iterCesaroDm_natAbs_le (f : Nat -> Bool) :
    forall (p N : Nat), (iterCesaroDm f p N).natAbs ≤ N ^ (p + 1)
  | 0, N => by unfold iterCesaroDm; rw [Nat.pow_one]; exact traceDiscDm_natAbs_le f N
  | p + 1, 0 => Nat.zero_le _
  | p + 1, M + 1 => by
    change (iterCesaroDm f (p + 1) M + iterCesaroDm f p M).natAbs ≤ (M + 1) ^ (p + 2)
    have ih_hi := iterCesaroDm_natAbs_le f (p + 1) M
    have ih_lo := iterCesaroDm_natAbs_le f p M
    have htri : (iterCesaroDm f (p + 1) M + iterCesaroDm f p M).natAbs ≤
        (iterCesaroDm f (p + 1) M).natAbs + (iterCesaroDm f p M).natAbs := by omega
    have hpow : M ^ (p + 2) + M ^ (p + 1) ≤ (M + 1) ^ (p + 2) := by
      rw [Nat.pow_succ (M + 1) (p + 1), Nat.mul_add, Nat.mul_one]
      have h1 : M ^ (p + 2) ≤ ((M + 1) ^ (p + 1)) * M := by
        rw [Nat.pow_succ M (p + 1)]; exact Nat.mul_le_mul_right M (Nat.pow_le_pow_left (by omega) (p + 1))
      have h2 : M ^ (p + 1) ≤ (M + 1) ^ (p + 1) := Nat.pow_le_pow_left (by omega) (p + 1)
      exact Nat.add_le_add h1 h2
    exact Nat.le_trans htri (Nat.le_trans (Nat.add_le_add ih_hi ih_lo) hpow)

private theorem iterCesaroDm_step_le (f : Nat -> Bool) :
    forall (p m : Nat), (iterCesaroDm f p (m + 1) - iterCesaroDm f p m).natAbs ≤ (m + 1) ^ p
  | 0, m => by
    dsimp only [iterCesaroDm, traceDiscDm, spinValDm]; rw [Nat.pow_zero]
    cases f m <;> omega
  | p + 1, m => by
    change (iterCesaroDm f (p + 1) m + iterCesaroDm f p m - iterCesaroDm f (p + 1) m).natAbs ≤ (m + 1) ^ (p + 1)
    have heq : (iterCesaroDm f (p + 1) m + iterCesaroDm f p m - iterCesaroDm f (p + 1) m).natAbs =
        (iterCesaroDm f p m).natAbs := by omega
    rw [heq]
    exact Nat.le_trans (iterCesaroDm_natAbs_le f p m) (Nat.pow_le_pow_left (by omega) (p + 1))

private theorem iterCesaroDm_lip_window (f : Nat -> Bool) (p N H : Nat) :
    forall j : Nat, j ≤ H -> (iterCesaroDm f p (N + j) - iterCesaroDm f p N).natAbs ≤ j * ((N + H) ^ p)
  | 0, _ => by rw [Nat.add_zero, Int.sub_self, Nat.zero_mul]; simp
  | j + 1, hj => by
    have ih := iterCesaroDm_lip_window f p N H j (by omega)
    have hst : (iterCesaroDm f p (N + j + 1) - iterCesaroDm f p (N + j)).natAbs ≤ (N + H) ^ p :=
      Nat.le_trans (iterCesaroDm_step_le f p (N + j)) (Nat.pow_le_pow_left (by omega) p)
    rw [← Nat.add_assoc N j 1]
    have htri : (iterCesaroDm f p (N + j + 1) - iterCesaroDm f p N).natAbs ≤
        (iterCesaroDm f p (N + j) - iterCesaroDm f p N).natAbs + (iterCesaroDm f p (N + j + 1) - iterCesaroDm f p (N + j)).natAbs := by omega
    rw [Nat.succ_mul j ((N + H) ^ p)]
    exact Nat.le_trans htri (Nat.add_le_add ih hst)

private theorem iterCesaroDm_window_approx (f : Nat -> Bool) (p N H : Nat) :
    ((iterCesaroDm f (p + 1) (N + H) - iterCesaroDm f (p + 1) N) - (H : Int) * iterCesaroDm f p N).natAbs ≤
      (H * H) * ((N + H) ^ p) := by
  have hloop : forall d : Nat, d ≤ H ->
      ((iterCesaroDm f (p + 1) (N + d) - iterCesaroDm f (p + 1) N) - (d : Int) * iterCesaroDm f p N).natAbs ≤
        d * (H * ((N + H) ^ p)) := by
    intro d; induction d with
    | zero => intro _; simp
    | succ d' ih =>
      intro hd
      have ih0 := ih (by omega)
      rw [← Nat.add_assoc N d' 1]; change ((iterCesaroDm f (p + 1) (N + d') + iterCesaroDm f p (N + d') - iterCesaroDm f (p + 1) N) - ((d' + 1 : Nat) : Int) * iterCesaroDm f p N).natAbs ≤ _
      let Prev := (iterCesaroDm f (p + 1) (N + d') - iterCesaroDm f (p + 1) N) - (d' : Int) * iterCesaroDm f p N
      let Diff := iterCesaroDm f p (N + d') - iterCesaroDm f p N
      change Prev.natAbs ≤ _ at ih0
      have hsplit : (iterCesaroDm f (p + 1) (N + d') + iterCesaroDm f p (N + d') - iterCesaroDm f (p + 1) N) -
          ((d' + 1 : Nat) : Int) * iterCesaroDm f p N = Prev + Diff := by
        dsimp only [Prev, Diff]; rw [Int.natCast_add, Int.add_mul]; simp only [Int.natCast_one, Int.one_mul]; omega
      rw [hsplit]
      have hdiff_le : Diff.natAbs ≤ H * ((N + H) ^ p) :=
        Nat.le_trans (iterCesaroDm_lip_window f p N H d' (by omega)) (Nat.mul_le_mul_right _ (by omega))
      have htri : (Prev + Diff).natAbs ≤ Prev.natAbs + Diff.natAbs := by omega
      rw [Nat.succ_mul d' (H * ((N + H) ^ p))]
      exact Nat.le_trans htri (Nat.add_le_add ih0 hdiff_le)
  have hH := hloop H (Nat.le_refl H)
  rwa [← Nat.mul_assoc H H _] at hH

private theorem iterCesaroDm_level_iff (f : Nat -> Bool) (p : Nat) :
    (forall k : Nat, 0 < k -> exists N0 : Nat, forall N : Nat, N0 ≤ N -> k * (iterCesaroDm f p N).natAbs ≤ N ^ (p + 1)) ↔
    (forall k : Nat, 0 < k -> exists N0 : Nat, forall N : Nat, N0 ≤ N -> k * (iterCesaroDm f (p + 1) N).natAbs ≤ N ^ (p + 2)) := by
  refine Iff.intro (fun hlo k hk => ?_) (fun hhi k hk => ?_)
  · obtain ⟨N1, hN1⟩ := hlo (2 * k) (by omega)
    have hinc : forall d : Nat,
        (2 * k) * (iterCesaroDm f (p + 1) (N1 + d) - iterCesaroDm f (p + 1) N1).natAbs ≤ d * ((N1 + d) ^ (p + 1)) := by
      intro d; induction d with
      | zero => simp
      | succ d' ih =>
        rw [← Nat.add_assoc N1 d' 1]; dsimp only [iterCesaroDm, sumPrefixIntDm]
        have htri : (iterCesaroDm f (p + 1) (N1 + d') + iterCesaroDm f p (N1 + d') - iterCesaroDm f (p + 1) N1).natAbs ≤
            (iterCesaroDm f (p + 1) (N1 + d') - iterCesaroDm f (p + 1) N1).natAbs + (iterCesaroDm f p (N1 + d')).natAbs := by omega
        have ih' : (2 * k) * (iterCesaroDm f (p + 1) (N1 + d') - iterCesaroDm f (p + 1) N1).natAbs ≤ d' * ((N1 + d' + 1) ^ (p + 1)) :=
          Nat.le_trans ih (Nat.mul_le_mul_left d' (Nat.pow_le_pow_left (by omega) (p + 1)))
        have hst : (2 * k) * (iterCesaroDm f p (N1 + d')).natAbs ≤ (N1 + d' + 1) ^ (p + 1) :=
          Nat.le_trans (hN1 (N1 + d') (by omega)) (Nat.pow_le_pow_left (by omega) (p + 1))
        have hsum := Nat.le_trans (Nat.mul_le_mul_left (2 * k) htri) (by rw [Nat.mul_add]; exact Nat.add_le_add ih' hst)
        rwa [← Nat.succ_mul d' ((N1 + d' + 1) ^ (p + 1))] at hsum
    let C0 := (2 * k) * (iterCesaroDm f (p + 1) N1).natAbs + N1 + 1
    refine ⟨C0, fun N hN => ?_⟩
    have hN_pos : 1 ≤ N := by dsimp only [C0] at hN; omega
    have hN1_le : N1 ≤ N := by dsimp only [C0] at hN; omega
    have htri : (iterCesaroDm f (p + 1) N).natAbs ≤
        (iterCesaroDm f (p + 1) N - iterCesaroDm f (p + 1) N1).natAbs + (iterCesaroDm f (p + 1) N1).natAbs := by omega
    have hp1 : (2 * k) * (iterCesaroDm f (p + 1) N - iterCesaroDm f (p + 1) N1).natAbs ≤ N ^ (p + 2) := by
      have hi := hinc (N - N1); rw [show N1 + (N - N1) = N by omega] at hi
      have hd_le : (N - N1) * (N ^ (p + 1)) ≤ N ^ (p + 2) := by
        rw [Nat.pow_succ N (p + 1), Nat.mul_comm (N ^ (p + 1)) N]; exact Nat.mul_le_mul_right _ (Nat.sub_le N N1)
      exact Nat.le_trans hi hd_le
    have hp2' : (2 * k) * (iterCesaroDm f (p + 1) N1).natAbs ≤ N ^ (p + 2) := by
      have hc_le : (2 * k) * (iterCesaroDm f (p + 1) N1).natAbs ≤ N := by dsimp only [C0] at hN; omega
      have hN_pow : N ≤ N ^ (p + 2) := by
        rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.le_mul_of_pos_right N (Nat.pow_pos hN_pos)
      exact Nat.le_trans hc_le hN_pow
    have h2N : 2 * (k * (iterCesaroDm f (p + 1) N).natAbs) ≤ 2 * (N ^ (p + 2)) := by
      have hm := Nat.le_trans (Nat.mul_le_mul_left (2 * k) htri) (by rw [Nat.mul_add]; exact Nat.add_le_add hp1 hp2')
      rw [Nat.mul_assoc 2 k _] at hm; rw [Nat.two_mul (N ^ (p + 2))]; exact hm
    exact Nat.le_of_mul_le_mul_left h2N (by decide)
  · let Q := 2 * k * (2 ^ p)
    have hQ2 : 2 ≤ Q := by
      have hp0 : 1 ≤ 2 ^ p := Nat.pow_pos (by decide)
      have h1 : 2 * 1 ≤ (2 * k) * (2 ^ p) := Nat.mul_le_mul (by omega) hp0
      dsimp only [Q]; omega
    let F := 2 * (2 ^ (p + 2)) * (2 * Q)
    have hF_pos : 0 < F := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (by omega)
    let Kc := F * (2 * k)
    obtain ⟨Nc, hNc⟩ := hhi Kc (Nat.mul_pos hF_pos (by omega))
    refine ⟨max (2 * Q) Nc, fun N hN => ?_⟩
    have hN_2Q : 2 * Q ≤ N := Nat.le_trans (Nat.le_max_left _ _) hN
    have hN_Nc : Nc ≤ N := Nat.le_trans (Nat.le_max_right _ _) hN
    let H := N / Q
    have hQH_le : Q * H ≤ N := Nat.mul_div_le N Q
    have hH1 : 1 ≤ H := by
      apply Classical.byContradiction; intro h0
      have hH0 : H = 0 := by have := Nat.zero_le H; omega
      have hd := Nat.div_add_mod N Q; have hm := Nat.mod_lt N (show 0 < Q by omega)
      dsimp only [H] at hH0; rw [hH0, Nat.mul_zero, Nat.zero_add] at hd; omega
    have hN_le_2QH : N ≤ (2 * Q) * H := by
      have hd := Nat.div_add_mod N Q; have hm := Nat.mod_lt N (show 0 < Q by omega)
      have hlt : N ≤ Q * (H + 1) := by dsimp only [H]; rw [Nat.mul_add, Nat.mul_one]; omega
      have hH2 : H + 1 ≤ 2 * H := by omega
      calc N ≤ Q * (H + 1) := hlt
        _ ≤ Q * (2 * H) := Nat.mul_le_mul_left Q hH2
        _ = (2 * Q) * H := by rw [← Nat.mul_assoc, Nat.mul_comm Q 2]
    have hH_le_N : H ≤ N := Nat.le_trans (Nat.le_mul_of_pos_left H (by omega : 0 < Q)) hQH_le
    have hNH_2N : N + H ≤ 2 * N := by omega
    have hw := iterCesaroDm_window_approx f p N H
    have habs_H : H * (iterCesaroDm f p N).natAbs ≤
        ((iterCesaroDm f (p + 1) (N + H)).natAbs + (iterCesaroDm f (p + 1) N).natAbs) + (H * H) * ((N + H) ^ p) := by
      have hcast : ((H : Int) * iterCesaroDm f p N).natAbs = H * (iterCesaroDm f p N).natAbs := by
        rw [Int.natAbs_mul]; rfl
      rw [← hcast]; omega
    -- Term 1: `2 * k * (|C_{p+1}(N + H)| + |C_{p+1}(N)|) <= H * N ^ (p + 1)`:
    have hterm1 : (2 * k) * ((iterCesaroDm f (p + 1) (N + H)).natAbs + (iterCesaroDm f (p + 1) N).natAbs) ≤ H * (N ^ (p + 1)) := by
      have hc1 : Kc * (iterCesaroDm f (p + 1) (N + H)).natAbs ≤ (2 ^ (p + 2)) * (N ^ (p + 2)) := by
        have h0 := hNc (N + H) (by omega)
        have hp_nh : (N + H) ^ (p + 2) ≤ (2 ^ (p + 2)) * (N ^ (p + 2)) := by
          rw [← mul_pow_dm 2 N (p + 2)]; exact Nat.pow_le_pow_left hNH_2N (p + 2)
        exact Nat.le_trans h0 hp_nh
      have hc2 : Kc * (iterCesaroDm f (p + 1) N).natAbs ≤ (2 ^ (p + 2)) * (N ^ (p + 2)) :=
        Nat.le_trans (hNc N hN_Nc) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
      have hsum_c : F * ((2 * k) * ((iterCesaroDm f (p + 1) (N + H)).natAbs + (iterCesaroDm f (p + 1) N).natAbs)) ≤ F * (H * (N ^ (p + 1))) := by
        have hl : F * ((2 * k) * ((iterCesaroDm f (p + 1) (N + H)).natAbs + (iterCesaroDm f (p + 1) N).natAbs)) =
            Kc * (iterCesaroDm f (p + 1) (N + H)).natAbs + Kc * (iterCesaroDm f (p + 1) N).natAbs := by
          dsimp only [Kc]; rw [← Nat.mul_assoc F (2 * k) _, Nat.mul_add]
        have hr : (2 ^ (p + 2)) * (N ^ (p + 2)) + (2 ^ (p + 2)) * (N ^ (p + 2)) ≤ F * (H * (N ^ (p + 1))) := by
          rw [← Nat.two_mul ((2 ^ (p + 2)) * (N ^ (p + 2))), ← Nat.mul_assoc 2 (2 ^ (p + 2)) (N ^ (p + 2))]
          have hN_pow : N ^ (p + 2) ≤ ((2 * Q) * H) * (N ^ (p + 1)) := by
            rw [Nat.pow_succ N (p + 1), Nat.mul_comm (N ^ (p + 1)) N]; exact Nat.mul_le_mul_right _ hN_le_2QH
          calc (2 * (2 ^ (p + 2))) * (N ^ (p + 2))
              ≤ (2 * (2 ^ (p + 2))) * (((2 * Q) * H) * (N ^ (p + 1))) := Nat.mul_le_mul_left _ hN_pow
            _ = F * (H * (N ^ (p + 1))) := by dsimp only [F]; rw [← Nat.mul_assoc (2 * (2 ^ (p + 2))) ((2 * Q) * H) _, ← Nat.mul_assoc (2 * (2 ^ (p + 2))) (2 * Q) H, Nat.mul_assoc F H _]
        rw [hl]; exact Nat.le_trans (Nat.add_le_add hc1 hc2) hr
      exact Nat.le_of_mul_le_mul_left hsum_c hF_pos
    -- Term 2: `2 * k * ((H * H) * (N + H) ^ p) <= H * N ^ (p + 1)`:
    have hterm2 : (2 * k) * ((H * H) * ((N + H) ^ p)) ≤ H * (N ^ (p + 1)) := by
      have hp_nh : (N + H) ^ p ≤ (2 ^ p) * (N ^ p) := by
        rw [← mul_pow_dm 2 N p]; exact Nat.pow_le_pow_left hNH_2N p
      calc (2 * k) * ((H * H) * ((N + H) ^ p))
          ≤ (2 * k) * ((H * H) * ((2 ^ p) * (N ^ p))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp_nh)
        _ = H * ((Q * H) * (N ^ p)) := by
            dsimp only [Q]
            calc (2 * k) * ((H * H) * ((2 ^ p) * (N ^ p)))
                = (2 * k) * (H * (H * ((2 ^ p) * (N ^ p)))) := by rw [Nat.mul_assoc H H _]
              _ = H * ((2 * k) * (H * ((2 ^ p) * (N ^ p)))) := by rw [← Nat.mul_assoc (2 * k) H _, Nat.mul_comm (2 * k) H, Nat.mul_assoc]
              _ = H * (((2 * k * (2 ^ p)) * H) * (N ^ p)) := by
                  congr 1; rw [← Nat.mul_assoc H (2 ^ p) _, Nat.mul_comm H (2 ^ p), ← Nat.mul_assoc (2 * k) ((2 ^ p) * H) _, ← Nat.mul_assoc (2 * k) (2 ^ p) H]
        _ ≤ H * (N * (N ^ p)) := Nat.mul_le_mul_left H (Nat.mul_le_mul_right _ hQH_le)
        _ = H * (N ^ (p + 1)) := by rw [Nat.mul_comm N (N ^ p), ← Nat.pow_succ]
    -- Combine Term 1 + Term 2 and cancel `2 * H > 0`:
    have hcomb_2H : (2 * H) * (k * (iterCesaroDm f p N).natAbs) ≤ (2 * H) * (N ^ (p + 1)) := by
      have hm := Nat.le_trans (Nat.mul_le_mul_left (2 * k) habs_H) (by rw [Nat.mul_add]; exact Nat.add_le_add hterm1 hterm2)
      have hl : (2 * k) * (H * (iterCesaroDm f p N).natAbs) = (2 * H) * (k * (iterCesaroDm f p N).natAbs) := by
        calc (2 * k) * (H * (iterCesaroDm f p N).natAbs)
            = 2 * (k * (H * (iterCesaroDm f p N).natAbs)) := Nat.mul_assoc 2 k _
          _ = 2 * (H * (k * (iterCesaroDm f p N).natAbs)) := by congr 1; rw [← Nat.mul_assoc k H _, Nat.mul_comm k H, Nat.mul_assoc]
          _ = (2 * H) * (k * (iterCesaroDm f p N).natAbs) := (Nat.mul_assoc 2 H _).symm
      have hr : H * (N ^ (p + 1)) + H * (N ^ (p + 1)) = (2 * H) * (N ^ (p + 1)) := by
        rw [← Nat.add_mul, ← Nat.two_mul H]
      rwa [hl, hr] at hm
    exact Nat.le_of_mul_le_mul_left hcomb_2H (by omega)

/-- Complete all-order Hardy-Littlewood `(C, p)` Tauberian hierarchy (`problem2_all_order_iterated_cesaro_equivalence`):
for every Cesaro order `p : Nat`, `Problem2` holds if and only if the `p`-fold iterated Cesaro
discrepancy `iterCesaroDm center p N` is `o(N^(p + 1))`. -/
theorem problem2_all_order_iterated_cesaro_equivalence (p : Nat) :
    Problem2 ↔ forall k : Nat, 0 < k -> exists N0 : Nat, forall N : Nat, N0 ≤ N ->
      k * (iterCesaroDm center p N).natAbs ≤ N ^ (p + 1) := by
  induction p with
  | zero =>
    unfold Problem2 iterCesaroDm
    simp only [← centerDiscDm_eq_prize, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; rfl
  | succ p' ih => exact ih.trans (iterCesaroDm_level_iff center p')

/-! ### 4. Multiplicative Rule 30 Spin-OR Factorizations & Zero-Remainder Parity Equivalence (Headline 5) -/

def spinCellDm (t : Nat) (i : Int) : Int := spinValDm (cell t i)

def orSpinDm (t : Nat) (i : Int) : Int := spinValDm (cell t i || cell t (i + 1))

theorem rule_spin_or_factor_dm (a b c : Bool) :
    spinValDm (rule a b c) = - spinValDm a * spinValDm (b || c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem spinCellDm_one_and_two_step (t : Nat) (i : Int) :
    spinCellDm (t + 1) i = - spinCellDm t (i - 1) * orSpinDm t i ∧
    spinCellDm (t + 2) i = spinCellDm t (i - 2) * orSpinDm t (i - 1) * orSpinDm (t + 1) i := by
  have h1 : forall (s : Nat) (j : Int), spinCellDm (s + 1) j = - spinCellDm s (j - 1) * orSpinDm s j := by
    intro s j; unfold spinCellDm orSpinDm
    have hc : cell (s + 1) j = rule (cell s (j - 1)) (cell s j) (cell s (j + 1)) := rfl
    rw [hc]; exact rule_spin_or_factor_dm _ _ _
  refine ⟨h1 t i, ?_⟩
  rw [show t + 2 = (t + 1) + 1 by rfl, h1 (t + 1) i, h1 t (i - 1), show i - 1 - 1 = i - 2 by omega]
  have hneg : forall (A B : Int), - (- A * B) = A * B := by intro A B; rw [Int.neg_mul, Int.neg_neg]
  rw [hneg]

def evenCenterSumDm : Nat -> Int
  | 0 => 0
  | m + 1 => evenCenterSumDm m + spinCellDm (2 * m) 0

def westOrCorrDm : Nat -> Int
  | 0 => 0
  | m + 1 => westOrCorrDm m + spinCellDm (2 * m) (-1) * orSpinDm (2 * m) 0

theorem centerDiscDm_two_mul_exact : forall M : Nat,
    centerDiscDm (2 * M) = evenCenterSumDm M - westOrCorrDm M
  | 0 => rfl
  | M + 1 => by
    rw [Nat.mul_succ 2 M]; unfold centerDiscDm at *
    dsimp only [traceDiscDm, evenCenterSumDm, westOrCorrDm]
    have ih := centerDiscDm_two_mul_exact M; unfold centerDiscDm at ih
    have hodd : spinValDm (center (2 * M + 1)) = - spinCellDm (2 * M) (-1) * orSpinDm (2 * M) 0 := by
      have h := (spinCellDm_one_and_two_step (2 * M) 0).1
      unfold spinCellDm at h; unfold center; exact h
    have heven : spinValDm (center (2 * M)) = spinCellDm (2 * M) 0 := rfl
    rw [ih, heven, hodd, Int.neg_mul]; omega

/-- Exact 1-step and 2-step 5-column Rule 30 multiplicative spin-OR factorizations, zero-remainder
even-horizon parity identity, and `Problem2` equivalence coupling even-step center bias to the
western column `-1` / `[0, 1]`-OR correlation (`rule30_spin_or_factorization_and_parity_equivalences`). -/
theorem rule30_spin_or_factorization_and_parity_equivalences :
    (forall (t : Nat) (i : Int),
      spinCellDm (t + 1) i = - spinCellDm t (i - 1) * orSpinDm t i ∧
      spinCellDm (t + 2) i = spinCellDm t (i - 2) * orSpinDm t (i - 1) * orSpinDm (t + 1) i) ∧
    (forall M : Nat, centerDiscDm (2 * M) = evenCenterSumDm M - westOrCorrDm M) ∧
    (Problem2 ↔ forall k : Nat, 0 < k -> exists M0 : Nat, forall M : Nat, M0 ≤ M ->
      k * (evenCenterSumDm M - westOrCorrDm M).natAbs ≤ M) := by
  have hp2_iff : Problem2 ↔ forall k : Nat, 0 < k -> exists N0 : Nat, forall n : Nat, N0 ≤ n -> k * (centerDiscDm n).natAbs ≤ n := by
    unfold Problem2; simp only [centerDiscDm_eq_prize]
  refine ⟨spinCellDm_one_and_two_step, centerDiscDm_two_mul_exact, ?_⟩
  rw [hp2_iff]
  refine Iff.intro (fun hp2 k hk => ?_) (fun hpar k hk => ?_)
  · obtain ⟨N0, hN0⟩ := hp2 (2 * k) (by omega)
    refine ⟨N0, fun M hM => ?_⟩
    have h2M := hN0 (2 * M) (by omega)
    rw [centerDiscDm_two_mul_exact M, Nat.mul_assoc 2 k _] at h2M
    exact Nat.le_of_mul_le_mul_left h2M (by decide)
  · obtain ⟨M0, hM0⟩ := hpar (2 * k) (by omega)
    refine ⟨2 * M0 + 2 * k + 2, fun n hn => ?_⟩
    let M := n / 2
    have hM_ge : M0 ≤ M := by
      have hd := Nat.div_add_mod n 2; have hm := Nat.mod_lt n (by decide : 0 < 2)
      have _ := Nat.zero_le M; dsimp only [M] at *; omega
    have hparM := hM0 M hM_ge
    rw [← centerDiscDm_two_mul_exact M] at hparM
    have h2M_le : 2 * M ≤ n := Nat.mul_div_le n 2
    have hrem1 : n - 2 * M ≤ 1 := by
      have hd := Nat.div_add_mod n 2; have hm := Nat.mod_lt n (by decide : 0 < 2)
      have _ := Nat.zero_le M; dsimp only [M] at *; omega
    have hlip : (centerDiscDm n - centerDiscDm (2 * M)).natAbs ≤ 1 :=
      Nat.le_trans (traceDiscDm_lip_le center h2M_le) hrem1
    have htri : (centerDiscDm n).natAbs ≤ (centerDiscDm (2 * M)).natAbs + (centerDiscDm n - centerDiscDm (2 * M)).natAbs := by omega
    have hm_tri := Nat.le_trans (Nat.mul_le_mul_left (2 * k) htri) (by rw [Nat.mul_add]; exact Nat.add_le_add hparM (Nat.mul_le_mul_left (2 * k) hlip))
    have h2n : 2 * (k * (centerDiscDm n).natAbs) ≤ 2 * n := by
      rw [Nat.mul_assoc 2 k _] at hm_tri; have _ := Nat.zero_le M; omega
    exact Nat.le_of_mul_le_mul_left h2n (by decide)

end Ruliology.CellularAutomata.Rule30DilationAndHigherMoments
