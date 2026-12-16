module

public import Rule30Equivalents.RowlandConjecture

/-!
# Finite cycle tests for Rowland's Conjecture 1

Work from the right edge, with bit zero at the edge. Let P n denote the length
of the seed cycle on n bits. For a finite nonzero row, the highest black
depth (width minus one) increases by two per step.

* `conjecture_iff_count` uses only counts of small states in finite cycles.
  `certify_below` turns the observed count into an explicit range of seeds.
* `conjecture_iff_average` allows exceptional phases of a cycle. The critical
  threshold 5/9 comes from the two possible lifts of a time residue.
* `conjecture_iff_all_blocks` needs only the phase with n trailing ones.
  `persistent_savings` and `short_completions` quantify what failure costs.

These are criteria for Rowland's right-edge conjecture. No implication to
aperiodicity of the center is asserted.
-/

@[expose] public section

namespace Rule30Equivalents.RowlandCompletion
open TFunction TFunctionCycles RowlandConjecture Odometer

def P (n : ℕ) := per Phi ψΦ 1 n

theorem positive (n : ℕ) : 0 < P n := by
  obtain ⟨k,_,e⟩ := per_eq_two_pow Phi ψΦ 1 n
  unfold P
  rw [e]
  exact Nat.pow_pos (by decide)

theorem upper (n : ℕ) : P (n+1) ≤ 2 * P n := by
  unfold P
  rw [per]
  split <;> omega

theorem cycle (n k : ℕ) : orbit 1 k % 2^n = 1 % 2^n ↔ P n ∣ k := by
  rw [orbit_eq_iterate]
  exact Phi_cycle 1 n k

theorem returns (n : ℕ) : orbit 1 (P n) % 2^n = 1 % 2^n :=
  (cycle n _).mpr (dvd_refl _)

theorem black (n t : ℕ) : n ≤ ones (orbit 1 t) ↔ P n ∣ t+1 := by
  change n ≤ iota 1 t ↔ _
  rw [le_iota_iff, ← cycle]
  change _ ↔ Phi (orbit 1 t) % 2^n = 1 % 2^n
  rw [← Phi_two_pow_sub_one_mod n]
  exact ⟨Phi_mod,mod_of_Phi_mod⟩

private theorem grow {x : ℕ} (hx : x ≠ 0) : (Phi x).log2 = x.log2 + 2 := by
  have h : x < 2^(x.log2+1) := Nat.lt_log2_self
  have big := lt_Phi hx
  apply (Nat.log2_eq_iff (by omega : Phi x ≠ 0)).mpr
  constructor
  · apply Nat.ge_two_pow_of_testBit
    have z : x.testBit (x.log2+2) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [testBit_Phi,z]
    have l : low x (x.log2+2) = true := by
      unfold low
      rw [show x.log2+2-2 = x.log2 by omega, Nat.testBit_log2 hx,
        decide_eq_true (show 2 ≤ x.log2+2 by omega)]
      simp
    rw [l]
    rfl
  · have q : 2^(x.log2+2+1) = 2^(x.log2+1)*4 := by
      rw [show x.log2+2+1 = x.log2+1+2 by omega, pow_add]
      rfl
    unfold Phi
    apply Nat.xor_lt_two_pow
    · omega
    apply Nat.or_lt_two_pow <;> omega

theorem top {x : ℕ} (hx : x ≠ 0) (t : ℕ) :
    orbit x t ≠ 0 ∧ (orbit x t).log2 = x.log2 + 2*t := by
  induction t with
  | zero => exact ⟨hx,by simp [orbit]⟩
  | succ t ih =>
    have g := lt_Phi ih.1
    change Phi (orbit x t) ≠ 0 ∧ (Phi (orbit x t)).log2 = _
    exact ⟨by omega,by rw [grow ih.1,ih.2]; omega⟩

/-- The first ordinary completion and its exact top depth. -/
theorem attained (n : ℕ) : n ≤ ones (orbit 1 (P n - 1)) ∧
    (orbit 1 (P n - 1)).log2 = 2*(P n - 1) := by
  have h := positive n
  rw [black, Nat.sub_add_cancel h, (top (x:=1) (by decide) _).2]
  simp

theorem ordinary_bound {x n : ℕ} (hx : IsRow x) (b : n ≤ ones x) :
    2*(P n - 1) ≤ x.log2 := by
  obtain ⟨t,rfl⟩ := hx
  have u := Nat.le_of_dvd (Nat.succ_pos t) ((black n t).mp b)
  rw [(top (x:=1) (by decide) _).2]
  omega

variable {x : ℕ}

private theorem stays (h : InK (bits x)) (t : ℕ) : InK (bits (orbit x t)) := by
  induction t with
  | zero => exact h
  | succ t ih => rw [orbit, ← G_bits]; exact inK_G ih

noncomputable def phase (h : InK (bits x)) (n : ℕ) :=
  Nat.find ((inK_bits_iff x).mp h n)

private theorem phase_eq (h : InK (bits x)) (n : ℕ) :
    orbit 1 (phase h n) % 2^n = x % 2^n :=
  Nat.find_spec ((inK_bits_iff x).mp h n)

private theorem small (h : InK (bits x)) (n : ℕ) : phase h n < P n := by
  have e := (orbit_mod_period (returns n) (phase h n)).symm.trans (phase_eq h n)
  exact Nat.lt_of_le_of_lt (Nat.find_min' ((inK_bits_iff x).mp h n) e)
    (Nat.mod_lt _ (positive n))

private theorem increasing (h : InK (bits x)) {m n : ℕ} (l : m ≤ n) :
    phase h m ≤ phase h n :=
  Nat.find_min' ((inK_bits_iff x).mp h m) (mod_two_pow_of_le l (phase_eq h n))

private theorem cancel {a b n : ℕ} (e : orbit a b % 2^n = orbit 1 b % 2^n) :
    a % 2^n = 1 % 2^n := by
  induction b with
  | zero => exact e
  | succ b ih => exact ih (mod_of_Phi_mod e)

theorem jump (h : InK (bits x)) (n : ℕ) (j : phase h n < phase h (n+1)) :
    phase h n + P n ≤ phase h (n+1) := by
  let s := phase h n
  let t := phase h (n+1)
  have e : orbit 1 t % 2^n = orbit 1 s % 2^n :=
    (mod_two_pow_of_le (by omega : n ≤ n+1) (phase_eq h (n+1))).trans (phase_eq h n).symm
  have v : orbit (orbit 1 (t-s)) s % 2^n = orbit 1 s % 2^n := by
    rw [← orbit_add,Nat.sub_add_cancel (Nat.le_of_lt j)]
    exact e
  have e' := (cycle n _).mp (cancel v)
  have z := Nat.le_of_dvd (Nat.sub_pos_of_lt j) e'
  omega

private theorem large (h : InK (bits x)) (bad : ¬ IsRow x) (B : ℕ) :
    ∃ n, B < phase h n := by
  obtain ⟨m,hm⟩ := exists_bound_lt (orbit 1) (B+1)
  let n := x+m+1
  refine ⟨n,?_⟩
  by_contra! b
  have q := hm _ (Nat.lt_succ_of_le b)
  have v := Nat.lt_two_pow_self (n:=n)
  have y : x < 2^n := by unfold n at *; omega
  have z : orbit 1 (phase h n) < 2^n := by unfold n at *; omega
  have e := phase_eq h n
  rw [Nat.mod_eq_of_lt z,Nat.mod_eq_of_lt y] at e
  exact bad ⟨_,e⟩

private theorem next_jump (h : InK (bits x)) (bad : ¬ IsRow x) (b : ℕ) :
    ∃ n, b ≤ n ∧ phase h n < phase h (n+1) := by
  by_contra! none
  obtain ⟨m,u⟩ := large h bad (phase h b)
  have down (r : ℕ) (l : b ≤ r) : phase h r ≤ phase h b := by
    induction r, l using Nat.le_induction with
    | base => exact le_rfl
    | succ r hr ih => exact (none r hr).trans ih
  rcases Nat.le_total m b with l|l
  · exact (Nat.not_le_of_lt u) (increasing h l)
  · exact (Nat.not_le_of_lt u) (down m l)

theorem finish (h : InK (bits x)) (n : ℕ) :
    ∃ y : ℕ, InK (bits y) ∧ n ≤ ones y ∧
      y.log2 + 2*phase h n = x.log2 + 2*(P n - 1) := by
  let g := P n - 1 - phase h n
  have v := small h n
  have q : phase h n + g = P n - 1 := by unfold g; omega
  refine ⟨orbit x g,stays h g,?_,?_⟩
  · have e := orbit_mod (phase_eq h n) g
    rw [← orbit_add,q] at e
    change n ≤ iota x g
    rw [le_iota_iff,← e]
    exact (le_iota_iff (x:=1) (t:=P n-1) (n:=n)).mp (attained n).1
  · have nz : x ≠ 0 := by intro e; subst x; exact not_inK_bits_zero h
    rw [(top nz g).2]; omega

/-- A single extra orbit forces arbitrarily deep black prefixes with
arbitrarily large savings below the half-width threshold. -/
theorem short_completions (bad : ¬ Conjecture1) (C N : ℕ) :
    ∃ n ≥ N, ∃ y : ℕ, InK (bits y) ∧ n ≤ ones y ∧ y.log2 + C < P n := by
  rw [conjecture1_iff_nat] at bad
  push Not at bad
  obtain ⟨x,h,ex⟩ := bad
  obtain ⟨m,r⟩ := large h ex (x.log2 + C)
  obtain ⟨n,l,v⟩ := next_jump h ex (m+N)
  have q := (Nat.lt_of_lt_of_le r (increasing h (by omega : m ≤ n)))
  have j := jump h n v
  obtain ⟨y,u,b,z⟩ := finish h (n+1)
  have a := upper n
  have i := positive (n+1)
  exact ⟨n+1,by omega,y,u,b,by omega⟩

/-- Even one fixed allowance in this asymptotic lower bound suffices. -/
theorem conjecture_iff_half :
    Conjecture1 ↔ ∃ C N : ℕ, ∀ n ≥ N, ∀ y : ℕ, InK (bits y) →
      n ≤ ones y → P n ≤ y.log2 + C := by
  constructor
  · intro h
    refine ⟨2,0,fun n _ y k b => ?_⟩
    have u := ordinary_bound ((conjecture1_iff_nat.mp h) y k) b
    omega
  · rintro ⟨C,N,u⟩
    by_contra bad
    obtain ⟨n,l,y,k,b,z⟩ := short_completions bad C N
    exact (Nat.not_le_of_lt z) (u n l y k b)

/-- At every sufficiently large scale the deficit from the ordinary
minimum exceeds any prescribed constant if a single additional row exists. -/
theorem persistent_savings (bad : ¬ Conjecture1) (D : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ y : ℕ, InK (bits y) ∧ n ≤ ones y ∧
      y.log2 + D < 2*(P n - 1) := by
  rw [conjecture1_iff_nat] at bad
  push Not at bad
  obtain ⟨x,h,ex⟩ := bad
  obtain ⟨m,r⟩ := large h ex (x.log2 + D)
  refine ⟨m,?_⟩
  intro n l
  have q := increasing h l
  obtain ⟨y,a,b,v⟩ := finish h n
  exact ⟨y,a,b,by omega⟩

/-- Bounded deficit on just an unbounded sequence of scales is enough. -/
theorem conjecture_iff_subsequence :
    Conjecture1 ↔ ∃ D : ℕ, ∀ N : ℕ, ∃ n ≥ N, ∀ y : ℕ, InK (bits y) →
      n ≤ ones y → 2*(P n - 1) ≤ y.log2 + D := by
  constructor
  · intro h
    exact ⟨0,fun n => ⟨n,le_rfl,fun y a b => ordinary_bound
      (conjecture1_iff_nat.mp h y a) b⟩⟩
  · rintro ⟨D,u⟩
    by_contra bad
    obtain ⟨N,w⟩ := persistent_savings bad D
    obtain ⟨n,l,v⟩ := u N
    obtain ⟨y,k,b,z⟩ := w n l
    exact (Nat.not_le_of_lt z) (v y k b)

/-- A finite precision works simultaneously for all smaller candidates that are outside K. -/
private theorem separate : ∀ B : ℕ, ∃ L : ℕ, ∀ y < B,
    (∃ t, orbit 1 t % 2^L = y % 2^L) → InK (bits y)
  | 0 => ⟨0,by intro y h; omega⟩
  | B+1 => by
    obtain ⟨l,a⟩ := separate B
    have u : ∃ k : ℕ, (∃ t, orbit 1 t % 2^k = B % 2^k) → InK (bits B) := by
      by_cases h : InK (bits B)
      · exact ⟨0,fun _ => h⟩
      rw [inK_bits_iff] at h
      push Not at h
      obtain ⟨k,v⟩ := h
      exact ⟨k,by rintro ⟨t,e⟩; exact False.elim (v t e)⟩
    obtain ⟨k,v⟩ := u
    refine ⟨l+k,?_⟩
    rintro y hy ⟨t,e⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hy with lt|rfl
    · exact a y lt ⟨t,mod_two_pow_of_le (by omega) e⟩
    · exact v ⟨t,mod_two_pow_of_le (by omega) e⟩

/-- A finite check on one phase of the singleton cycle. The block from
P n - C through L-1 must contain a black bit in every matching row. -/
def Block (C n L : ℕ) : Prop :=
  n ≤ L ∧ P n - C < L ∧
  ∀ t < P L, P n ∣ t+1 → 2^(P n-C) ≤ orbit 1 t % 2^L

private theorem block_iff (C n : ℕ) : (∃ L, Block C n L) ↔
    ∀ y : ℕ, InK (bits y) → n ≤ ones y → P n ≤ y.log2 + C := by
  have nz (y : ℕ) (a : InK (bits y)) : y ≠ 0 := by
    intro e; subst y; exact not_inK_bits_zero a
  have bit (y : ℕ) (a : InK (bits y)) : 2^(P n-C) ≤ y ↔ P n ≤ y.log2+C := by
    have q := (Nat.log2_eq_iff (nz y a)).mp (rfl : y.log2 = y.log2)
    constructor
    · intro u
      have b := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (lt_of_le_of_lt u q.2)
      omega
    · intro u
      exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) q.1
  constructor
  · rintro ⟨L,l,_,b⟩ y a hy
    let t := phase a L
    have e : orbit 1 t % 2^L = y % 2^L := phase_eq a L
    have m : n ≤ ones (orbit 1 t) := by
      change n ≤ iota 1 t
      rw [le_iota_iff,mod_two_pow_of_le l e]
      exact (le_iota_iff (x:=y) (t:=0) (n:=n)).mp hy
    have v := b t (small a L) ((black n t).mp m)
    rw [e] at v
    exact (bit y a).mp (le_trans v (Nat.mod_le _ _))
  · intro h
    obtain ⟨k,u⟩ := separate (2^(P n-C))
    let L := n+k+P n+1
    have ln : n ≤ L := by unfold L; omega
    refine ⟨L,ln,by unfold L; omega,?_⟩
    intro t _ d
    let y := orbit 1 t % 2^L
    by_contra! v
    have e : orbit 1 t % 2^L = y % 2^L := (Nat.mod_mod _ _).symm
    have a : InK (bits y) := u y v ⟨t,mod_two_pow_of_le (by unfold L; omega) e⟩
    have z : n ≤ ones y := by
      change n ≤ iota y 0
      rw [le_iota_iff]
      change y % 2^n = _
      rw [← mod_two_pow_of_le ln e]
      exact (le_iota_iff (x:=1) (t:=t) (n:=n)).mp ((black n t).mpr d)
    exact (Nat.not_le_of_lt v) ((bit y a).mpr (h y a z))

/-- No orbit-closure predicate or quantification over arbitrary seeds on
the right. Each proposed pair (n,L) is tested over just one finite cycle. -/
theorem conjecture_iff_blocks :
    Conjecture1 ↔ ∃ C N : ℕ, ∀ n ≥ N, ∃ L, Block C n L := by
  simp only [block_iff,conjecture_iff_half]

/-- The fixed allowance 2 works at all scales if any allowance works eventually. -/
theorem conjecture_iff_all_blocks :
    Conjecture1 ↔ ∀ n : ℕ, ∃ L, Block 2 n L := by
  constructor
  · intro h n
    apply (block_iff 2 n).mpr
    intro y a b
    have q := ordinary_bound (conjecture1_iff_nat.mp h y a) b
    omega
  · intro h
    exact conjecture_iff_blocks.mpr ⟨2,0,fun n _ => h n⟩

/-! ## Counting small states of one finite cycle -/

/-- Distinct states of the L-bit cycle with highest bit 2j or 2j+1.
We only use full bands, i.e. 2j+2 ≤ L. -/
def band (L j : ℕ) : Finset ℕ :=
  ((Finset.range (P L)).image fun t => orbit 1 t % 2^L).filter
    fun y => y ≠ 0 ∧ y.log2 / 2 = j

private theorem mem_band {L j y : ℕ} (l : 2*j+2 ≤ L) :
    y ∈ band L j ↔ y ≠ 0 ∧ y.log2 / 2 = j ∧ ∃ t, orbit 1 t % 2^L = y % 2^L := by
  simp only [band,Finset.mem_filter,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨⟨t,_,rfl⟩,a,b⟩
    exact ⟨a,b,t,(Nat.mod_mod _ _).symm⟩
  · rintro ⟨a,b,t,e⟩
    have sm : y < 2^L := Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.mod_eq_of_lt sm,orbit_mod_period (returns L)] at e
    exact ⟨⟨t % P L,Nat.mod_lt _ (positive _),e⟩,a,b⟩

private theorem seed_mem {L j : ℕ} (l : 2*j+2 ≤ L) : orbit 1 j ∈ band L j := by
  have a := top (x:=1) (by decide) j
  exact (mem_band l).mpr ⟨a.1,by rw [a.2]; simp, j,rfl⟩

theorem band_antitone {L M j : ℕ} (l : 2*j+2 ≤ L) (lm : L ≤ M) :
    band M j ⊆ band L j := by
  intro y hy
  obtain ⟨a,b,t,e⟩ := (mem_band (l.trans lm)).mp hy
  exact (mem_band l).mpr ⟨a,b,t,mod_two_pow_of_le lm e⟩

/-- No loss moving one band up at fixed precision. -/
theorem band_step {L j : ℕ} (l : 2*(j+1)+2 ≤ L) :
    (band L j).card ≤ (band L (j+1)).card := by
  apply Finset.card_le_card_of_injOn Phi _ (fun _ _ _ _ e => Phi_injective e)
  intro y hy
  obtain ⟨a,b,t,e⟩ := (mem_band (by omega : 2*j+2 ≤ L)).mp hy
  have z := lt_Phi a
  exact (mem_band l).mpr ⟨by omega,by rw [grow a]; omega,t+1,Phi_mod e⟩

theorem band_mono {L j k : ℕ} (h : j ≤ k) (l : 2*k+2 ≤ L) :
    (band L j).card ≤ (band L k).card := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (band_step l)

/-- For fixed j, sufficiently high precision removes all spurious states. -/
theorem band_exact (j : ℕ) : ∃ N, ∀ L ≥ N, ∀ y, y ∈ band L j ↔
    y ≠ 0 ∧ y.log2 / 2 = j ∧ InK (bits y) := by
  obtain ⟨k,u⟩ := separate (2^(2*j+2))
  refine ⟨k+2*j+2,fun L l y => ?_⟩
  rw [mem_band (by omega : 2*j+2 ≤ L)]
  constructor
  · rintro ⟨a,b,t,e⟩
    have sm : y < 2^(2*j+2) := Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (by omega))
    exact ⟨a,b,u y sm ⟨t,mod_two_pow_of_le (by omega) e⟩⟩
  · exact fun ⟨a,b,h⟩ => ⟨a,b,(inK_bits_iff y).mp h L⟩

private theorem ordinary_one (h : Conjecture1) (j : ℕ) :
    ∃ L, 2*j+2 ≤ L ∧ (band L j).card ≤ 1 := by
  obtain ⟨N,v⟩ := band_exact j
  let L := N + 2*j + 2
  have only (y : ℕ) (a : y ∈ band L j) : y = orbit 1 j := by
    obtain ⟨_,b,c⟩ := (v L (by unfold L; omega) y).mp a
    obtain ⟨t,rfl⟩ := conjecture1_iff_nat.mp h y c
    rw [(top (x:=1) (by decide) _).2] at b
    simp at b
    rw [b]
  exact ⟨L,by unfold L; omega,Finset.card_le_one_iff.mpr fun ha hb =>
    (only _ ha).trans (only _ hb).symm⟩

/-- Number of distinct nonzero cycle states below 2^(2B), grouped in pairs of depths. -/
def count (L B : ℕ) : ℕ := ∑ j ∈ Finset.range B, (band L j).card

private theorem one_le {L j : ℕ} (l : 2*j+2 ≤ L) : 1 ≤ (band L j).card :=
  Finset.card_pos.mpr ⟨_,seed_mem l⟩

theorem count_gap {B L : ℕ} (l : 2*B ≤ L) (h : InK (bits x)) (bad : ¬ IsRow x) :
    2*B ≤ count L B + x.log2 / 2 := by
  let j := x.log2 / 2
  have two (i : ℕ) (lo : j ≤ i) (hi : i < B) : 2 ≤ (band L i).card := by
    have z : 2*j+2 ≤ L := by omega
    apply le_trans _ (band_mono lo (by omega : 2*i+2 ≤ L))
    by_contra! a
    have y : x ∈ band L j := (mem_band z).mpr
      ⟨fun e => not_inK_bits_zero (e ▸ h),rfl,(inK_bits_iff x).mp h L⟩
    exact bad ⟨j, Finset.card_le_one_iff.mp (by omega : (band L j).card ≤ 1) (seed_mem z) y⟩
  have low : B ≤ count L B := by
    simpa [count] using Finset.sum_le_sum (s:=Finset.range B)
      (f:=fun _ => (1:ℕ)) (g:=fun i => (band L i).card)
      (fun i hi => one_le (by rw [Finset.mem_range] at hi; omega))
  by_cases b : B ≤ j
  · omega
  have t : (∑ i ∈ Finset.range (B-j), 2) ≤
      ∑ i ∈ Finset.range (B-j), (band L (j+i)).card := by
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_range] at hi
    exact two _ (by omega) (by omega)
  have a : j ≤ ∑ i ∈ Finset.range j, (band L i).card := by
    simpa using Finset.sum_le_sum (s:=Finset.range j)
      (f:=fun _ => (1:ℕ)) (g:=fun i => (band L i).card)
      (fun i hi => one_le (by rw [Finset.mem_range] at hi; omega))
  simp at t
  unfold count
  rw [show B = j+(B-j) by omega,Finset.sum_range_add]
  omega

/-- The observed deficit below 2B gives a certified width, even with spurious states. -/
theorem certify_below {B L : ℕ} (l : 2*B ≤ L)
    (sm : x < 2^(2*(2*B - count L B))) (h : InK (bits x)) : IsRow x := by
  by_contra bad
  have nz : x ≠ 0 := by intro e; subst x; exact not_inK_bits_zero h
  have w := ((Nat.log2_eq_iff nz).mp (rfl : x.log2 = x.log2)).1
  have q := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (w.trans_lt sm)
  have v := count_gap l h bad
  omega

/-- One singleton band, arbitrarily far out, is enough. Equivalently the
deficit of the count from twice the number of bands can be arbitrarily large. -/
theorem conjecture_iff_count : Conjecture1 ↔
    ∀ D : ℕ, ∃ B L : ℕ, 2*B ≤ L ∧ count L B + D < 2*B := by
  constructor
  · intro h D
    obtain ⟨L,l,one⟩ := ordinary_one h D
    refine ⟨D+1,L,by omega,?_⟩
    have a : count L (D+1) ≤ D+1 := by
      simpa [count] using Finset.sum_le_sum (s:=Finset.range (D+1))
        (f:=fun i => (band L i).card) (g:=fun _ => (1:ℕ))
        (fun i hi => (band_mono (by rw [Finset.mem_range] at hi; omega : i ≤ D) l).trans one)
    omega
  · intro h
    apply conjecture1_iff_nat.mpr
    intro y a
    by_contra bad
    obtain ⟨B,L,l,c⟩ := h (y.log2/2)
    exact (Nat.not_le_of_lt c) (count_gap l a bad)

theorem conjecture_iff_bands : Conjecture1 ↔
    ∀ b : ℕ, ∃ j ≥ b, ∃ L, 2*j+2 ≤ L ∧ (band L j).card = 1 := by
  constructor
  · intro h b
    obtain ⟨L,l,v⟩ := ordinary_one h b
    exact ⟨b,le_rfl,L,l,le_antisymm v (one_le l)⟩
  · intro h
    apply conjecture1_iff_nat.mpr
    intro y a
    obtain ⟨j,lo,L,l,one⟩ := h (y.log2/2)
    have z : 2*(y.log2/2)+2 ≤ L := by omega
    have c := band_mono lo l
    have u : y ∈ band L (y.log2/2) := (mem_band z).mpr
      ⟨fun e => not_inK_bits_zero (e ▸ a),rfl,(inK_bits_iff y).mp a L⟩
    exact ⟨_,Finset.card_le_one_iff.mp (c.trans one.le) (seed_mem z) u⟩

/-! ## Balanced time residues -/

theorem period_step (n : ℕ) : P (n+1) = P n ∨ P (n+1) = 2 * P n := by
  unfold P
  rw [per]
  split <;> omega

theorem period_mono {m n : ℕ} (l : m ≤ n) : P m ≤ P n := by
  induction n, l using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => have := period_step n; omega

private theorem residue {s t n : ℕ} (a : s < P n)
    (e : orbit 1 t % 2^n = orbit 1 s % 2^n) : t % P n = s := by
  rw [orbit_mod_period (returns n) t] at e
  have unique (i j : ℕ) (l : i < j) (v : j < P n)
      (u : orbit 1 j % 2^n = orbit 1 i % 2^n) : False := by
    have r : orbit (orbit 1 (j-i)) i % 2^n = orbit 1 i % 2^n := by
      rw [← orbit_add,Nat.sub_add_cancel l.le]
      exact u
    have z := Nat.le_of_dvd (Nat.sub_pos_of_lt l) ((cycle n _).mp (cancel r))
    omega
  rcases Nat.lt_trichotomy (t % P n) s with v|v|v
  · exact (unique _ _ v a e.symm).elim
  · exact v
  · exact (unique _ _ v (Nat.mod_lt _ (positive n)) e).elim

theorem phase_step (h : InK (bits x)) (n : ℕ) :
    phase h (n+1) = phase h n ∨
      P (n+1) = 2 * P n ∧ phase h (n+1) = phase h n + P n := by
  have a := small h n
  have b := small h (n+1)
  have l := period_step n
  have e := residue a ((mod_two_pow_of_le (Nat.le_succ n) (phase_eq h (n+1))).trans
    (phase_eq h n).symm)
  by_cases q : phase h (n+1) < P n
  · rw [Nat.mod_eq_of_lt q] at e
    exact .inl e
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at e
  omega

/-- A finite point cannot stay in the upper third. Otherwise its distance
in time from the next return is eventually constant, giving a finite
positive iterate equal to 1. -/
private theorem leave_high (h : InK (bits x)) (N : ℕ) :
    ∃ n ≥ N, 3*phase h n ≤ 2*P n := by
  by_contra! high
  let g := P N - phase h N
  have a := small h N
  have gp : 0 < g := by unfold g; omega
  have eq (n : ℕ) (l : N ≤ n) : phase h n + g = P n := by
    induction n, l using Nat.le_induction with
    | base => unfold g; omega
    | succ n l ih =>
      have v := high (n+1) (by omega)
      have e := period_step n
      have b := phase_step h n
      omega
  let m := N + orbit x g + 2
  have u := orbit_mod (phase_eq h m) g
  rw [← orbit_add,eq m (by unfold m; omega),returns] at u
  have z := Nat.lt_two_pow_self (n:=m)
  rw [Nat.mod_eq_of_lt (by unfold m at *; omega : 1 < 2^m),
    Nat.mod_eq_of_lt (by unfold m at *; omega : orbit x g < 2^m)] at u
  have nz : x ≠ 0 := by intro e; subst x; exact not_inK_bits_zero h
  have w := (top nz g).2
  rw [← u] at w
  simp at w
  omega

/-- Every extra finite row visits the middle third infinitely often. -/
theorem balanced (h : InK (bits x)) (bad : ¬ IsRow x) (N : ℕ) :
    ∃ n ≥ N, P n ≤ 3*phase h n ∧ 3*phase h n ≤ 2*P n := by
  obtain ⟨m,l,u⟩ := leave_high h N
  by_cases a : P m ≤ 3*phase h m
  · exact ⟨m,l,a,u⟩
  obtain ⟨k,v,j⟩ := next_jump h bad m
  let p := fun i => m ≤ i ∧ phase h i < phase h (i+1)
  have ex : ∃ i, p i := ⟨k,v,j⟩
  let i := Nat.find ex
  have b : m ≤ i ∧ phase h i < phase h (i+1) := Nat.find_spec ex
  have c (r : ℕ) (lo : m ≤ r) (hi : r ≤ i) : phase h r = phase h m := by
    induction r, lo using Nat.le_induction with
    | base => rfl
    | succ r lo ih =>
      have d : ¬ p r := Nat.find_min ex (by change r < i; omega)
      exact (le_antisymm (not_lt.mp (fun e => d ⟨lo,e⟩)) (increasing h (Nat.le_succ r))).trans
        (ih (by omega))
  have d := c i b.1 le_rfl
  have e := phase_step h i
  have f := period_mono b.1
  exact ⟨i+1,by omega,by omega,by omega⟩

/-! ## Lower bounds averaged over phases -/

/-- A bound for every phase at level n, checked on the finite L-bit cycle.
For a given a < P n, at least one bit at depth ≥ b a must be black in
every L-bit state of that phase. -/
def Profile (n L : ℕ) (b : ℕ → ℕ) : Prop :=
  n ≤ L ∧ ∀ t < P L, 2 ^ b (t % P n) ≤ orbit 1 t % 2^L

private theorem profile_le {n L : ℕ} {b : ℕ → ℕ} (q : Profile n L b)
    (h : InK (bits x)) {s : ℕ} (a : s < P n) (e : orbit 1 s % 2^n = x % 2^n) :
    b s ≤ x.log2 := by
  have u := q.2 _ (small h L)
  rw [residue a ((mod_two_pow_of_le q.1 (phase_eq h L)).trans e.symm), phase_eq] at u
  have z := u.trans (Nat.mod_le x (2^L))
  have v := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (z.trans_lt (Nat.lt_log2_self (n:=x)))
  omega

theorem full_profile (h : Conjecture1) (n : ℕ) :
    ∃ L, Profile n L (fun a => 2*a) := by
  obtain ⟨k,u⟩ := separate (2^(2*P n))
  let L := k+n
  have l : n ≤ L := by unfold L; omega
  refine ⟨L,l,?_⟩
  intro t _
  by_contra! bad
  let y := orbit 1 t % 2^L
  have a := Nat.mod_lt t (positive n)
  have sm : y < 2^(2*P n) := bad.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have e : orbit 1 t % 2^L = y % 2^L := (Nat.mod_mod _ _).symm
  have r := u y sm ⟨t,mod_two_pow_of_le (by unfold L; omega) e⟩
  obtain ⟨i,hi⟩ := conjecture1_iff_nat.mp h y r
  have v := mod_two_pow_of_le l e
  rw [← hi,orbit_mod_period (returns n) t] at v
  have z := residue a v.symm
  have d := Nat.mod_le i (P n)
  have f := top (x:=1) (by decide) i
  have g := ((Nat.log2_eq_iff f.1).mp f.2).1
  rw [hi] at g
  exact (Nat.not_le_of_lt bad) ((Nat.pow_le_pow_right (by decide) (by omega)).trans g)

private theorem triangular (m : ℕ) :
    (∑ i ∈ Finset.range m, 2*i) + m = m^2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ]; nlinarith

/-- The ordinary rows bound the first s phases. A second finite point
in phase s bounds the remaining P-s phases. -/
theorem profile_bound {n L : ℕ} {b : ℕ → ℕ} (q : Profile n L b) (h : InK (bits x)) :
    (∑ i ∈ Finset.range (P n), b i) + P n ≤
      (phase h n)^2 + (P n - phase h n)^2 + (P n - phase h n)*x.log2 := by
  let s := phase h n
  let d := P n - s
  have e : s + d = P n := Nat.add_sub_of_le (small h n).le
  have a : (∑ i ∈ Finset.range s, b i) ≤ ∑ i ∈ Finset.range s, 2*i := by
    apply Finset.sum_le_sum
    intro i hi
    have l := (Finset.mem_range.mp hi).trans (small h n)
    have z := profile_le q (inK_row i) l rfl
    simpa [(top (x:=1) (by decide) i).2] using z
  have c : (∑ i ∈ Finset.range d, b (s+i)) ≤ ∑ i ∈ Finset.range d, (2*i+x.log2) := by
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_range] at hi
    have v : orbit 1 (s+i) % 2^n = orbit x i % 2^n := by
      rw [orbit_add]; exact orbit_mod (phase_eq h n) i
    have z := profile_le q (stays h i) (by omega : s+i < P n) v
    have nz : x ≠ 0 := by intro r; subst x; exact not_inK_bits_zero h
    rw [(top nz i).2] at z
    omega
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul] at c
  have u := triangular s
  have v := triangular d
  change _ ≤ s^2 + d^2 + d*x.log2
  rw [← e,Finset.sum_range_add]
  omega

private theorem thirds {p s w z : ℕ} (a : p ≤ 3*s) (b : 3*s ≤ 2*p)
    (u : z+p ≤ s^2 + (p-s)^2 + (p-s)*w) : 9*z ≤ 5*p^2 + 9*p*w := by
  have e : p-s+s = p := by omega
  have r : 2*s ≤ 2*p := by omega
  generalize hp : p-s = d at *
  subst p
  have v : (d:ℤ) ≤ 2*s := by omega
  have t : (s:ℤ) ≤ 2*d := by omega
  have g := mul_nonneg (sub_nonneg.mpr v) (sub_nonneg.mpr t)
  zify at u ⊢
  nlinarith [show 0 ≤ (s:ℤ)*w by positivity]

/-- Arbitrarily late scales force a uniform upper bound for every precision
and every certified lower profile at that scale. -/
theorem average_obstruction (bad : ¬ Conjecture1) :
    ∃ W : ℕ, ∀ N : ℕ, ∃ n ≥ N, ∀ L b, Profile n L b →
      9*(∑ i ∈ Finset.range (P n), b i) ≤ 5*(P n)^2 + W*P n := by
  rw [conjecture1_iff_nat] at bad
  push Not at bad
  obtain ⟨y,h,a⟩ := bad
  refine ⟨9*y.log2,fun N => ?_⟩
  obtain ⟨n,l,v,t⟩ := balanced h a N
  refine ⟨n,l,fun L b q => ?_⟩
  rw [show 9*y.log2*P n = 9*P n*y.log2 by ring]
  exact thirds v t (profile_bound q h)

/-- No fixed positive margin above 5/9 is required. A surplus over
5 P²/9 growing faster than any fixed multiple of P suffices, even if
the normalized lower bounds approach 5/9. Each witness is finite. -/
theorem conjecture_iff_average : Conjecture1 ↔
    ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ L b, Profile n L b ∧
      5*(P n)^2 + C*P n < 9*(∑ i ∈ Finset.range (P n), b i) := by
  constructor
  · intro h C
    obtain ⟨N,u⟩ := per_unbounded (a:=1) (by decide) (C+9)
    change C+9 < P N at u
    refine ⟨N,fun n l => ?_⟩
    obtain ⟨L,a⟩ := full_profile h n
    refine ⟨L,_,a,?_⟩
    have e := u.trans_le (period_mono l)
    have g := Nat.mul_lt_mul_of_pos_right e (positive n)
    nlinarith [triangular (P n)]
  · intro u
    by_contra bad
    obtain ⟨W,v⟩ := average_obstruction bad
    obtain ⟨N,q⟩ := u W
    obtain ⟨n,l,h⟩ := v N
    obtain ⟨L,b,a,r⟩ := q n l
    exact (Nat.not_le_of_lt r) (h L b a)

end Rule30Equivalents.RowlandCompletion
