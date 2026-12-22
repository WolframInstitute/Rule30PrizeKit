module

public import Rule30Equivalents.RowlandConjecture
public import Ruliology.CellularAutomata.Rule30ClosingLaw
public import Mathlib.Data.Nat.ModEq

/-!
# Shifted singleton rows and the cost of mismatched period doublings

At offset n, which ages t can give x + 2^n * orbit 1 t in the orbit closure
of 1? At precision n+m, test the P m time classes of the upper copy. Whenever
the upper copy doubles at bit j but the seed does not double at n+j, at most
one of the two time lifts can pass. Hence the surviving fraction is at most
2^(-misses n m) (`mismatch_bound`). No restriction on x is needed here.

For n at least four, if x occurs through bit n, at most four of any eight
consecutive ages can pass already at precision n+5 (`four_of_eight`). This
uses the five-column closing law. Exclusion implies periodicity of the
trailing black run by `RowlandConjecture.iota_periodic_iff`. There is no
claim about aperiodicity of the center or a solution of Rowland's conjecture.
-/

@[expose] public section

namespace Rule30Equivalents.RowlandMismatch
open TFunction TFunctionCycles RowlandConjecture Odometer
open Ruliology.CellularAutomata
open Rule30GateClocks (prefixExp PrefixPer col prefix_period_iff)

def P (n : ℕ) := per Phi ψΦ 1 n

/-- The period of the singleton row modulo `2^n` is positive. -/
theorem positive (n : ℕ) : 0 < P n := by
  obtain ⟨k,_,e⟩ := per_eq_two_pow Phi ψΦ 1 n
  unfold P
  rw [e]
  exact Nat.pow_pos (by decide)

theorem cycle (n k : ℕ) : orbit 1 k % 2^n = 1 % 2^n ↔ P n ∣ k := by
  rw [orbit_eq_iterate]
  exact Phi_cycle 1 n k

theorem returns (n : ℕ) : orbit 1 (P n) % 2^n = 1 % 2^n :=
  (cycle n _).mpr (dvd_refl _)

theorem period_step (n : ℕ) : P (n+1) = P n ∨ P (n+1) = 2 * P n := by
  unfold P
  rw [per]
  split <;> omega

theorem period_mono {m n : ℕ} (l : m ≤ n) : P m ≤ P n := by
  induction n, l using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => have := period_step n; omega

def Doubles (n : ℕ) := P (n+1) = 2*P n

variable {n : ℕ}

/-- Adding one period preserves the singleton row modulo `2^n` at every age. -/
theorem period_low (t : ℕ) :
    orbit 1 (t+P n) % 2^n = orbit 1 t % 2^n := by
  rw [Nat.add_comm,orbit_add]
  exact orbit_mod (returns n) t

/-- Membership of the residue in the singleton cycle modulo 2^n. -/
def seen (n x : ℕ) : Prop := ∃ t, orbit 1 t % 2^n = x % 2^n

variable {x y j t u : ℕ}

/-- Equal residues of two singleton rows modulo `2^n` imply equal age phases. -/
theorem same {a b : ℕ} (h : orbit 1 a % 2^n = orbit 1 b % 2^n) :
    a % P n = b % P n := by
  rw [orbit_mod_period (returns n) a,orbit_mod_period (returns n) b] at h
  have unique (i k : ℕ) (l : i < k) (v : k < P n)
      (e : orbit 1 k % 2^n = orbit 1 i % 2^n) : False := by
    have r : orbit (orbit 1 (k-i)) i % 2^n = orbit 1 i % 2^n := by
      rw [← orbit_add,Nat.sub_add_cancel l.le]
      exact e
    have c (s : ℕ) (z : orbit (orbit 1 (k-i)) s % 2^n = orbit 1 s % 2^n) :
        orbit 1 (k-i) % 2^n = 1 % 2^n := by
      induction s with
      | zero => exact z
      | succ s ih => exact ih (mod_of_Phi_mod z)
    have z := Nat.le_of_dvd (Nat.sub_pos_of_lt l) ((cycle n _).mp (c i r))
    omega
  rcases Nat.lt_trichotomy (a % P n) (b % P n) with e|e|e
  · exact (unique _ _ e (Nat.mod_lt _ (positive _)) h.symm).elim
  · exact e
  · exact (unique _ _ e (Nat.mod_lt _ (positive _)) h).elim

private theorem down {m : ℕ} (l : n ≤ m) (a : seen m x) : seen n x := by
  obtain ⟨s,e⟩ := a
  exact ⟨s,mod_two_pow_of_le l e⟩

theorem must_double (a : seen (n+1) x) (b : seen (n+1) y)
    (lo : x % 2^n = y % 2^n) (hi : x % 2^(n+1) ≠ y % 2^(n+1)) : Doubles n := by
  obtain ⟨s,h⟩ := a
  obtain ⟨r,e⟩ := b
  have v := same (((mod_two_pow_of_le (Nat.le_succ n) h).trans lo).trans
    (mod_two_pow_of_le (Nat.le_succ n) e).symm)
  apply (period_step n).resolve_left
  intro d
  apply hi
  rw [← h,← e,orbit_mod_period (returns (n+1)) s,orbit_mod_period (returns (n+1)) r,d,v]

/-- A doubling in the upper copy that is a stay in its new location
forbids the two ages from disagreeing first at that time digit. -/
theorem mismatch (a : seen (n+j+1) (x+2^n*orbit 1 t))
    (b : seen (n+j+1) (x+2^n*orbit 1 u))
    (lo : t % P j = u % P j) (hi : t % P (j+1) ≠ u % P (j+1)) : Doubles (n+j) := by
  apply must_double a b
  · have h : orbit 1 t ≡ orbit 1 u [MOD 2^j] := by
      change orbit 1 t % 2^j = orbit 1 u % 2^j
      rw [orbit_mod_period (returns j) t,orbit_mod_period (returns j) u,lo]
    rw [pow_add]
    exact (h.mul_left' (2^n)).add_left x
  · rw [Nat.add_assoc,pow_add]
    exact fun e => hi (same (Nat.ModEq.mul_left_cancel' (by positivity : 2^n ≠ 0)
      (Nat.ModEq.add_left_cancel' x e)))

private def gate (_ : ℕ) (a b : Bool) := a || b
private def E (m : ℕ) := prefixExp gate (bits 1) m

private theorem packed (s : ℕ) :
    Rule30GateClocks.orbit gate (bits 1) s = bits (orbit 1 s) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Rule30GateClocks.orbit,ih,orbit,← G_bits]
    funext i
    rcases i with _|_|i
    · simp [Rule30GateClocks.step,gate,G]
    · simp [Rule30GateClocks.step,gate,G]
    · simp [Rule30GateClocks.step,gate,G]

/-- The singleton cycle period is the power of two given by the OR-gate prefix clock. -/
theorem clock (m : ℕ) : P m = 2 ^ prefixExp (fun _ a b => a || b) (bits 1) m := by
  change P m = 2^E m
  apply Nat.dvd_antisymm
  · have a : PrefixPer gate (bits 1) m (2^E m) :=
      (prefix_period_iff _ _ _ _).mpr (dvd_refl _)
    apply (cycle m _).mp
    apply testBit_agree_iff_mod.mp
    intro i hi
    have h := a (i+1) hi 0
    rw [Nat.zero_add,col,packed,col,packed] at h
    exact h
  · apply (prefix_period_iff gate (bits 1) m (P m)).mp
    rintro (_|i) hi s
    · rfl
    rw [col,packed,col,packed]
    exact testBit_agree_iff_mod.mpr (period_low s) i hi

private theorem first : P 1 = 1 ∧ P 2 = 2 ∧ P 3 = 2 ∧ P 4 = 4 ∧ P 5 = 8 := by
  decide +kernel

/-- Five new columns increase the singleton cycle period by at most eight at depth four or later. -/
theorem ratio (hn : 4 ≤ n) : P (n+5) ≤ 8 * P n := by
  have hclock (k : ℕ) : P k = 2^E k := clock k
  have z : 4 ≤ P n := first.2.2.2.1.symm.le.trans (period_mono hn)
  rw [hclock] at z
  have h : 2 ≤ E n := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp z
  have f : E (n+5) ≤ E n + 3 := Rule30ClosingLaw.five_letter_or (bits 1) h
  have q := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) f
  rw [pow_add,← hclock,← hclock,Nat.mul_comm] at q
  exact q

private theorem no_four (hn : 4 ≤ n) (a : Doubles n)
    (b : Doubles (n+1)) (c : Doubles (n+3)) (d : Doubles (n+4)) : False := by
  have q := ratio hn
  have e := period_mono (show n+2 ≤ n+3 by omega)
  change P (n+2) = 2*P (n+1) at b
  change P (n+4) = 2*P (n+3) at c
  change P (n+5) = 2*P (n+4) at d
  unfold Doubles at a
  have := positive n
  omega

def possible (n x t : ℕ) := seen (n+5) (x+2^n*orbit 1 t)

private theorem base_double (hx : seen (n+1) x) (h : possible n x t) : Doubles n := by
  apply must_double hx (down (by omega : n+1 ≤ n+5) h)
  · simp [Nat.add_mod]
  · rw [pow_add]
    intro eq
    have v : orbit 1 t ≡ 0 [MOD 2^1] := by
      apply Nat.ModEq.mul_left_cancel' (by positivity : 2^n ≠ 0)
      apply Nat.ModEq.add_left_cancel' x
      rw [Nat.mul_zero,Nat.add_zero]
      exact eq.symm
    have r := testBit_agree_iff_mod.mpr v 0 (by decide)
    rw [testBit_orbit_zero] at r
    contradiction

/-- A common forbidden time bit for all pairs of passing ages. Thus at
most four classes out of eight can pass, at every offset n ≥ 4. -/
theorem forbidden_time_bit (hn : 4 ≤ n) (hx : seen (n+1) x) :
    ∃ k < 3, ∀ t u, possible n x t → possible n x u →
      t % 2^k = u % 2^k → t % 2^(k+1) = u % 2^(k+1) := by
  by_contra! bad
  have g (k : ℕ) (l : k < 3) (i : ℕ) (v : i ≤ 4) (a : P i = 2^k) (b : P (i+1) = 2^(k+1)) :
      Doubles n ∧ Doubles (n+i) := by
    obtain ⟨s,r,h,u,e,f⟩ := bad k l
    exact ⟨base_double hx h,mismatch (down (by omega) h) (down (by omega) u) (a ▸ e) (b ▸ f)⟩
  obtain ⟨l,m,o,p,q⟩ := first
  obtain ⟨a,b⟩ := g 0 (by decide) 1 (by decide) l m
  exact no_four hn a b (g 1 (by decide) 3 (by decide) o p).2 (g 2 (by decide) 4 (by decide) p q).2

/-! ## Counting all upper time classes -/

/-- Indices j below m where the upper copy doubles and the shifted bit stays. -/
def misses (n m : ℕ) : ℕ :=
  ((Finset.range m).filter fun j =>
    P (j+1) = 2*P j ∧ P (n+j+1) = P (n+j)).card

/-- The passing ages in the first period of the m-bit upper copy. -/
noncomputable def ages (n x m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (P m)).filter fun t => seen (n+m) (x+2^n*orbit 1 t)

theorem mem_ages {m : ℕ} : t ∈ ages n x m ↔
    t < P m ∧ seen (n+m) (x+2^n*orbit 1 t) := by
  classical
  simp [ages]

private theorem project {m : ℕ} (h : seen (n+m) (x+2^n*orbit 1 t)) :
    t % P m ∈ ages n x m := by
  apply mem_ages.mpr
  refine ⟨Nat.mod_lt _ (positive _),?_⟩
  obtain ⟨s,e⟩ := h
  refine ⟨s,e.trans ?_⟩
  rw [pow_add]
  have q : orbit 1 t ≡ orbit 1 (t % P m) [MOD 2^m] :=
    orbit_mod_period (returns m) t
  exact (q.mul_left' (2^n)).add_left x

private theorem parent {m : ℕ} (h : t ∈ ages n x (m+1)) : t % P m ∈ ages n x m :=
  project (down (by omega : n+m ≤ n+(m+1)) (mem_ages.mp h).2)

/-- At a stay of the lower cycle, two surviving children of a common
time phase would force a doubling there. -/
theorem stay_bound (n x m : ℕ) (stay : P (n+m+1) = P (n+m)) :
    (ages n x (m+1)).card ≤ (ages n x m).card := by
  apply Finset.card_le_card_of_injOn (fun i => i % P m) (fun _ h => parent h)
  intro i hi k hk e
  obtain ⟨a,b⟩ := mem_ages.mp hi
  obtain ⟨c,d⟩ := mem_ages.mp hk
  by_contra bad
  have v := mismatch (n:=n) (j:=m) b d e (by
    rw [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt c]; exact bad)
  unfold Doubles at v
  have := positive (n+m)
  omega

private theorem split_bound (n x m : ℕ) :
    (ages n x (m+1)).card ≤ 2*(ages n x m).card := by
  have h : (ages n x (m+1)).card ≤ ((Finset.range 2) ×ˢ (ages n x m)).card := by
    apply Finset.card_le_card_of_injOn (fun i => (i / P m, i % P m))
    · intro i hi
      have a := (mem_ages.mp hi).1
      have b := period_step m
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
        ((Nat.div_lt_iff_lt_mul (positive m)).mpr (by omega)),parent hi⟩
    · intro i _ k _ e
      obtain ⟨q,r⟩ := Prod.mk.inj e
      exact (Nat.div_add_mod i (P m)).symm.trans (by rw [q,r,Nat.div_add_mod])
  simpa using h

private theorem misses_step (n m : ℕ) :
    misses n (m+1) = misses n m +
      if P (m+1) = 2*P m ∧ P (n+m+1) = P (n+m) then 1 else 0 := by
  unfold misses
  rw [Finset.range_add_one,Finset.filter_insert]
  split <;> simp_all

/-- **Generalized mismatch bound.** At precision n+m, the fraction of
upper time classes that pass is at most one half per mismatched doubling. -/
theorem mismatch_bound (n x m : ℕ) :
    (ages n x m).card * 2^misses n m ≤ P m := by
  induction m with
  | zero =>
    have a : ages n x 0 ⊆ Finset.range (P 0) :=
      fun _ h => Finset.mem_range.mpr (mem_ages.mp h).1
    simpa [misses] using Finset.card_le_card a
  | succ m ih =>
    rw [misses_step]
    split
    · next h =>
      rw [h.1,pow_succ,← Nat.mul_assoc,Nat.mul_comm 2 (P m)]
      exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (stay_bound n x m h.2)).trans ih)
    · next h =>
      rw [Nat.add_zero]
      rcases period_step m with q|q
      · have sub : ages n x (m+1) ⊆ ages n x m := by
          intro i a
          have v := (mem_ages.mp a).1
          rw [q] at v
          simpa [Nat.mod_eq_of_lt v] using parent a
        rw [q]
        exact (Nat.mul_le_mul_right _ (Finset.card_le_card sub)).trans ih
      · rw [q]
        exact (Nat.mul_le_mul_right _ (split_bound n x m)).trans
          (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ ih)


/-- A window may start at any ordinary age. -/
theorem window_bound (n x m a : ℕ) (S : Finset ℕ)
    (window : ∀ t ∈ S, a ≤ t ∧ t < a + P m)
    (pass : ∀ t ∈ S, seen (n+m) (x+2^n*orbit 1 t)) :
    S.card * 2^misses n m ≤ P m := by
  have h : S.card ≤ (ages n x m).card := by
    apply Finset.card_le_card_of_injOn (fun t => t % P m) (fun t ht => project (pass t ht))
    intro i hi k hk e
    have wi := window i hi
    have wk := window k hk
    have v : i-a ≡ k-a [MOD P m] := by
      apply Nat.ModEq.add_left_cancel' a
      rw [Nat.add_sub_of_le wi.1,Nat.add_sub_of_le wk.1]
      exact e
    change (i-a) % P m = (k-a) % P m at v
    rw [Nat.mod_eq_of_lt (by omega : i-a < P m),Nat.mod_eq_of_lt (by omega : k-a < P m)] at v
    omega
  exact (Nat.mul_le_mul_right _ h).trans (mismatch_bound n x m)

private theorem miss_five (hn : 4 ≤ n) (a : Doubles n) : 1 ≤ misses n 5 := by
  by_contra! h
  have g (j : ℕ) (l : j < 5) (d : Doubles j) : Doubles (n+j) := by
    apply (period_step (n+j)).resolve_left
    intro eq
    have p : 0 < misses n 5 :=
      Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l,d,eq⟩⟩
    omega
  obtain ⟨i,j,k,l,m⟩ := first
  exact no_four hn a (g 1 (by decide) (by unfold Doubles; decide +kernel))
    (g 3 (by decide) (by unfold Doubles; decide +kernel)) (g 4 (by decide) (by unfold Doubles; decide +kernel))

/-- At most four ages in *any* eight consecutive ages can pass on n+5 bits,
provided the low addend itself occurs on n+1 bits. -/
theorem four_of_eight (hn : 4 ≤ n) (hx : seen (n+1) x) (a : ℕ) (S : Finset ℕ)
    (window : ∀ t ∈ S, a ≤ t ∧ t < a+8)
    (pass : ∀ t ∈ S, possible n x t) : S.card ≤ 4 := by
  rcases S.eq_empty_or_nonempty with h | ⟨t,ht⟩
  · simp [h]
  have d := base_double hx (pass t ht)
  have p := first.2.2.2.2
  have h := window_bound n x 5 a S (by rw [p]; exact window) pass
  have v := Nat.mul_le_mul_left S.card
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (miss_five hn d))
  omega

/-- At least four of eight start a periodic trailing-black-run sequence.
Equivalently a subset of the eight with nonperiodic runs has size at most four. -/
theorem four_periodic (hn : 4 ≤ n) (hx : seen (n+1) x) (a : ℕ) (S : Finset ℕ)
    (window : ∀ t ∈ S, a ≤ t ∧ t < a+8)
    (bad : ∀ t ∈ S, ¬ ∃ p, 0 < p ∧ Function.Periodic (iota (x+2^n*orbit 1 t)) p) :
    S.card ≤ 4 := by
  apply four_of_eight hn hx a S window
  intro t ht
  have h := bad t ht
  rw [iota_periodic_iff,not_not] at h
  exact (inK_bits_iff _).mp h (n+5)

/-! ## A conditional decay statement -/

private theorem late_miss (hn : 0 < n)
    (h : ¬ ∃ N, ∀ j ≥ N, Doubles (j+n) ↔ Doubles j) (L : ℕ) :
    ∃ j ≥ L, Doubles j ∧ ¬ Doubles (n+j) := by
  by_contra! stable
  have pick (r : ℕ) : ∃ i, (∃ j ≥ L, j % n = r ∧ Doubles j) →
      L ≤ i ∧ i % n = r ∧ Doubles i := by
    by_cases ex : ∃ j ≥ L, j % n = r ∧ Doubles j
    · obtain ⟨i,a⟩ := ex
      exact ⟨i,fun _ => a⟩
    · exact ⟨0,fun t => (ex t).elim⟩
  choose f hf using pick
  obtain ⟨M,u⟩ := exists_bound_lt f n
  apply h
  refine ⟨L+M,fun j l => ⟨?_,?_⟩⟩
  · intro d
    have s := hf (j%n) ⟨j+n,by omega,by simp,d⟩
    let i := f (j%n)
    have a : i ≤ j := (u _ (Nat.mod_lt j hn)).trans (by omega)
    have v : i ≡ j [MOD n] := s.2.1
    obtain ⟨k,e⟩ := (Nat.modEq_iff_dvd' a).mp v
    have grow (r : ℕ) : Doubles (n*r+i) := by
      induction r with
      | zero => simpa using s.2.2
      | succ r ih =>
        rw [Nat.mul_succ,show n*r+n+i = n+(n*r+i) by omega]
        exact stable _ (by unfold i; omega) ih
    rw [show j = n*k+i by omega]
    exact grow k
  · intro d
    rw [Nat.add_comm]
    exact stable j (by omega) d

/-- If the doubling word is not eventually periodic with offset n, any
prescribed dyadic fraction is eventually an upper bound, uniformly in x.
This does not assert nonperiodicity of the doubling word. -/
theorem dyadic_decay (hn : 0 < n)
    (h : ¬ ∃ N, ∀ j ≥ N, Doubles (j+n) ↔ Doubles j) (k : ℕ) :
    ∃ L, ∀ m ≥ L, ∀ x, (ages n x m).card * 2^k ≤ P m := by
  have grow (k : ℕ) : ∃ L, ∀ m ≥ L, k ≤ misses n m := by
    induction k with
    | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨L,a⟩ := ih
      obtain ⟨j,l,b,c⟩ := late_miss hn h L
      have d := (period_step (n+j)).resolve_right c
      refine ⟨j+1,fun m u => ?_⟩
      induction m,u using Nat.le_induction with
      | base =>
        rw [misses_step,ite_eq_left ⟨b,d⟩]
        exact Nat.succ_le_succ (a j l)
      | succ m _ ih => rw [misses_step]; omega
  obtain ⟨L,a⟩ := grow k
  exact ⟨L,fun m l x => (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by decide : 0 < (2:ℕ)) (a m l))).trans (mismatch_bound n x m)⟩

end Rule30Equivalents.RowlandMismatch
