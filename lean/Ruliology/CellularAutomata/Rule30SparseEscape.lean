module
public import Ruliology.CellularAutomata.Rule30PeriodTwoMass
public import Ruliology.CellularAutomata.Rule30PeriodTwoWidth13

/-!
# Uniform escape of sparse zero-wall seeds

For any trace test inspecting at most 2m bits at horizon m, absence of an
infinite finite-seed survivor is equivalent to an unbounded minimum weight
on finite searches. No linear growth rate or monotonicity of the test is
required. The proof uses gaps between occupied bits instead of an infinite
tree.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SparseEscape
open Rule30PeriodTwoMass

abbrev Test := (Nat → Bool) → Nat → Prop
def LocalTest (P : Test) : Prop :=
  ∀ b b' m, (∀ t, t < 2*m → b t = b' t) → P b m → P b' m

def Through (P : Test) (n X : Nat) : Prop := ∀ j, j ≤ n → P (tr X) j

def Uniform (P : Test) : Prop :=
  ∀ b : Nat, ∃ n : Nat, ∀ X < 2^(2*n), Through P n X → b ≤ wt (2*n) X

private theorem truncate {P : Test} (loc : LocalTest P) {n X : Nat}
    (h : Through P n X) : Through P n (X % 2^(2*n)) :=
  fun j hj => loc _ _ j (fun t ht => (tr_mod X (2*n) t (by omega)).symm) (h j hj)

private theorem kill {P : Test} (h : ∀ X, ¬ ∀ m, P (tr X) m) (K : Nat) :
    ∃ n, ∀ X < K, ¬ Through P n X := by
  induction K with
  | zero => exact ⟨0, fun X hx => by omega⟩
  | succ K ih =>
    obtain ⟨n,hn⟩ := ih
    have ex : ∃ j, ¬ P (tr K) j :=
      Classical.byContradiction fun he => h K fun j =>
        Classical.byContradiction fun hf => he ⟨j,hf⟩
    obtain ⟨j,hj⟩ := ex
    refine ⟨max n j, ?_⟩
    intro X hx hx'
    by_cases e : X = K
    · subst X; exact hj (hx' j (by omega))
    · exact hn X (by omega) (fun i hi => hx' i (by omega))

private theorem same_bits {a n X : Nat} (le : a ≤ n) (w : wt n X ≤ wt a X) :
    X % 2^a = X % 2^n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases ha : i < a
  · simp [ha, Nat.lt_of_lt_of_le ha le]
  by_cases hn : i < n
  · have hi : X.testBit i = false := by
      cases he : X.testBit i with
      | false => rfl
      | true =>
        have step : wt (i+1) X = wt i X + 1 := by simp [wt,cnt,he]
        have := wt_mono X (show a ≤ i by omega)
        have := wt_mono X (show i+1 ≤ n by omega)
        omega
    simp [ha,hi]
  · simp [ha,hn]

/-- Every starting cutoff admits a later cutoff forcing a fresh occupied bit. -/
theorem fresh {P : Test} (loc : LocalTest P) (h : ∀ X, ¬ ∀ m, P (tr X) m)
    (m : Nat) : ∃ n, m < n ∧ ∀ X, Through P n X → wt (2*m) X < wt (2*n) X := by
  obtain ⟨r,hr⟩ := kill h (2^(2*m))
  let n := max r (m+1)
  have hn : m < n := by dsimp [n]; omega
  refine ⟨n,hn,?_⟩
  intro X hx
  apply Nat.lt_of_not_ge
  intro hw
  have ht := truncate loc hx
  rw [← same_bits (show 2*m ≤ 2*n by omega) hw] at ht
  exact hr _ (Nat.mod_lt _ (Nat.two_pow_pos _)) (fun j hj => ht j (by dsimp [n]; omega))

theorem noSeed_iff_uniform (P : Test) (loc : LocalTest P) :
    (∀ X, ¬ ∀ m, P (tr X) m) ↔ Uniform P := by
  constructor
  · intro h b
    have aux : ∃ n, ∀ X, Through P n X → b ≤ wt (2*n) X := by
      induction b with
      | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
      | succ b ih =>
        obtain ⟨m,hm⟩ := ih
        obtain ⟨n,hn,hw⟩ := fresh loc h m
        refine ⟨n,?_⟩
        intro X hx
        exact Nat.lt_of_le_of_lt (hm X (fun j hj => hx j (by omega))) (hw X hx)
    obtain ⟨n,hn⟩ := aux
    exact ⟨n,fun X _ => hn X⟩
  · intro h X hall
    obtain ⟨n,hn⟩ := h (wt X X + 1)
    have hw := hn _ (Nat.mod_lt X (Nat.two_pow_pos _))
      (truncate loc (fun j _ => hall j))
    rw [wt_mod] at hw
    exact Nat.not_lt_of_ge (wt_le_total X (2*n)) hw

open Rule30PeriodTwoWidth13 (wtH Zc MassBoundFunP GValid GE2 NoSeedGE2
  prefixDet_GE2 no_finite_seed_fun)

/-- The two catalog modules count the same bits. -/
theorem weight_eq (n X : Nat) : wt n X = wtH n X := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change wt n X + _ = _
    rw [ih,wtH]

/-- A bound on the entire lifetime as a function of seed weight suffices.
The forward implication derives it from pointwise escape. -/
theorem noSeed_iff_lifetime (P : Test) (loc : LocalTest P)
    (down : ∀ b m j, j ≤ m → P b m → P b j) :
    (∀ X, ¬ ∀ m, P (tr X) m) ↔
    ∃ g : Nat → Nat, ∀ m X, P (tr X) m → m < g (wtH (2*m) X) := by
  constructor
  · intro h
    have hu := (noSeed_iff_uniform P loc).mp h
    let g (w : Nat) := Classical.choose (hu (w+1))
    refine ⟨g,?_⟩
    intro m X hm
    let w := wtH (2*m) X
    apply Nat.lt_of_not_ge
    intro he
    change g w ≤ m at he
    have ht : Through P (g w) X := fun j hj => down _ m j (by omega) hm
    have hs : ∀ Y < 2^(2*g w), Through P (g w) Y → w+1 ≤ wt (2*g w) Y :=
      Classical.choose_spec (hu (w+1))
    have hw := hs _ (Nat.mod_lt X (Nat.two_pow_pos _)) (truncate loc ht)
    rw [wt_mod] at hw
    have hle := wt_mono X (show 2*g w ≤ 2*m by omega)
    rw [weight_eq (2*m)] at hle
    omega
  · rintro ⟨g,hg⟩ X hx
    let m := X + g (wt X X)
    have he : wtH (2*m) X = wt X X := by
      rw [← weight_eq]
      exact Nat.le_antisymm (wt_le_total X _) (wt_mono X (by dsimp [m]; omega))
    have hh := hg m X (hx m)
    rw [he] at hh
    dsimp [m] at hh
    omega

theorem noSeed_iff_mass (P : Test) (loc : LocalTest P)
    (down : ∀ b m j, j ≤ m → P b m → P b j)
    (valid : ∀ b m, P b m → GValid b m) :
    (∀ X, ¬ ∀ m, P (tr X) m) ↔ ∃ g, MassBoundFunP P g := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := (noSeed_iff_lifetime P loc down).mp h
    refine ⟨g,?_⟩
    intro m Y _ hy
    have hz : ∀ n, Zc (tr Y) n ≤ n := by
      intro n
      induction n with
      | zero => exact Nat.le_refl 0
      | succ n ih => rw [Zc]; split <;> omega
    exact Nat.le_trans (hz m) (Nat.le_of_lt (hg m Y hy))
  · rintro ⟨g,hg⟩
    exact no_finite_seed_fun P loc valid g hg

/-- Completes the converse mentioned in the Width13 module introduction. -/
theorem GE2_iff_mass : NoSeedGE2 ↔ ∃ g, MassBoundFunP GE2 g := by
  refine noSeed_iff_mass GE2 prefixDet_GE2 ?_ (fun _ _ h => h.1)
  intro b m j hj h
  exact ⟨⟨fun hp => h.1.1 (by omega), fun i hi => h.1.2.1 i (by omega),
    fun i hi => h.1.2.2 i (by omega)⟩, fun i hi => h.2 i (by omega)⟩

end Ruliology.CellularAutomata.Rule30SparseEscape
