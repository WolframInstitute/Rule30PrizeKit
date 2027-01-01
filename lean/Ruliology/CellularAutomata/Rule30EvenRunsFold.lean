module

public import Ruliology.CellularAutomata.Rule30RunBit
public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen

/-!
# Beside even black runs the fold at distance two never repeats

Take a first row with a leftmost black cell, and let column `i` be eventually periodic. Suppose that
from some tick on every black run of the column has even length. Runs of different lengths may be
mixed, and the white runs are arbitrary. Then the fold of cells `i - 2` and `i + 2` is not eventually
periodic, neither as an XOR (`xor_two`) nor as a sum (`sum_two`). The `center_` versions are for the
center column of the single black cell.

**Proof.** Compare the rows at ticks `t` and `t + d`, for a common period `d` of the column and the
fold. By `Rule30RunBit`, once one of the cells `i + 1`, `i + 2` is black at a white tick, this holds at
all later white ticks, and cell `i + 1` is white at every even place of a black run. Solving for the
left cells gives cell `i - 2` from the column and cell `i + 1`. So cell `i + 2` has period `d` at every
black tick followed by a black tick. Suppose cell `i + 1` differs at a white tick. This must be the
first white tick after a black run, and four cells show that cell `i + 1` also differs two ticks
earlier. But there it is black at the first place of a run, and otherwise decided by cell `i + 2` one
tick before. So cell `i + 1` has period `d` at the white ticks, against masked Jen.

For the single black cell, `Rule30SourceArrivals.shell_aperiodic` has the XOR fold beside a center whose
white ticks are all followed by two black ticks. There the black runs are longer than one and the white
runs have length one. Here the white runs are free and the black runs are even.

The theorem does not exclude any column.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30EvenRunsFold

open Rule30Jen Rule30Realization Rule30RunBit

set_option autoImplicit false

/-- Every black run of `c` that starts after a white tick from `T` on, and ends, has even length. -/
def EvenRuns (c : Nat → Bool) (T : Nat) : Prop :=
  ∀ s L, T ≤ s → c s = false → (∀ k, k < L → c (s + 1 + k) = true) → c (s + 1 + L) = false → L % 2 = 0

/-- Tick `t` is place `L` of a black run that starts after tick `T`. Place `0` is a white tick. -/
def At (c : Nat → Bool) (T t L : Nat) : Prop :=
  ∃ s, T ≤ s ∧ t = s + L ∧ c s = false ∧ ∀ k, k < L → c (s + 1 + k) = true

/-- What the run law gives at place `L` of a run. -/
def Law (x : Int → Bool) (i : Int) (t L : Nat) : Prop :=
  (L = 0 → Near x i t) ∧ (L % 2 = 1 → Near x i t) ∧ (L = 1 → evol x t (i + 1) = true) ∧
    (0 < L → L % 2 = 0 → evol x t (i + 1) = false)

theorem At.color {c : Nat → Bool} {T t L : Nat} (h : At c T t L) : c t = decide (0 < L) := by
  obtain ⟨s, _, rfl, w, b⟩ := h
  cases L with
  | zero => exact w
  | succ L =>
    have := b L (by omega)
    rw [show s + 1 + L = s + (L + 1) by omega] at this
    rw [this]; simp

theorem At.next {c : Nat → Bool} {T t L : Nat} (h : At c T t L) (b : c (t + 1) = true) :
    At c T (t + 1) (L + 1) := by
  obtain ⟨s, hs, rfl, w, l⟩ := h
  refine ⟨s, hs, by omega, w, fun k hk => ?_⟩
  by_cases e : k = L
  · subst e; rwa [show s + 1 + k = s + k + 1 by omega]
  · exact l k (by omega)

theorem At.prev {c : Nat → Bool} {T t L : Nat} (h : At c T (t + 1) (L + 1)) : At c T t L := by
  obtain ⟨s, hs, e, w, l⟩ := h
  exact ⟨s, hs, by omega, w, fun k hk => l k (by omega)⟩

theorem At.unique {c : Nat → Bool} {T t : Nat} : ∀ {L M : Nat}, At c T t L → At c T t M → L = M := by
  intro L M h g
  obtain ⟨s, _, e, w, l⟩ := h
  obtain ⟨r, _, f, v, m⟩ := g
  rcases Nat.lt_trichotomy L M with k | k | k
  · have := m (M - L - 1) (by omega)
    rw [show r + 1 + (M - L - 1) = s by omega, w] at this
    cases this
  · exact k
  · have := l (L - M - 1) (by omega)
    rw [show s + 1 + (L - M - 1) = r by omega, v] at this
    cases this

theorem At.even {c : Nat → Bool} {T t L : Nat} (he : EvenRuns c T) (h : At c T t L)
    (w : c (t + 1) = false) : L % 2 = 0 := by
  obtain ⟨s, hs, rfl, v, l⟩ := h
  exact he s L hs v l (by rwa [show s + 1 + L = s + L + 1 by omega])

variable {x : Int → Bool} {i : Int} {T : Nat}

/-- The law carries over one tick, for a tick `u` where the column looks as at tick `t`. -/
theorem law_step {t u L : Nat} (h : At (fun t => evol x t i) T t L) (cu : evol x u i = evol x t i)
    (l : Law x i u L) : (evol x (u + 1) i = true → Law x i (u + 1) (L + 1)) ∧
      (L % 2 = 0 → Law x i (u + 1) 0) := by
  have c : evol x u i = decide (0 < L) := cu.trans h.color
  obtain ⟨l0, l1, _, l2⟩ := l
  rcases Nat.eq_zero_or_pos L with z | z
  · subst z
    have r := black_of_near (by simpa using c) (l0 rfl)
    exact ⟨fun _ => ⟨by omega, fun _ => near_of_black r, fun _ => r, by omega⟩,
      fun _ => ⟨fun _ => near_of_black r, by omega, by omega, by omega⟩⟩
  · have c : evol x u i = true := by simpa [z] using c
    rcases Nat.mod_two_eq_zero_or_one L with p | p
    · have n := near_of_white c (l2 z p)
      exact ⟨fun _ => ⟨by omega, fun _ => n, by omega, by omega⟩,
        fun _ => ⟨fun _ => n, by omega, by omega, by omega⟩⟩
    · have w := white_of_near c (l1 p)
      exact ⟨fun _ => ⟨by omega, by omega, by omega, fun _ _ => w⟩, by omega⟩

/-- From a white tick `s` with the law at `s + d` on, every tick `t + d` obeys the law. -/
theorem law_all {d s : Nat} (he : EvenRuns (fun t => evol x t i) T)
    (hd : ∀ t, T ≤ t → evol x (t + d) i = evol x t i) (hs : T ≤ s) (w : evol x s i = false)
    (n : Near x i (s + d)) : ∀ t, s ≤ t → ∃ L, At (fun t => evol x t i) T t L ∧ Law x i (t + d) L := by
  intro t ht
  induction ht with
  | refl =>
    exact ⟨0, ⟨s, hs, rfl, w, fun k hk => absurd hk (Nat.not_lt_zero k)⟩,
      ⟨fun _ => n, by omega, by omega, by omega⟩⟩
  | @step t hle ih =>
    obtain ⟨L, a, l⟩ := ih
    have hle : s ≤ t := hle
    have st := law_step a (hd t (Nat.le_trans hs hle)) l
    have next := hd (t + 1) (by omega)
    rw [show t + 1 + d = t + d + 1 by omega] at next ⊢
    cases c : evol x (t + 1) i
    · exact ⟨0, ⟨t + 1, by omega, rfl, c, fun k hk => absurd hk (Nat.not_lt_zero k)⟩,
        st.2 (a.even he c)⟩
    · exact ⟨L + 1, a.next c, st.1 (next.trans c)⟩

/-! ### Cell `i - 2` -/

theorem left_two (x : Int → Bool) (i : Int) (t : Nat) :
    evol x t (i - 2) = xor (evol x (t + 1) (i - 1)) (evol x t (i - 1) || evol x t i) := by
  have := left x (i - 1) t
  rwa [show i - 1 - 1 = i - 2 by omega, show i - 1 + 1 = i by omega] at this

/-- Inside a black run cell `i - 2` is the color of the column two ticks later. -/
theorem left_two_black {t : Nat} (a : evol x t i = true) (b : evol x (t + 1) i = true) :
    evol x t (i - 2) = evol x (t + 1 + 1) i := by
  rw [left_two, left x i (t + 1), a, b]
  cases evol x (t + 1 + 1) i <;> simp

/-- At a white tick after which cell `i + 1` or the column is black. -/
theorem left_two_white {t : Nat} (a : evol x t i = false) (n : Near x i t) :
    evol x t (i - 2) = xor (!evol x (t + 1 + 1) i) (xor (evol x (t + 1) i) (evol x t (i + 1))) := by
  rw [left_two, left x i (t + 1), left x i t, a, black_of_near a n]
  cases evol x (t + 1 + 1) i <;> cases evol x (t + 1) i <;> cases evol x t (i + 1) <;> rfl

/-! ### Four cells over two ticks -/

theorem third (x : Int → Bool) (i : Int) (t : Nat) :
    evol x (t + 1) (i + 3) = xor (evol x t (i + 2)) (evol x t (i + 3) || evol x t (i + 4)) := by
  have := second x (i + 1) t
  rwa [show i + 1 + 2 = i + 3 by omega, show i + 1 + 1 = i + 2 by omega,
    show i + 1 + 3 = i + 4 by omega] at this

/-- Two ticks after an odd place of a run that ends at the next place. -/
theorem two_ticks {t : Nat} (a : evol x t i = true) (b : evol x (t + 1) i = true) (n : Near x i t) :
    evol x (t + 1 + 1) (i + 1) =
        !xor (evol x t (i + 1)) (evol x t (i + 2) || evol x t (i + 3)) ∧
      evol x (t + 1 + 1) (i + 2) =
        (xor (evol x t (i + 1)) (evol x t (i + 2) || evol x t (i + 3)) ||
          xor (evol x t (i + 2)) (evol x t (i + 3) || evol x t (i + 4))) := by
  have r := white_of_near a n
  rw [right, second x i (t + 1), b, r, second, third]
  constructor <;> simp

private theorem four_cells : ∀ a b c d a' c' d' : Bool, (a || b) = true → (a' || b) = true →
    xor (!xor a (b || c)) (!xor a' (b || c')) =
      xor (xor a (b || c) || xor b (c || d)) (xor a' (b || c') || xor b (c' || d')) → a = a' →
    (!xor a (b || c)) = !xor a' (b || c') := by decide

private theorem swap : ∀ a b c d : Bool, xor a b = xor c d → xor a c = xor b d := by decide

/-! ### The theorem -/

section
variable {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
include hlo hzero

theorem no_period {d : Nat} (hd : 0 < d) (he : EvenRuns (fun t => evol x t i) T)
    (hc : ∀ t, T ≤ t → evol x (t + d) i = evol x t i)
    (hf : ∀ t, T ≤ t → xor (evol x (t + d) (i - 2)) (evol x (t + d) (i + 2)) =
      xor (evol x t (i - 2)) (evol x t (i + 2))) : False := by
  -- a white tick with a black right neighbor
  have start : ∃ s, T ≤ s ∧ evol x s i = false ∧ evol x s (i + 1) = true := by
    apply Classical.byContradiction
    intro no
    refine Rule30FiniteMaskedJen.masked_jen hlo hzero i hd hc fun t ht w => ?_
    have z : ∀ u, T ≤ u → evol x u i = false → evol x u (i + 1) = false := fun u hu v => by
      cases e : evol x u (i + 1)
      · rfl
      · exact absurd ⟨u, hu, v, e⟩ no
    rw [z t ht w, z (t + d) (by omega) ((hc t ht).trans w)]
  obtain ⟨s, hs, w, r⟩ := start
  have one := law_all (d := 0) he (fun t _ => rfl) hs w (near_of_black r)
  have near : Near x i (s + d) := by
    obtain ⟨L, a, l⟩ := one (s + d) (by omega)
    have z := a.color
    have v : evol x (s + d) i = false := (hc s hs).trans w
    have z : L = 0 := by
      have z : evol x (s + d) i = decide (0 < L) := z
      rw [v] at z
      have := of_decide_eq_false z.symm
      omega
    exact l.1 z
  have two := law_all he hc hs w near
  -- both laws with the same place
  have both : ∀ t, s ≤ t → ∃ L, At (fun t => evol x t i) T t L ∧ Law x i t L ∧ Law x i (t + d) L := by
    intro t ht
    obtain ⟨L, a, l⟩ := one t ht
    obtain ⟨M, b, m⟩ := two t ht
    rw [← a.unique b] at m
    exact ⟨L, a, l, m⟩
  -- cell `i + 2` agrees inside a black run
  have inner : ∀ t, s ≤ t → evol x t i = true → evol x (t + 1) i = true →
      evol x (t + d) (i + 2) = evol x t (i + 2) := by
    intro t ht a b
    have f := hf t (by omega)
    have a' := (hc t (by omega)).trans a
    have b' := (hc (t + 1) (by omega)).trans b
    have e := hc (t + 1 + 1) (by omega)
    rw [show t + 1 + d = t + d + 1 by omega] at b'
    rw [show t + 1 + 1 + d = t + d + 1 + 1 by omega] at e
    rw [left_two_black a b, left_two_black a' b', e] at f
    revert f
    cases evol x (t + 1 + 1) i <;> cases evol x (t + d) (i + 2) <;> cases evol x t (i + 2) <;> decide
  refine Rule30FiniteMaskedJen.masked_jen hlo hzero i (T := s + 3) hd (fun t ht => hc t (by omega))
    fun t ht w => ?_
  obtain ⟨t, rfl⟩ : ∃ u, t = u + 3 := ⟨t - 3, by omega⟩
  obtain ⟨L, a, l, m⟩ := both (t + 2) (by omega)
  have even := a.even he w
  have c2 : evol x (t + 2) i = decide (0 < L) := a.color
  have w' : evol x (t + 3 + d) i = false := (hc (t + 3) (by omega)).trans w
  rcases Nat.eq_zero_or_pos L with z | z
  · -- white before
    subst z
    have p := black_of_near (by simpa using c2) (l.1 rfl)
    have q := black_of_near ((hc (t + 2) (by omega)).trans (by simpa using c2)) (m.1 rfl)
    rw [show t + 2 + d + 1 = t + 3 + d by omega] at q
    rw [q]; exact p.symm
  · obtain ⟨K, rfl⟩ : ∃ K, L = K + 2 := ⟨L - 2, by omega⟩
    have a1 : At (fun t => evol x t i) T (t + 1) (K + 1) := a.prev
    have a0 : At (fun t => evol x t i) T t K := a1.prev
    have c1 : evol x (t + 1) i = true := by simpa using a1.color
    have c2 : evol x (t + 2) i = true := by simpa using c2
    have c1' := (hc (t + 1) (by omega)).trans c1
    have c2' := (hc (t + 2) (by omega)).trans c2
    rw [show t + 1 + d = t + d + 1 by omega] at c1'
    rw [show t + 2 + d = t + d + 1 + 1 by omega] at c2'
    obtain ⟨M, b, l1, m1⟩ := both (t + 1) (by omega)
    rw [← a1.unique b] at l1 m1
    obtain ⟨M', b', l0, m0⟩ := both t (by omega)
    rw [← a0.unique b'] at l0 m0
    have n1 := l1.2.1 (by omega)
    have n1' := m1.2.1 (by omega)
    rw [show t + 1 + d = t + d + 1 by omega] at n1'
    -- the right neighbor agrees two ticks earlier
    have same : evol x (t + d + 1) (i + 1) = evol x (t + 1) (i + 1) := by
      rcases Nat.eq_zero_or_pos K with k | k
      · subst k
        have p := l1.2.2.1 rfl
        have q := m1.2.2.1 rfl
        rw [show t + 1 + d = t + d + 1 by omega] at q
        rw [p, q]
      · have c0 : evol x t i = true := by simpa [k] using a0.color
        have c0' := (hc t (by omega)).trans c0
        rw [right, right, c0, c0', l0.2.2.2 k (by omega), m0.2.2.2 k (by omega),
          inner t (by omega) c0 c1]
    have mid := inner (t + 1) (by omega) c1 c2
    rw [show t + 1 + d = t + d + 1 by omega] at mid
    obtain ⟨p1, p2⟩ := two_ticks c1 c2 n1
    obtain ⟨q1, q2⟩ := two_ticks c1' c2' n1'
    -- the fold at the white tick
    obtain ⟨N, b3, l3, m3⟩ := both (t + 3) (by omega)
    have zero : N = 0 := by
      have z : evol x (t + 3) i = decide (0 < N) := b3.color
      rw [w] at z
      have := of_decide_eq_false z.symm
      omega
    have f := hf (t + 3) (by omega)
    rw [left_two_white w (l3.1 zero), left_two_white w' (m3.1 zero)] at f
    have e1 := hc (t + 3 + 1) (by omega)
    have e2 := hc (t + 3 + 1 + 1) (by omega)
    rw [show t + 3 + 1 + d = t + 3 + d + 1 by omega] at e1
    rw [show t + 3 + 1 + 1 + d = t + 3 + d + 1 + 1 by omega] at e2
    rw [e1, e2] at f
    have f' : xor (evol x (t + 3 + d) (i + 1)) (evol x (t + 3) (i + 1)) =
        xor (evol x (t + 3 + d) (i + 2)) (evol x (t + 3) (i + 2)) := by
      revert f
      cases evol x (t + 3 + 1) i <;> cases evol x (t + 3 + 1 + 1) i <;>
        cases evol x (t + 3 + d) (i + 1) <;> cases evol x (t + 3) (i + 1) <;>
        cases evol x (t + 3 + d) (i + 2) <;> cases evol x (t + 3) (i + 2) <;> decide
    have p1 : evol x (t + 3) (i + 1) = _ := p1
    have p2 : evol x (t + 3) (i + 2) = _ := p2
    rw [show t + d + 1 + 1 + 1 = t + 3 + d by omega] at q1 q2
    rw [p1, p2, q1, q2, mid] at f'
    rw [p1, q1, mid]
    rw [Near] at n1 n1'
    rw [mid] at n1'
    exact four_cells _ _ _ _ _ _ _ n1' n1 f' same

/-- **The XOR fold at distance two.** -/
theorem xor_two (i : Int) (hc : EventuallyPeriodic fun t => evol x t i) (T : Nat)
    (he : EvenRuns (fun t => evol x t i) T) :
    ¬ EventuallyPeriodic fun t => xor (evol x t (i - 2)) (evol x t (i + 2)) := by
  intro hf
  obtain ⟨S, d, hd, c, f⟩ := Rule30Jen.common_period hc hf
  exact no_period hlo hzero (T := max S T) hd (fun s L hs => he s L (by omega))
    (fun t ht => c t (by omega)) fun t ht => f t (by omega)

/-- **The sum fold at distance two.** -/
theorem sum_two (i : Int) (hc : EventuallyPeriodic fun t => evol x t i) (T : Nat)
    (he : EvenRuns (fun t => evol x t i) T) :
    ¬ ∃ S d : Nat, 0 < d ∧ ∀ t, S ≤ t →
      (evol x (t + d) (i - 2)).toNat + (evol x (t + d) (i + 2)).toNat =
        (evol x t (i - 2)).toNat + (evol x t (i + 2)).toNat := by
  rintro ⟨S, d, hd, f⟩
  refine xor_two hlo hzero i hc T he ⟨S, d, hd, fun t ht => ?_⟩
  have := f t ht
  revert this
  change _ → xor _ _ = xor _ _
  cases evol x (t + d) (i - 2) <;> cases evol x (t + d) (i + 2) <;> cases evol x t (i - 2) <;>
    cases evol x t (i + 2) <;> decide

end

/-- The single black cell: if the center is eventually periodic and all its black runs have even length
from some tick on, the XOR of cells `-2` and `2` is not eventually periodic. -/
theorem center_xor_two (hc : EventuallyPeriodic fun t => cell t 0) (T : Nat)
    (he : EvenRuns (fun t => cell t 0) T) :
    ¬ EventuallyPeriodic fun t => xor (cell t (-2)) (cell t 2) := by
  have h := xor_two (x := seed) (lo := 0) (by decide) (fun p hp => by simp [seed]; omega) 0
    (by simpa only [evol_seed] using hc) T (by simpa only [evol_seed] using he)
  simpa only [evol_seed, Int.zero_sub, Int.zero_add] using h

end Rule30EvenRunsFold
end Ruliology.CellularAutomata
