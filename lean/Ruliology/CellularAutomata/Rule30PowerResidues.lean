module

public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30NinetyWest
public import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers

/-!
# Powers of two modulo powers of an odd number, and sums over a residue class

Arithmetic for `Rule30PairEcho`. Nothing here speaks about a cellular automaton.

* `pow_one`: for odd `N` some power of two with a large exponent is `1` modulo `N`.
* `Signed p`: every number that `p` does not divide is a power of two or minus a power of two modulo `p`. `signed_lift` carries this to `p^(e+1)`, if some power of
  two is `1` modulo `p` but not modulo `p^2`.
* `Base p q E`: `q` is the order of `2` modulo `p`. Then the powers `2^(q r)`, `r < p^e`, are different modulo `p^(e+1)` (`Base.order`).
* `class_sum`: a periodic function has the same sum over all ways to run once through a residue class.
* `triangle`: in a square table with an odd side, in which all rows, columns and diagonals have the same even sum, the part on and below the diagonal has an even sum.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PowerResidues

open Rule30Jen (nodup_map_of_inj)
open Rule30NinetyWest (sum sum_add sum_congr perm_map)

variable {p a N : Nat}

/-- For odd `N` some power of two with a large exponent is `1` modulo `N`. -/
theorem pow_one {N : Nat} (odd : N % 2 = 1) (n : Nat) : ∃ j, n ≤ j ∧ ∃ q : Nat, 2^j = 1 + N*q := by
  obtain ⟨p, q, lt, _, e⟩ := Rule30ZeroBoundaryBarriers.pigeonhole_gen (List.range N) (fun m => 2^m % N)
    fun m => List.mem_range.2 (Nat.mod_lt _ (by omega))
  obtain ⟨d, rfl⟩ : ∃ d, q = p + (d+1) := ⟨q-p-1, by omega⟩
  have cop : Nat.Coprime N (2^p) := by
    refine (Nat.Coprime.pow_left p ?_).symm
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, odd]; rfl
  have dv : N ∣ 2^(d+1) - 1 := by
    refine cop.dvd_of_dvd_mul_left ?_
    rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add]
    exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq e.symm)
  have one : ∀ m, ∃ q, 2^((d+1)*m) = 1 + N*q := by
    intro m; induction m with
    | zero => exact ⟨0, rfl⟩
    | succ m ih =>
      obtain ⟨r, hr⟩ := ih; obtain ⟨s, hs⟩ := dv
      have pos : 0 < 2^(d+1) := Nat.pow_pos (by decide)
      refine ⟨s + r * 2^(d+1), ?_⟩
      rw [Nat.mul_succ, Nat.pow_add, hr, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_assoc]; omega
  exact ⟨(d+1)*n, Nat.le_mul_of_pos_left _ (by omega), one n⟩

theorem not_dvd_pow (odd : p % 2 = 1) (p1 : 1 < p) (i : Nat) : ¬ (p:Int) ∣ 2^i := by
  intro h
  have h : p ∣ 2^i := by rw [← Int.natCast_dvd_natCast, Int.natCast_pow]; exact h
  have : Nat.Coprime p (2^i) := Nat.Coprime.pow_right i (by rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, odd]; rfl)
  have := Nat.Coprime.eq_one_of_dvd this h
  omega

theorem coprime_two_pow (odd : p % 2 = 1) (i : Nat) : Nat.Coprime p (2^i) :=
  Nat.Coprime.pow_right i (by rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, odd]; rfl)

theorem dvd_row (odd : p % 2 = 1) {n : Int} (h : (p:Int) ∣ ((2^a : Nat):Int) * n) : (p:Int) ∣ n := by
  have h := Int.ofNat_dvd_left.1 h
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h
  exact Int.ofNat_dvd_left.2 ((coprime_two_pow odd a).dvd_of_dvd_mul_left h)

/-- `(1+x)^n` up to the second order -/
theorem binom2 (x : Nat) : ∀ n : Nat, ∃ T B, (1+x)^n = 1 + n*x + x*x*T ∧ 2*T + n = n*n + x*B := by
  intro n; induction n with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨T, B, h1, h2⟩ := ih
    refine ⟨T + n + x*T, B + 2*T, ?_, ?_⟩
    · rw [Nat.pow_succ, h1]; simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      have e1 : n*x*x = x*x*n := by rw [Nat.mul_comm n x, Nat.mul_assoc, Nat.mul_comm n x, ← Nat.mul_assoc]
      have e2 : x*x*T*x = x*x*(x*T) := by rw [Nat.mul_assoc (x*x), Nat.mul_comm T x]
      rw [e1, e2]; omega
    · simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      have e3 : x*(2*T) = 2*(x*T) := Nat.mul_left_comm _ _ _
      omega

/-- one more power of `p` -/
theorem lift_pow {p r : Nat} (odd : p % 2 = 1) (hr : 1 ≤ r) {M u : Nat} (h : 2^M = 1 + p^r*u) :
    ∃ v, 2^(M*p) = 1 + p^(r+1)*(u + p*v) := by
  obtain ⟨T, B, h1, h2⟩ := binom2 (p^r*u) p
  obtain ⟨s, rfl⟩ : ∃ s, r = s+1 := ⟨r-1, by omega⟩
  have dT : p ∣ T := by
    refine (coprime_two_pow odd 1).dvd_of_dvd_mul_left ((Nat.dvd_add_right (Nat.dvd_refl p)).1 ?_)
    rw [Nat.pow_one, Nat.add_comm, h2]
    refine Nat.dvd_add (Nat.dvd_mul_right _ _) ⟨p^s*u*B, ?_⟩
    rw [Nat.pow_succ]; simp only [Nat.mul_left_comm, Nat.mul_comm]
  obtain ⟨w, rfl⟩ := dT
  refine ⟨p^s*u*u*w, ?_⟩
  rw [Nat.pow_mul, h, h1]
  simp only [Nat.pow_succ, Nat.mul_add, Nat.add_assoc, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- every nonzero residue modulo `p` is a power of two or minus a power of two -/
def Signed (p : Nat) : Prop := ∀ y, y % p ≠ 0 → ∃ j, 2^j % p = y % p ∨ (2^j + y) % p = 0

/-- a shortest `L ≥ 1` with `2^L = 1` modulo `p` -/
theorem order (odd : p % 2 = 1) : ∃ L, 0 < L ∧ 2^L % p = 1 % p ∧ ∀ i, 0 < i → i < L → 2^i % p ≠ 1 % p := by
  obtain ⟨n, hn, q, e⟩ := pow_one odd 1
  have ex : ∃ n, 0 < n ∧ 2^n % p = 1 % p := ⟨n, by omega, by rw [e, Nat.add_mul_mod_self_left]⟩
  have main : ∀ n, 0 < n → 2^n % p = 1 % p → ∃ L, 0 < L ∧ 2^L % p = 1 % p ∧ ∀ i, 0 < i → i < L → 2^i % p ≠ 1 % p := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro pos h
      by_cases s : ∃ i, 0 < i ∧ i < n ∧ 2^i % p = 1 % p
      · obtain ⟨i, a, b, c⟩ := s; exact ih i b a c
      · exact ⟨n, pos, h, fun i a b c => s ⟨i, a, b, c⟩⟩
  obtain ⟨n, a, b⟩ := ex; exact main n a b

theorem inverse (odd : p % 2 = 1) (g : Signed p) {u : Nat} (hu : u % p ≠ 0) : ∃ v, (u*v) % p = 1 % p := by
  obtain ⟨j, hj⟩ := g u hu
  obtain ⟨l, hl, q, e⟩ := pow_one odd j
  have pw : 2^j * 2^(l-j) = 1 + p*q := by rw [← Nat.pow_add, show j + (l-j) = l by omega, e]
  rcases hj with h | h
  · exact ⟨2^(l-j), by rw [Nat.mul_mod, ← h, ← Nat.mul_mod, pw, Nat.add_mul_mod_self_left]⟩
  · obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h
    obtain ⟨p', rfl⟩ : ∃ p', p = p'+1 := ⟨p-1, by omega⟩
    refine ⟨p' * 2^(l-j), ?_⟩
    have e1 : (p'+1)*(m*2^(l-j)) = 1 + (p'+1)*q + u*2^(l-j) := by rw [← Nat.mul_assoc, ← hm, Nat.add_mul, pw]
    have e2 : u*(p'*2^(l-j)) + u*2^(l-j) = (p'+1)*(u*2^(l-j)) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_left_comm]
    have e3 : u*(p'*2^(l-j)) + (p'+1)*(m*2^(l-j)) = 1 + (p'+1)*(q + u*2^(l-j)) := by rw [Nat.mul_add]; omega
    rw [← Nat.add_mul_mod_self_left (u*(p'*2^(l-j))) (p'+1) (m*2^(l-j)), e3, Nat.add_mul_mod_self_left]

theorem dvd_cancel (odd : p % 2 = 1) (p1 : 1 < p) (g : Signed p) {u r : Nat} (hu : u % p ≠ 0) (h : p ∣ r*u) : p ∣ r := by
  obtain ⟨v, hv⟩ := inverse odd g hu
  rw [Nat.mod_eq_of_lt p1] at hv
  have e := Nat.div_add_mod (u*v) p
  rw [hv] at e
  have h2 : p ∣ r*(u*v) := by rw [← Nat.mul_assoc]; exact Nat.dvd_mul_right_of_dvd h v
  rw [← e, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm] at h2
  exact (Nat.dvd_add_right (Nat.dvd_mul_right _ _)).1 h2

/-- the shortest `q` with `2^q = 1` modulo `p`; for `E ≠ 0` also `2^q ≠ 1` modulo `p^2` -/
structure Base (p q E : Nat) : Prop where
  pos : 0 < q
  one : ∃ u, 2^q = 1 + p*u ∧ (E = 0 ∨ u % p ≠ 0)
  least : ∀ i, 2^i % p = 1 → i % q = 0

theorem base {E : Nat} (odd : p % 2 = 1) (p1 : 1 < p) (w : E = 0 ∨ ∃ i, 2^i % p = 1 ∧ 2^i % p^2 ≠ 1) : ∃ q, Base p q E := by
  obtain ⟨q, q0, h1, least⟩ := order odd
  rw [Nat.mod_eq_of_lt p1] at h1 least
  have lst : ∀ i, 2^i % p = 1 → i % q = 0 := fun i hi => by
    refine Classical.byContradiction fun ne => least (i % q) (by omega) (Nat.mod_lt _ q0) ?_
    have e := Nat.div_add_mod i q
    have : 2^i % p = 2^(i%q) % p := by
      conv => lhs; rw [← e, Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod, h1, Nat.one_pow, Nat.mod_eq_of_lt p1, Nat.one_mul, Nat.mod_mod]
    rw [← this, hi]
  refine ⟨q, q0, ⟨2^q/p, ?_, w.imp id fun ⟨i, f, w⟩ c' => w ?_⟩, lst⟩
  · have := Nat.div_add_mod (2^q) p; omega
  · obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero c'
    have e := Nat.div_add_mod (2^q) p
    rw [h1, hu, ← Nat.mul_assoc, ← Nat.pow_two] at e
    obtain ⟨d, hd⟩ := Nat.dvd_of_mod_eq_zero (lst _ f)
    have big : 1 < p^2 := by rw [Nat.pow_two]; exact Nat.lt_of_lt_of_le p1 (Nat.le_mul_of_pos_left p (by omega))
    rw [hd, Nat.pow_mul, ← e, Nat.pow_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt big, Nat.one_pow, Nat.mod_eq_of_lt big]

/-- `2^(q p^r)` is `1` modulo `p^(r+1)` and no further -/
theorem Base.exact {q E : Nat} (b : Base p q E) (odd : p % 2 = 1) (r : Nat) : ∃ u, 2^(q*p^r) = 1 + p^(r+1)*u ∧ (E = 0 ∨ u % p ≠ 0) := by
  induction r with
  | zero => simpa using b.one
  | succ r ih =>
    obtain ⟨u, h, hu⟩ := ih
    obtain ⟨v, hv⟩ := lift_pow odd (by omega) h
    exact ⟨u + p*v, by rw [Nat.pow_succ, ← Nat.mul_assoc, hv], hu.imp id fun h => by rwa [Nat.add_mul_mod_self_left]⟩

/-- the powers `2^(q r)`, `r < p^e`, are different modulo `p^(e+1)` -/
theorem Base.order {q E : Nat} (b : Base p q E) (odd : p % 2 = 1) (p1 : 1 < p) (g : Signed p) (e : Nat) (he : e ≤ E) :
    ∀ r, p^(e+1) ∣ 2^(q*r) - 1 → p^e ∣ r := by
  induction e with
  | zero => intro r _; simp
  | succ e ih =>
    intro r h
    obtain ⟨r', rfl⟩ := ih (by omega) r (Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) h)
    obtain ⟨u, hu, un⟩ := b.exact odd e
    obtain ⟨T, B, h1, _⟩ := binom2 (p^(e+1)*u) r'
    rw [← Nat.mul_assoc, Nat.pow_mul, hu, h1] at h
    have e1 : 1 + r'*(p^(e+1)*u) + p^(e+1)*u*(p^(e+1)*u)*T - 1 = p^(e+1)*(r'*u + p*(p^e*u*u*T)) := by
      rw [Nat.add_assoc, Nat.add_sub_cancel_left]
      simp only [Nat.pow_succ, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [e1, Nat.pow_succ p (e+1)] at h
    have h2 := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by omega)) h
    have h3 := dvd_cancel odd p1 g (un.resolve_left (by omega)) ((Nat.dvd_add_left (Nat.dvd_mul_right _ _)).1 h2)
    rw [Nat.pow_succ]; exact Nat.mul_dvd_mul_left _ h3

/-- modulo `N`, every number that `p` does not divide is a power of two or minus a power of two; here for integers -/
def SignedOff (p N : Nat) : Prop := ∀ z : Int, ¬ (p:Int) ∣ z → ∃ j, (N:Int) ∣ z - 2^j ∨ (N:Int) ∣ z + 2^j

theorem signed_lift {q E : Nat} (b : Base p q E) (odd : p % 2 = 1) (p1 : 1 < p) (g : Signed p) (e : Nat) (he : e ≤ E) : SignedOff p (p^(e+1)) := by
  induction e with
  | zero =>
    intro z hz
    have n0 := Int.emod_nonneg z (show (p:Int) ≠ 0 by omega)
    have lt := Int.emod_lt_of_pos z (show (0:Int) < p by omega)
    have em := Int.emod_add_mul_ediv z p
    obtain ⟨j, h⟩ := g (z % p).toNat (fun c' => hz (by
      rw [Nat.mod_eq_of_lt (by omega)] at c'; exact Int.dvd_of_emod_eq_zero (by omega)))
    refine ⟨j, ?_⟩
    rw [Nat.zero_add, Nat.pow_one]
    rcases h with h | h
    · left
      have := congrArg (Nat.cast (R := Int)) h
      rw [Int.natCast_emod, Int.natCast_emod, Int.toNat_of_nonneg n0, Int.emod_emod] at this
      have := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 this.symm)
      rwa [Int.natCast_pow] at this
    · right
      have := Int.natCast_dvd_natCast.2 (Nat.dvd_of_mod_eq_zero h)
      rw [Int.natCast_add, Int.toNat_of_nonneg n0, Int.natCast_pow] at this
      have := Int.dvd_add this (Int.dvd_mul_right (p:Int) (z/p))
      rwa [show (((2:Nat):Int)^j + z % p + p*(z/p)) = z + 2^j by show (2:Int)^j + _ + _ = _; omega] at this
  | succ e ih =>
    -- it is enough to improve `z = 2^j` modulo `p^(e+1)` to `z = 2^j'` modulo `p^(e+2)`
    have up : ∀ z : Int, ∀ j, ((p^(e+1) : Nat):Int) ∣ z - 2^j → ∃ j', ((p^(e+1+1) : Nat):Int) ∣ z - 2^j' := by
      intro z j ⟨t, ht⟩
      obtain ⟨u, hu, un⟩ := b.exact odd e
      have un' : (2^j*u) % p ≠ 0 := fun c' => un.resolve_left (by omega) (Nat.mod_eq_zero_of_dvd ((coprime_two_pow odd j).dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero c')))
      obtain ⟨v, hv⟩ := inverse odd g un'
      have n0 := Int.emod_nonneg t (show (p:Int) ≠ 0 by omega)
      -- `s` solves `2^j u s = t` modulo `p`
      let s := v * (t % p).toNat
      have sol : ∃ w : Int, t = ((2^j*u*s : Nat):Int) + p*w := by
        have k1 : (2^j*u*s) % p = (t % p).toNat % p := by
          show (2^j*u*(v*(t % p).toNat)) % p = _
          rw [← Nat.mul_assoc, Nat.mul_mod, hv, ← Nat.mul_mod, Nat.one_mul]
        have k2 := congrArg (Nat.cast (R := Int)) k1
        rw [Int.natCast_emod, Int.natCast_emod, Int.toNat_of_nonneg n0, Int.emod_emod] at k2
        obtain ⟨w, hw⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 k2.symm)
        exact ⟨w, by omega⟩
      obtain ⟨w, hw⟩ := sol
      obtain ⟨T, B, b1, _⟩ := binom2 (p^(e+1)*u) s
      refine ⟨j + q*p^e*s, w - ((2^j*p^e*u*u*T : Nat):Int), ?_⟩
      have x1 : 2^(j+q*p^e*s) = 2^j + p^(e+1)*(2^j*u*s) + p^(e+1+1)*(2^j*p^e*u*u*T) := by
        rw [Nat.pow_add, Nat.pow_mul 2 (q*p^e), hu, b1]
        generalize s = s
        simp only [Nat.pow_succ, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have x2 := congrArg (Nat.cast (R := Int)) x1
      rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul (p^(e+1)), Int.natCast_mul (p^(e+1+1)), Int.natCast_pow, Int.natCast_pow] at x2
      have x3 : ((p^(e+1) : Nat):Int)*t = ((p^(e+1) : Nat):Int)*((2^j*u*s : Nat):Int) + ((p^(e+1+1) : Nat):Int)*w := by
        rw [hw, Int.mul_add, Nat.pow_succ p (e+1), Int.natCast_mul (p^(e+1)) p, Int.mul_assoc]
      rw [Int.mul_sub]
      change (2:Int)^(j+q*p^e*s) = (2:Int)^j + _ + _ at x2
      omega
    intro z hz
    obtain ⟨j, h | h⟩ := ih (by omega) z hz
    · obtain ⟨j', h'⟩ := up z j h; exact ⟨j', Or.inl h'⟩
    · obtain ⟨j', h'⟩ := up (-z) j (by rw [show -z - 2^j = -(z + 2^j) by omega]; exact Int.dvd_neg.2 h)
      exact ⟨j', Or.inr (by rw [show z + 2^j' = -(-z - 2^j') by omega]; exact Int.dvd_neg.2 h')⟩

section
variable {q E : Nat}

theorem Base.class (b : Base p q E) (s : Nat) : ∃ m : Nat, 2^(q*s) = 1 + p*m := by
  obtain ⟨u, hu, _⟩ := b.one
  obtain ⟨T, _, h, _⟩ := binom2 (p*u) s
  refine ⟨s*u + u*(p*u)*T, ?_⟩
  rw [Nat.pow_mul, hu, h]; simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.add_assoc]

/-- a shift of the exponent by a multiple of `q` keeps the class modulo `p` -/
theorem Base.shift (b : Base p q E) (i s : Nat) : (p:Int) ∣ (2:Int)^(i+q*s) - 2^i := by
  obtain ⟨m, hm⟩ := b.class s
  refine ⟨((2^i*m : Nat):Int), ?_⟩
  have := congrArg (Nat.cast (R := Int)) (show 2^(i+q*s) = 2^i + p*(2^i*m) by rw [Nat.pow_add, hm, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm])
  rw [Int.natCast_add, Int.natCast_mul p, Int.natCast_pow, Int.natCast_pow] at this
  change (2:Int)^(i+q*s) = (2:Int)^i + _ at this
  omega

theorem dvd_pow_sub {M i k : Nat} (h : (M:Int) ∣ (2:Int)^(i+k) - 2^i) (cop : Nat.Coprime M (2^i)) : M ∣ 2^k - 1 := by
  refine cop.dvd_of_dvd_mul_left ?_
  rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add, ← Int.natCast_dvd_natCast, Int.natCast_sub (Nat.pow_le_pow_right (by decide) (by omega)), Int.natCast_pow, Int.natCast_pow]
  exact h

theorem Base.same (b : Base p q E) (odd : p % 2 = 1) (p1 : 1 < p) {i j : Nat} (h : (p:Int) ∣ (2:Int)^i - 2^j) : i % q = j % q := by
  have main : ∀ i k, (p:Int) ∣ (2:Int)^(i+k) - 2^i → (i+k) % q = i % q := fun i k h => by
    obtain ⟨w, hw⟩ := dvd_pow_sub h (coprime_two_pow odd i)
    have pos : 0 < 2^k := Nat.pow_pos (by decide)
    obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero (b.least k (by rw [show 2^k = 1 + p*w by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p1]))
    rw [hm, Nat.add_mul_mod_self_left]
  rcases Nat.le_total j i with l | l
  · have := main j (i-j) (by rwa [show j + (i-j) = i by omega]); rwa [show j + (i-j) = i by omega] at this
  · have := main i (j-i) (by rw [show i + (j-i) = j by omega, show (2:Int)^j - 2^i = -(2^i - 2^j) by omega]; exact Int.dvd_neg.2 h)
    rw [show i + (j-i) = j by omega] at this; exact this.symm

/-- the powers `2^(i + q r)`, `r < p^E`, are different modulo `p^(E+1)` -/
theorem Base.inj (b : Base p q E) (odd : p % 2 = 1) (p1 : 1 < p) (g : Signed p) (i : Nat) {r s : Nat} (hr : r < p^E) (hs : s < p^E)
    (h : ((p^(E+1) : Nat):Int) ∣ (2:Int)^(i+q*r) - 2^(i+q*s)) : r = s := by
  have cop : ∀ m, Nat.Coprime (p^(E+1)) (2^m) := fun m => Nat.Coprime.pow_left _ (coprime_two_pow odd m)
  have main : ∀ r k, r + k < p^E → ((p^(E+1) : Nat):Int) ∣ (2:Int)^(i+q*(r+k)) - 2^(i+q*r) → k = 0 := fun r k lt h => by
    have := b.order odd p1 g E (Nat.le_refl E) k (dvd_pow_sub (i := i+q*r) (by rwa [Nat.mul_add, ← Nat.add_assoc] at h) (cop _))
    rcases Nat.eq_zero_or_pos k with z | z
    · exact z
    · have := Nat.le_of_dvd z this; omega
  rcases Nat.le_total s r with l | l
  · have := main s (r-s) (by omega) (by rwa [show s + (r-s) = r by omega]); omega
  · have := main r (s-r) (by omega) (by
      rw [show r + (s-r) = s by omega, show (2:Int)^(i+q*s) - 2^(i+q*r) = -(2^(i+q*r) - 2^(i+q*s)) by omega]; exact Int.dvd_neg.2 h)
    omega
end

/-- a check that ends: enough residues, no small power that is `1` -/
def signedCheck (p : Nat) : Bool := (List.range p).all fun y => y == 0 || (List.range p).any fun j => 2^j % p == y || (2^j + y) % p == 0

theorem signed_of_check {p : Nat} (pos : 0 < p) (h : signedCheck p = true) : Signed p := fun y hy => by
  have := List.all_eq_true.1 h (y % p) (List.mem_range.2 (Nat.mod_lt _ pos))
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at this
  rcases this with c' | ⟨j, _, e | e⟩
  · exact (hy c').elim
  · exact ⟨j, Or.inl e⟩
  · exact ⟨j, Or.inr (by rw [Nat.add_mod, Nat.mod_mod] at e; rwa [Nat.add_mod])⟩

theorem small_powers {p a A : Nat} (ha : a ≤ A) (h : (List.range (2*A)).all (fun i => 2^(i+1) % p != 1) = true) : ∀ i, 0 < i → i ≤ 2*a → 2^i % p ≠ 1 :=
  fun i i0 hi => by
    have := List.all_eq_true.1 h (i-1) (List.mem_range.2 (by omega))
    rw [show i - 1 + 1 = i by omega] at this; simpa using this

/-! ### Sums over a residue class and over a triangle -/

theorem sum_list (f : Nat → Nat) (n : Nat) : sum f n = (((List.range n).map Int.ofNat).map fun a => f a.toNat).sum := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ← ih]; simp [sum]

theorem sum_ext {f g : Nat → Nat} {n : Nat} (h : ∀ t, t < n → f t = g t) : sum f n = sum g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, sum, ih (fun t a => h t (by omega)), h n (by omega)]

theorem sum_mul (f : Nat → Nat) (m n : Nat) : sum (fun t => m * f t) n = m * sum f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, sum, ih, Nat.mul_add]

theorem sum_swap (f : Nat → Nat → Nat) (m n : Nat) : sum (fun s => sum (f s) n) m = sum (fun r => sum (fun s => f s r) m) n := by
  induction m with
  | zero => simp only [sum]; induction n with
    | zero => rfl
    | succ n ih => simp [sum, ← ih]
  | succ m ih => rw [sum, ih, ← sum_add]; exact sum_congr (fun _ => rfl) n

/-- **A residue class is counted once.** If `φ 0, …, φ (n-1)` stand in the class `z` modulo `p` and are different modulo `p n`, the sum of a function with period `p n`
over them is its sum over the class. -/
theorem class_sum {p n : Nat} (hn : 0 < n) {g : Int → Nat} (per : ∀ y q : Int, g (y + ((p*n : Nat):Int)*q) = g y) {φ : Nat → Int} {z : Int}
    (cl : ∀ r, ∃ t : Int, φ r = z + p*t) (inj : ∀ r, r < n → ∀ s, s < n → ((p*n : Nat):Int) ∣ φ r - φ s → r = s) :
    sum (fun r => g (φ r)) n = sum (fun t => g (z + p*(t:Int))) n := by
  obtain ⟨τ, hτ⟩ := Classical.axiomOfChoice cl
  have pos : (0:Int) < n := by omega
  let f : Int → Int := fun a => τ a.toNat % n
  have mem : ∀ a, a ∈ (List.range n).map Int.ofNat ↔ 0 ≤ a ∧ a < n := fun a => by
    constructor
    · intro h; obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h; have := List.mem_range.1 hb
      exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 this⟩
    · intro h; exact List.mem_map.2 ⟨a.toNat, List.mem_range.2 (by omega), Int.toNat_of_nonneg h.1⟩
  have pm := perm_map (l := (List.range n).map Int.ofNat) (f := f) (nodup_map_of_inj _ List.nodup_range fun a _ b _ h => Int.ofNat.inj h)
    (fun a _ => (mem _).2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ pos⟩) (fun a ha b hb e => by
      have ha := (mem a).1 ha; have hb := (mem b).1 hb
      obtain ⟨w, hw⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 (show τ a.toNat % n = τ b.toNat % n from e))
      have := inj a.toNat (by omega) b.toNat (by omega) ⟨w, by
        rw [hτ, hτ, Int.natCast_mul, Int.mul_assoc, ← hw, Int.mul_sub]; omega⟩
      omega)
  rw [sum_list, sum_list, ← (pm.map fun a => g (z + p*((a.toNat : Nat):Int))).sum_nat]
  congr 1
  rw [List.map_map (g := fun a => g (z + p*((a.toNat : Nat):Int))) (f := f)]
  refine List.map_congr_left fun a ha => ?_
  show g (φ a.toNat) = g (z + p*(((f a).toNat : Nat):Int))
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), hτ]
  have e := Int.emod_add_mul_ediv (τ a.toNat) n
  rw [← per (z + p*(τ a.toNat % n)) (τ a.toNat / n)]
  congr 1
  rw [Int.natCast_mul, Int.mul_assoc, Int.add_assoc, ← Int.mul_add, e]

theorem sum_window {G : Nat → Nat} (n m : Nat) : sum (fun d => G (m+1+d)) n + G m = sum (fun d => G (m+d)) n + G (m+n) := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum, sum]; rw [show m+1+n = m+(n+1) by omega]; omega

/-- **The triangle.** A square table (periodic in `r`) whose rows, columns and diagonals all have the same even sum has an even sum below the diagonal, if its size is odd. -/
theorem triangle {U : Nat → Nat → Nat} {n T : Nat} (odd : n % 2 = 1) (even : T % 2 = 0) (per : ∀ s r, U s (r+n) = U s r)
    (row : ∀ s, sum (U s) n = T) (column : ∀ r, sum (fun s => U s r) n = T) (diag : ∀ d, sum (fun s => U s (s+d)) n = T) :
    sum (fun s => sum (U s) (s+1)) n % 2 = 0 := by
  have w1 : ∀ s m, sum (fun d => U s (m+d)) n = T := fun s m => by
    induction m with
    | zero => rw [← row s]; exact sum_congr (fun d => by rw [Nat.zero_add]) n
    | succ m ih => have := sum_window (G := U s) n m; rw [per, ih] at this; omega
  have w2 : ∀ s m, sum (fun d => U s (m+d) * (m+d)) n = sum (fun r => U s r * r) n + n * sum (U s) m := fun s m => by
    induction m with
    | zero => simp only [sum, Nat.mul_zero, Nat.add_zero]; exact sum_congr (fun d => by rw [Nat.zero_add]) n
    | succ m ih =>
      have := sum_window (G := fun r => U s r * r) n m
      simp only [per] at this
      rw [ih, Nat.mul_add] at this
      rw [sum, Nat.mul_add, Nat.mul_comm n (U s m)]; omega
  -- the weighted sum over the table, in two ways
  have t1 : sum (fun s => sum (fun d => U s (s+d) * (s+d)) n) n = sum (fun r => T*r) n + n * sum (fun s => sum (U s) s) n := by
    rw [sum_congr (fun s => w2 s s), sum_add, sum_mul, sum_swap]
    congr 1
    refine sum_congr (fun r => ?_) n
    rw [sum_congr (fun s => Nat.mul_comm (U s r) r), sum_mul, column, Nat.mul_comm]
  have t2 : sum (fun s => sum (fun d => U s (s+d) * (s+d)) n) n = sum (fun s => T*s) n + sum (fun d => T*d) n := by
    have : ∀ s, sum (fun d => U s (s+d) * (s+d)) n = T*s + sum (fun d => d * U s (s+d)) n := fun s => by
      rw [sum_congr (g := fun d => s * U s (s+d) + d * U s (s+d)) (fun d => by rw [Nat.mul_add, Nat.mul_comm _ s, Nat.mul_comm _ d]), sum_add, sum_mul, w1, Nat.mul_comm]
    rw [sum_congr this, sum_add, sum_swap]
    congr 1
    refine sum_congr (fun d => ?_) n
    rw [sum_mul, diag, Nat.mul_comm]
  have key : n * sum (fun s => sum (U s) s) n = T * sum (fun d => d) n := by rw [← sum_mul (fun d => d) T]; omega
  have low : sum (fun s => sum (U s) s) n % 2 = 0 := by
    have e1 : (n * sum (fun s => sum (U s) s) n) % 2 = sum (fun s => sum (U s) s) n % 2 := by rw [Nat.mul_mod, odd, Nat.one_mul, Nat.mod_mod]
    have e2 : (T * sum (fun d => d) n) % 2 = 0 := by rw [Nat.mul_mod, even, Nat.zero_mul]
    rw [← e1, key, e2]
  have e : sum (fun s => sum (U s) (s+1)) n = sum (fun s => sum (U s) s) n + T := by
    rw [show (fun s => sum (U s) (s+1)) = fun s => sum (U s) s + U s s from rfl, sum_add]
    congr 1
    rw [← diag 0]
    exact sum_congr (fun s => by rw [Nat.add_zero]) n
  omega

/-- if all `n` terms are odd and `n` is odd, the sum is odd -/
theorem sum_odd {f : Nat → Nat} {n : Nat} (h : ∀ s, s < n → f s % 2 = 1) : sum f n % 2 = n % 2 := by
  induction n with
  | zero => rfl
  | succ n ih => have := ih (fun s a => h s (by omega)); have := h n (by omega); rw [sum]; omega

theorem sum_single {h : Nat → Nat} {i0 : Nat} (z : ∀ i, i ≠ i0 → h i = 0) (n : Nat) : sum h n = if i0 < n then h i0 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum, ih]
    by_cases e : i0 < n
    · rw [ite_eq_left e, ite_eq_left (by omega), z n (by omega), Nat.add_zero]
    · by_cases e' : n = i0
      · subst e'; rw [ite_eq_right e, ite_eq_left (by omega)]; omega
      · rw [ite_eq_right e, ite_eq_right (by omega), z n e']

theorem sum_append (h : Nat → Nat) (m l : Nat) : sum h (m+l) = sum h m + sum (fun i => h (m+i)) l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [← Nat.add_assoc, sum, ih, sum]; omega

/-- a sum whose terms sit at `i0, i0+q, i0+2q, …` -/
theorem sum_blocks {h : Nat → Nat} {i0 j q : Nat} (i0j : i0 < j) (jq : j ≤ q) (z : ∀ i, h i ≠ 0 → i % q = i0 % q) (s : Nat) :
    sum h (j + q*s) = sum (fun r => h (i0 + q*r)) (s+1) := by
  have near : ∀ m, m % q = j % q → ∀ i, i < q → h (m+i) ≠ 0 → m + i = m + (q - j + i0) := fun m hm i hi ne => by
    have e := z _ ne
    rw [Nat.add_mod, hm, ← Nat.add_mod] at e
    have e1 := Nat.div_add_mod (j+i) q; have e2 : i0 % q = i0 := Nat.mod_eq_of_lt (by omega)
    rw [e, e2] at e1
    have : (j+i)/q < 2 := Nat.div_lt_of_lt_mul (by omega)
    generalize (j+i)/q = w at this e1
    rcases (show w = 0 ∨ w = 1 by omega) with c' | c' <;> subst c' <;> omega
  induction s with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, sum, Nat.zero_add]
    have : ∀ i, i < j → h i ≠ 0 → i = i0 := fun i hi ne => by
      have := z i ne; rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    rw [sum_ext (g := fun i => if i = i0 then h i0 else 0) (fun i hi => by
      by_cases e : i = i0
      · subst e; simp
      · rw [ite_eq_right e]; exact Classical.byContradiction fun c' => e (this i hi c')), sum_single (i0 := i0) (fun i e => ite_eq_right e)]
    simp [i0j]
  | succ s ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, sum_append, ih, sum]
    congr 1
    have at0 : i0 + q*(s+1) = j + q*s + (q - j + i0) := by rw [Nat.mul_succ]; omega
    have md : (j + q*s) % q = j % q := by rw [Nat.add_mul_mod_self_left]
    show _ = h (i0 + q*(s+1))
    rw [at0, sum_ext (g := fun i => if i = q - j + i0 then h (j + q*s + (q-j+i0)) else 0) (fun i hi => by
      by_cases e : i = q - j + i0
      · subst e; simp
      · rw [ite_eq_right e]; exact Classical.byContradiction fun c' => e (by have := near _ md i hi c'; omega)),
      sum_single (i0 := q - j + i0) (fun i e => ite_eq_right e)]
    rw [ite_eq_left (show q - j + i0 < q by omega)]; simp

end Ruliology.CellularAutomata.Rule30PowerResidues
