module

public import Std
public import Ruliology.CellularAutomata.Rule30Diagonals
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Partial integer lifts of Rule 30 and transfer of diagonal periods

Tigran Nersissian, formalized with ChatGPT.

Four lifts of a single black cell have identical parity at every site.
The first three give forced Pascal, oriented Pascal and trinomial sums.
Rates.golden and Tri.tribonacci bound normalized polynomial residuals
in integer arithmetic. Smooth.orientedRatio compares consecutive central
values of the oriented lift to Fibonacci ratios.

Scale.logEquivalent gives two power inequalities expressing the asymptotic
growth of the full lift. Poly.noPoly rules out eventual linear recurrences
with polynomial integer coefficients for this lift. ControlRate.sameGrowth
gives a comparison with constant central parity for Rule 150.

At each cumulative period record, the least eventual period of a truncated
sum is six times the previous record times a power of two. At arbitrarily
deep records, truncated sums agree with the official center
through the truncation index and any positive eventual period of the sums
is arbitrarily large. This does not imply aperiodicity of the center.

The diagonal lemmas use a local subset of U2 to allow independent builds.
Left diagonal j is U2.D (j+2). The two extra positions are zero boundaries.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30PartialLifting

/-! ## Orbit and left diagonal records -/

namespace U2
def orbit (g : Bool → Bool → Bool → Bool) : Nat → Int → Bool
| 0, i => decide (i = 0)
| t+1, i => g (orbit g t (i-1)) (orbit g t i) (orbit g t (i+1))
def r30 (a b c : Bool) := a ^^ (b || c)
def r86 (a b c : Bool) := r30 c b a
theorem mirror (t : Nat) (i : Int) : orbit r86 t i = orbit r30 t (-i) := by
  induction t generalizing i with
  | zero => simp [orbit]
  | succ t ih =>
    simp only [orbit, r86, ih, show -(i+1) = -i-1 by omega, show -(i-1) = -i+1 by omega]
theorem outside (t : Nat) (i : Int) (h : i < -(t:Int)) : orbit r30 t i = false := by
  induction t generalizing i with
  | zero => simp [orbit, show i ≠ 0 by omega]
  | succ t ih => rw [orbit, ih _ (by omega), ih i (by omega), ih (i+1) (by omega)]; rfl
theorem edge (t : Nat) : orbit r30 t (-(t:Int)) = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [orbit, outside t _ (by omega), outside t _ (by omega),
      show -((t+1:Nat):Int)+1 = -(t:Int) by omega, ih]; rfl
theorem second (t : Nat) : orbit r30 (t+1) (-(t:Int)) = true := by
  rw [orbit, outside t _ (by omega), edge]; rfl
def Per (f : Nat → Bool) (p : Nat) := ∀ t, f (t+p) = f t
theorem double {f u : Nat → Bool} {p : Nat}
    (h : ∀ t, f (t+1) = (f t ^^ u t)) (hu : Per u p) :
    Per f (p+p) := by
  have inv (t : Nat) : (f (t+p) ^^ f t) = (f p ^^ f 0) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show t+1+p = t+p+1 by omega, h, h t, hu, ← ih]
      cases f (t+p) <;> cases f t <;> cases u t <;> rfl
  intro t
  have eq := (inv (t+p)).trans (inv t).symm
  rw [← Nat.add_assoc]
  cases a : f (t+p+p) <;> cases b : f (t+p) <;> cases c : f t <;> simp_all
theorem right (t : Nat) (i : Int) (h : i > t) : orbit r30 t i = false := by
  induction t generalizing i with
  | zero => simp [orbit,show i ≠ 0 by omega]
  | succ t ih => rw [orbit, ih _ (by omega), ih i (by omega), ih (i+1) (by omega)]; rfl
def D (j t : Nat) := orbit r86 t ((t:Int)+2-j)
theorem regrec (j t : Nat) :
    D (j+2) (t+1) = (D j t ^^ (D (j+1) t || D (j+2) t)) := by
  unfold D
  rw [orbit, r86, r30]
  congr 2 <;> try omega
  all_goals congr 1 <;> omega
theorem boundary (j t : Nat) (h : j < 2) : D j t = false := by
  unfold D; rw [mirror, outside _ _ (by omega)]
theorem leading (t : Nat) : D 2 t = true := by
  unfold D; rw [mirror, show -((t:Int)+2-((2:Nat):Int)) = -(t:Int) by omega, edge]

theorem active (u v w : Nat → Bool) (p t : Nat)
    (hu : ∀ i ≥ t, u (i+p) = u i) (hv : ∀ i ≥ t, v (i+p) = v i)
    (h : ∀ i, w (i+1) = (u i ^^ (v i || w i))) (r : v t = true) :
    ∀ k, w (t+1+k+p) = w (t+1+k) := by
  intro k
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    rw [show t+1+p=t+p+1 by omega,h,h t,hu _ (by omega),hv _ (by omega),r]
    simp
  | succ k ih =>
    rw [show t+1+(k+1)+p=t+1+k+p+1 by omega, ← Nat.add_assoc t.succ k 1,
        h, h (t+1+k),hu _ (by omega),hv _ (by omega),ih]

abbrev Pair := Nat → Bool × Bool
def pair (τ j : Nat) : Pair := fun t => (D j (τ+t),D (j+1) (τ+t))
def back (f : Pair) : Pair := fun t =>
  ((f (t+1)).2 ^^ ((f t).1 || (f t).2), (f t).1)
theorem prev (τ j : Nat) : back (pair τ (j+1)) = pair τ j := by
  funext t
  simp only [back,pair,← Nat.add_assoc,regrec]
  simp
theorem fixed (τ : Nat) : back (pair τ 0) = pair τ 0 := by
  funext t; simp [back,pair,boundary 0 _ (by decide),boundary 1 _ (by decide)]
theorem nonzero (τ j : Nat) : pair τ (j+1) ≠ pair τ 0 := by
  induction j with
  | zero =>
    intro h
    have e := congrArg Prod.snd (congrFun h 0)
    change D 2 (τ+0) = D 1 (τ+0) at e
    rw [leading,boundary _ _ (by decide)] at e; contradiction
  | succ j ih =>
    intro h; apply ih; rw [← prev τ (j+1), h, fixed]
theorem distinct (τ i j : Nat) (h : i < j) : pair τ i ≠ pair τ j := by
  induction i generalizing j with
  | zero => cases j with
    | zero => omega
    | succ j => exact Ne.symm (nonzero τ j)
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      intro e; apply ih j (by omega); rw [← prev τ i, ← prev τ j,e]
def code (f : Pair) : Nat → Nat
| 0 => 0
| n+1 => 4*code f n + 2*(f n).1.toNat + (f n).2.toNat
theorem small (f : Pair) (n : Nat) : code f n < 4^n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    rw [code,Nat.pow_succ]
    cases (f n).1 <;> cases (f n).2 <;> simp <;> omega
theorem decode (f g : Pair) (n : Nat) (h : code f n = code g n) :
    ∀ i < n, f i = g i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [code,code] at h
    have a : code f n = code g n ∧ f n = g n := by
      cases hf : f n with
      | mk x y =>
        cases hg : g n with
        | mk u v =>
          rw [hf,hg] at h
          cases x <;> cases y <;> cases u <;> cases v <;> simp_all only [Bool.toNat_true,Bool.toNat_false] <;> first | omega | exact ⟨by omega, trivial⟩
    intro i hi
    by_cases b : i = n
    · subst i; exact a.2
    exact ih a.1 i (by omega)
theorem capacity (n k : Nat) (f : Nat → Nat) (h : ∀ i < n, f i < k)
    (inj : ∀ i j, i < j → j < n → f i ≠ f j) : n ≤ k := by
  induction n generalizing f k with
  | zero => omega
  | succ n ih =>
    have a := h n (by omega)
    let g := fun i => if f i < f n then f i else f i - 1
    have b : n ≤ k-1 := by
      apply ih (k-1) g
      · intro i hi
        have := h i (by omega)
        have := inj i n hi (by omega)
        unfold g; split <;> omega
      · intro i j hij hj
        have u := inj i n (by omega) (by omega)
        have v := inj j n hj (by omega)
        have w := inj i j hij (by omega)
        unfold g; split <;> split <;> omega
    omega
theorem profile (m τ p : Nat) (hp : 0 < p)
    (h : ∀ j ≤ m+2, ∀ t, D j (τ+t+p) = D j (τ+t)) :
    m+2 ≤ 4^p := by
  apply capacity _ _ (fun j => code (pair τ j) p) (fun _ _ => small _ _)
  intro i j hij hj e
  apply distinct τ i j hij
  funext t
  have shift (k : Nat) (hk : k < m+2) (s : Nat) : pair τ k (s+p) = pair τ k s := by
    unfold pair
    rw [← Nat.add_assoc, h k (by omega), h (k+1) (by omega)]
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t < p
    · exact decode _ _ p e t ht
    · have a := ih (t-p) (by omega)
      have b := shift i (by omega) (t-p)
      have c := shift j hj (t-p)
      rw [Nat.sub_add_cancel (by omega)] at b c
      exact b.trans (a.trans c.symm)

def Tail (f : Nat → Bool) (p : Nat) := ∃ τ, ∀ t ≥ τ, f (t+p) = f t
theorem multiple {f : Nat → Bool} {p : Nat} (h : Tail f p) (k : Nat) :
    Tail f (p*k) := by
  obtain ⟨τ,h⟩ := h
  refine ⟨τ,fun t ht => ?_⟩
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,h _ (by omega),ih]

theorem common (n p : Nat) (h : ∀ i ≤ n, Tail (D i) p) :
    ∃ τ, ∀ i ≤ n, ∀ t, D i (τ+t+p) = D i (τ+t) := by
  induction n with
  | zero =>
    obtain ⟨τ,hτ⟩ := h 0 (by omega)
    refine ⟨τ,?_⟩
    intro i hi t
    have : i = 0 := by omega
    subst i; apply hτ; omega
  | succ n ih =>
    obtain ⟨s,a⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨τ,b⟩ := h (n+1) (by omega)
    refine ⟨s+τ,?_⟩
    intro i hi t
    by_cases q : i = n+1
    · subst i; apply b; omega
    rw [Nat.add_assoc s τ t]; exact a i (by omega) _
theorem drive {u v w : Nat → Bool} {p : Nat} (hu : Tail u p) (hv : Tail v p)
    (recw : ∀ i, w (i+1) = (u i ^^ (v i || w i))) : Tail w (p*2) := by
  obtain ⟨s,hs⟩ := hu
  obtain ⟨r,hr⟩ := hv
  let τ := s+r
  by_cases a : ∃ t ≥ τ, v t = true
  · obtain ⟨t,ht,atv⟩ := a
    apply multiple
    have e := active u v w p t (fun i hi => hs i (by unfold τ at ht; omega))
      (fun i hi => hr i (by unfold τ at ht; omega)) recw atv
    refine ⟨t+1,?_⟩
    intro i hi
    have b := e (i-(t+1))
    rw [Nat.add_sub_of_le hi] at b
    exact b
  · have off (i : Nat) : v (τ+i) = false := by
      cases h : v (τ+i) with
      | false => rfl
      | true => exact False.elim (a ⟨_,by omega,h⟩)
    have e : Per (fun i => w (τ+i)) (p+p) := by
      apply double (u := fun i => u (τ+i))
      · intro i; rw [← Nat.add_assoc,recw,off]; simp [Bool.xor_comm]
      · intro i; dsimp; rw [← Nat.add_assoc]; apply hs; unfold τ; omega
    refine ⟨τ,?_⟩
    intro t ht
    have b := e (t-τ)
    dsimp at b
    rw [← Nat.add_assoc, Nat.add_sub_of_le ht] at b
    rw [Nat.mul_two]; exact b
theorem periodic86 (j : Nat) : Tail (D j) (2^j) ∧ Tail (D (j+1)) (2^j) := by
  induction j with
  | zero =>
    constructor <;> exact ⟨0,fun i _ => by rw [boundary _ _ (by decide),boundary _ _ (by decide)]⟩
  | succ j ih =>
    rw [Nat.pow_succ]
    exact ⟨multiple ih.2 2,drive ih.1 ih.2 (regrec j)⟩
theorem first86 (t : Nat) : D 3 (t+1) = true := by
  rw [regrec 1, boundary 1 _ (by decide),leading]; rfl
def Least (f : Nat → Bool) (p : Nat) :=
  0 < p ∧ Tail f p ∧ ∀ q, 0 < q → Tail f q → p ≤ q
theorem least_exists {f : Nat → Bool} (p : Nat) (hp : 0 < p) (e : Tail f p) :
    ∃ q, Least f q := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases h : ∃ q < p, 0 < q ∧ Tail f q
    · obtain ⟨q,a,b,c⟩ := h; exact ih q a b c
    exact ⟨p,hp,e,fun q hq t => Nat.le_of_not_gt (fun lt => h ⟨q,lt,hq,t⟩)⟩
theorem least_dvd {f : Nat → Bool} {p q : Nat} (h : Least f p) (e : Tail f q) :
    p ∣ q := by
  apply Nat.dvd_of_mod_eq_zero
  have a := Nat.mod_lt q h.1
  by_cases b : q%p = 0
  · exact b
  obtain ⟨s,u⟩ := multiple h.2.1 (q/p)
  obtain ⟨t,v⟩ := e
  apply False.elim
  apply Nat.not_le_of_lt a
  apply h.2.2 _ (by omega)
  refine ⟨s+t,?_⟩
  intro i hi
  rw [← u (i+q%p) (by omega),Nat.add_assoc,Nat.mod_add_div,v _ (by omega)]
theorem dyadic {p : Nat} (n : Nat) (h : p ∣ 2^n) : ∃ k, p = 2^k := by
  induction n generalizing p with
  | zero =>
    rw [Nat.pow_zero] at h
    exact ⟨0,Nat.eq_one_of_dvd_one h⟩
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_comm] at h
    obtain ⟨q,e⟩ := h
    by_cases a : p%2 = 0
    · have hp : p = 2*(p/2) := by omega
      rw [hp,Nat.mul_assoc] at e
      obtain ⟨k,b⟩ := ih (p := p/2) ⟨q,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e⟩
      exact ⟨k+1,by rw [hp,b,Nat.pow_succ,Nat.mul_comm]⟩
    · have eq := congrArg (fun x : Nat => x%2) e
      change 2*2^n % 2 = p*q % 2 at eq
      rw [Nat.mul_mod p q, Nat.mul_mod_right] at eq
      rw [show p%2 = 1 by omega,Nat.one_mul,Nat.mod_mod] at eq
      have hq : q = 2*(q/2) := by omega
      rw [hq,Nat.mul_left_comm] at e
      exact ih ⟨q/2,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e⟩
theorem least86 (j : Nat) : ∃ k, Least (D j) (2^k) := by
  obtain ⟨p,h⟩ := least_exists _ (Nat.pow_pos (by decide : 0 < 2)) (periodic86 j).1
  obtain ⟨k,e⟩ := dyadic j (least_dvd h (periodic86 j).1)
  exact ⟨k,e ▸ h⟩
noncomputable def exponent (j : Nat) := Classical.choose (least86 j)
theorem minimal (j : Nat) : Least (D j) (2^exponent j) := Classical.choose_spec (least86 j)
noncomputable def peak : Nat → Nat
| 0 => exponent 0
| j+1 => max (peak j) (exponent (j+1))
theorem dominates (j i : Nat) (h : i ≤ j) : exponent i ≤ peak j := by
  induction j with
  | zero => have e : i = 0 := by omega
            simp [e,peak]
  | succ j ih =>
    rw [peak]
    by_cases e : i = j+1
    · subst i; omega
    have := ih (by omega); omega
theorem shared (j i : Nat) (h : i ≤ j) : Tail (D i) (2^peak j) := by
  have a := multiple (minimal i).2.1 (2^(peak j-exponent i))
  rw [← Nat.pow_add,Nat.add_sub_of_le (dominates j i h)] at a
  exact a
noncomputable def Q (m : Nat) := 2^peak (m+2)
theorem profile_bound (m : Nat) : m+2 ≤ 4^Q m := by
  obtain ⟨τ,h⟩ := common _ _ (shared (m+2))
  exact profile m τ (Q m) (Nat.pow_pos (by decide)) h
theorem record (m : Nat) (h : Q m < Q (m+1)) : Q (m+1) = Q m * 2 := by
  have t := drive (shared (m+2) (m+1) (by omega)) (shared (m+2) (m+2) (by omega)) (regrec (m+1))
  have b := (minimal (m+1+2)).2.2 _ (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)) t
  unfold Q at *
  rw [peak.eq_2 (m+2)] at h ⊢
  cases Nat.le_total (exponent (m+2+1)) (peak (m+2)) with
  | inl a => rw [Nat.max_eq_left a] at h; omega
  | inr a =>
    rw [Nat.max_eq_right a] at h ⊢
    have lt : peak (m+2) < exponent (m+2+1) := by
      apply Nat.lt_of_le_of_ne a
      intro e; rw [e] at h; omega
    have z := Nat.pow_le_pow_right (by decide : 0 < 2) lt
    rw [Nat.pow_succ] at z
    exact Nat.le_antisymm b z
theorem infinitely_many_doublings (N : Nat) :
    ∃ m ≥ N, Q m < Q (m+1) ∧ Q (m+1) = Q m * 2 := by
  apply Classical.byContradiction
  intro hn
  have b (k : Nat) : Q (N+k) ≤ Q N := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      have h : Q (N+k+1) ≤ Q (N+k) := Nat.le_of_not_gt
        (fun a => hn ⟨N+k,by omega,a,record _ a⟩)
      exact Nat.le_trans h ih
  have e := Nat.pow_le_pow_right (by decide : 0 < 4) (b (4^Q N))
  have a := profile_bound (N+4^Q N)
  omega
end U2
namespace Newton
open U2
abbrev S := Nat → Bool
def plus (f g : S) : S := fun i => f i ^^ g i
def sh (f : S) : S := fun i => f (i+1)
theorem pure_tail {f : S} {p q : Nat} (hp : 0 < p) (h : Per f p) (t : Tail f q) : Per f q := by
  obtain ⟨τ,b⟩ := t
  have move (i k : Nat) : f (i+p*k) = f i := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,h,ih]
  intro i
  have l := Nat.mul_le_mul_right τ hp
  rw [← move (i+q) τ,show i+q+p*τ=i+p*τ+q by omega,b _ (by omega),move]
end Newton
namespace Visibility
open U2 Newton

theorem left (m t : Nat) : D (m+2) t = orbit r30 t ((m:Int)-t) := by
  unfold D
  rw [mirror]
  congr 1
  omega

theorem backward (i p : Nat) (a : Tail (D (i+1)) p) (b : Tail (D (i+2)) p) :
    Tail (D i) p := by
  obtain ⟨s,a⟩ := a
  obtain ⟨u,b⟩ := b
  refine ⟨s+u, fun t ht => ?_⟩
  have e := regrec i (t+p)
  rw [show t+p+1=t+1+p by omega,b _ (by omega),a _ (by omega),
      b _ (by omega),regrec] at e
  exact Bool.xor_left_inj.mp e.symm

theorem extendBack (j p : Nat) (a : Tail (D j) p) (b : Tail (D (j+1)) p) :
    ∀ i ≤ j+1, Tail (D i) p := by
  induction j with
  | zero =>
    intro i hi
    rcases show i=0 ∨ i=1 by omega with rfl|rfl <;> assumption
  | succ j ih =>
    intro i hi
    by_cases h : i=j+2
    · subst i; exact b
    exact ih (backward j p a b) a i (by omega)

theorem peak_le (j k : Nat) (h : ∀ i ≤ j, Tail (D i) (2^k)) : peak j ≤ k := by
  have aux (i : Nat) (hi : i ≤ j) : exponent i ≤ k := by
    have e := (minimal i).2.2 _ (Nat.pow_pos (by decide)) (h i hi)
    apply Classical.byContradiction; intro hk
    have a := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show k+1 ≤ exponent i by omega)
    rw [Nat.pow_succ] at a
    have : 0 < 2^k := Nat.pow_pos (by decide)
    omega
  induction j with
  | zero => exact aux 0 (by omega)
  | succ j ih =>
    rw [peak]
    exact Nat.max_le.mpr ⟨ (ih (fun i hi => h i (by omega)) (fun i hi => aux i (by omega))),
      (aux _ (by omega))⟩

theorem pair_exact (m : Nat) :
    peak (m+2) = max (exponent (m+1)) (exponent (m+2)) := by
  apply Nat.le_antisymm
  · let k := max (exponent (m+1)) (exponent (m+2))
    have liftP (i : Nat) (hi : exponent i ≤ k) : Tail (D i) (2^k) := by
      have e := multiple (minimal i).2.1 (2^(k-exponent i))
      rwa [← Nat.pow_add,Nat.add_sub_of_le hi] at e
    exact peak_le _ k (extendBack (m+1) _ (liftP _ (by unfold k; omega))
      (liftP (m+2) (by unfold k; omega)))
  exact Nat.max_le.mpr ⟨ (dominates _ _ (by omega)), (dominates _ _ (by omega))⟩

noncomputable def P (m : Nat) := 2^exponent (m+2)

theorem local_record (m : Nat) : Q (m+1) = max (P m) (P (m+1)) := by
  unfold Q P
  rw [pair_exact]
  rcases Nat.le_total (exponent (m+2)) (exponent (m+3)) with h|h
  · rw [Nat.max_eq_right h,Nat.max_eq_right (Nat.pow_le_pow_right (by decide : 0<2) h)]
  · rw [Nat.max_eq_left h,Nat.max_eq_left (Nat.pow_le_pow_right (by decide : 0<2) h)]

theorem pair_escape (B m : Nat) (h : 4^B < m+3) : B < P m ∨ B < P (m+1) := by
  have a := profile_bound (m+1)
  rw [local_record] at a
  apply Classical.byContradiction
  intro hn
  have b := Nat.pow_le_pow_right (by decide : 0 < 4)
    (show max (P m) (P (m+1)) ≤ B by omega)
  omega

theorem reset (m : Nat) (h : Q m < Q (m+1)) :
    ∃ T, ∀ t ≥ T, D (m+2) t = false := by
  obtain ⟨s,a⟩ := shared (m+2) (m+1) (by omega)
  obtain ⟨u,b⟩ := shared (m+2) (m+2) (by omega)
  refine ⟨s+u,fun t ht => ?_⟩
  cases e : D (m+2) t with
  | false => rfl
  | true =>
    have c : Tail (D (m+3)) (Q m) := by
      refine ⟨t+1,fun i hi => ?_⟩
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
      exact active _ _ _ _ t (fun j hj => a j (by omega))
        (fun j hj => b j (by omega)) (regrec (m+1)) e k
    have d : P (m+1) ≤ Q m := (minimal _).2.2 _ (Nat.pow_pos (by decide)) c
    have f : P m ≤ Q m := (minimal _).2.2 _ (Nat.pow_pos (by decide))
      (shared (m+2) _ (by omega))
    rw [local_record] at h
    omega

theorem infinitely_many_ones (N : Nat) : ∃ m ≥ N, P m = 1 := by
  obtain ⟨m,hm,h,_⟩ := infinitely_many_doublings N
  obtain ⟨s,a⟩ := reset m h
  have b : Tail (D (m+2)) 1 := ⟨s, fun i hi => by rw [a _ (by omega),a i hi]⟩
  exact ⟨m,hm,Nat.le_antisymm ((minimal _).2.2 1 (by decide) b) (minimal _).1⟩

/- A separate right-diagonal calculation for the center. -/
def C (t : Nat) := orbit r30 t 0
end Visibility

/-! ## Lift -/

namespace Lift
open U2
abbrev Rule := Nat → Nat → Nat → Nat
def bit (a : Nat) := decide (a%2=1)
def pas (a b c : Nat) := a+c+(bit b && !bit c).toNat
def side (a b c : Nat) := a+b+(bit c && !bit b).toNat
def tri (a b c : Nat) := a+b+c+(bit b && bit c).toNat
def full (a b c : Nat) := a+b+c+b*c
def Compatible (g : Rule) := ∀ a b c, bit (g a b c) = r30 (bit a) (bit b) (bit c)

theorem bit_add (a b : Nat) : bit (a+b) = (bit a ^^ bit b) := by
  unfold bit
  rw [Nat.add_mod]
  rcases show a%2=0 ∨ a%2=1 by omega with h|h <;>
    rcases show b%2=0 ∨ b%2=1 by omega with j|j <;> rw [h,j] <;> decide
theorem bit_bool (x : Bool) : bit x.toNat = x := by cases x <;> decide
theorem pas_ok : Compatible pas := by
  intro a b c
  simp only [pas,bit_add,bit_bool,r30]
  cases bit a <;> cases bit b <;> cases bit c <;> rfl
theorem side_ok : Compatible side := by
  intro a b c
  simp only [side,bit_add,bit_bool,r30]
  cases bit a <;> cases bit b <;> cases bit c <;> rfl
theorem tri_ok : Compatible tri := by
  intro a b c
  simp only [tri,bit_add,bit_bool,r30]
  cases bit a <;> cases bit b <;> cases bit c <;> rfl
theorem full_ok : Compatible full := by
  intro a b c
  have eq : b*c%2 = (bit b && bit c).toNat := by
    rw [Nat.mul_mod]
    unfold bit
    rcases show b%2=0 ∨ b%2=1 by omega with h|h <;>
      rcases show c%2=0 ∨ c%2=1 by omega with j|j <;> rw [h,j] <;> decide
  rw [← tri_ok]
  unfold full tri bit
  rw [Nat.add_mod (a+b+c) (b*c),eq,← Nat.add_mod_mod]
  simp [bit,Nat.add_mod]

def run (g : Rule) : Nat → Int → Nat
| 0,x => if x=0 then 1 else 0
| t+1,x => g (run g t (x-1)) (run g t x) (run g t (x+1))

theorem reduction (g : Rule) (h : Compatible g) (t : Nat) (x : Int) :
    bit (run g t x) = orbit r30 t x := by
  induction t generalizing x with
  | zero => by_cases a : x=0 <;> simp [run,orbit,a,bit]
  | succ t ih => rw [run,h,ih,ih,ih,orbit]

def X (t : Nat) := run full t 0
def Y (t : Nat) := run full t 1
theorem x_step (t : Nat) :
    X (t+1) = run full t (-1) + X t + Y t + X t * Y t := rfl
theorem y_step (t : Nat) :
    Y (t+1) = X t + Y t + run full t 2 + Y t * run full t 2 := rfl
theorem xpos (t : Nat) : 1 ≤ X t := by
  induction t with
  | zero => decide
  | succ t ih => rw [x_step]; omega
theorem ylb (t : Nat) : t ≤ Y t := by
  induction t with
  | zero => omega
  | succ t ih => rw [y_step]; have := xpos t; omega
theorem ratio (t : Nat) : X t * (t+1) ≤ X (t+1) := by
  have := Nat.mul_le_mul_left (X t) (ylb t)
  rw [Nat.mul_succ,x_step]; omega

def fib : Nat → Nat
| 0 => 0
| 1 => 1
| n+2 => fib (n+1)+fib n

theorem fib_lower (t : Nat) : 2^fib (t+1) ≤ X t+1 ∧ 2^fib t ≤ Y t+1 := by
  induction t with
  | zero => decide
  | succ t ih =>
    constructor
    · rw [fib,Nat.pow_add]
      apply Nat.le_trans (Nat.mul_le_mul ih.1 ih.2)
      rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,x_step]; omega
    · rw [y_step]; exact Nat.le_trans ih.1 (by omega)

theorem mono (n k : Nat) : X n ≤ X (n+k) := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [← Nat.add_assoc,x_step]; omega

def dot (n : Nat) : List Int → Int
| [] => 0
| a::cs => a * (X n : Int) + dot (n+1) cs
def norm (cs : List Int) := (cs.map Int.natAbs).sum

theorem bound (cs : List Int) (n k : Nat) (h : cs.length ≤ k+1) :
    (dot n cs).natAbs ≤ norm cs * X (n+k) := by
  induction cs generalizing n k with
  | nil => simp [dot]
  | cons a cs ih =>
    rw [dot,show norm (a::cs) = a.natAbs + norm cs by simp [norm],Nat.add_mul]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    apply Nat.add_le_add
    · rw [Int.natAbs_mul,Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ (mono n k)
    · cases k with
      | zero =>
        have e : cs=[] := List.eq_nil_of_length_eq_zero (by simp_all)
        simp [e,dot]
      | succ k =>
        rw [show n+(k+1)=n+1+k by omega]
        exact ih _ _ (by simp_all)

theorem no_recurrence (a : Int) (ha : a ≠ 0) (cs : List Int) (T : Nat) :
    ¬ ∀ n ≥ T, a * (X (n+cs.length) : Int) = dot n cs := by
  intro h
  let n := T+norm cs
  have e := congrArg Int.natAbs (h n (by unfold n; omega))
  rw [Int.natAbs_mul,Int.natAbs_natCast] at e
  have z : 1 ≤ a.natAbs := by omega
  have u := Nat.mul_le_mul_right (X (n+cs.length)) z
  rw [Nat.one_mul,e] at u
  cases cs with
  | nil => simp [dot] at u; have := xpos n; omega
  | cons b l =>
    rw [List.length_cons,← Nat.add_assoc] at u
    have v := Nat.le_trans u (bound (b::l) n l.length (by simp))
    have w := Nat.le_trans (ratio (n+l.length)) v
    rw [Nat.mul_comm (norm _) _] at w
    have := Nat.le_of_mul_le_mul_left w (xpos _)
    unfold n at this
    omega

theorem out (t : Nat) (x : Int) (h : (t:Int) < x) : run full t x = 0 := by
  induction t generalizing x with
  | zero => simp [run,show x ≠ 0 by omega]
  | succ t ih => rw [run,ih _ (by omega),ih x (by omega),ih _ (by omega)]; rfl

theorem fib_pos (m : Nat) : 1 ≤ fib (m+1) := by
  induction m with
  | zero => decide
  | succ m ih => rw [fib]; omega

theorem sum_bound (u v w d : Nat) (a : u+1 ≤ 2^d)
    (b : (v+1)*(w+1) ≤ 2^d) :
    full u v w + 1 ≤ 2^(d+1) := by
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at b
  rw [Nat.pow_succ]
  unfold full
  omega

theorem upper (t m : Nat) :
    run full t ((t:Int)-m)+1 ≤ 2^((t+1)*fib (m+1)) := by
  induction t generalizing m with
  | zero =>
    have h := Nat.pow_le_pow_right (by decide : 0<2) (fib_pos m)
    rw [run,Nat.one_mul]; split <;> omega
  | succ t ih =>
    have z := fib_pos m
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0<2)
      (show (t+1)*fib (m+1)+1 ≤ (t+1+1)*fib (m+1) by rw [Nat.succ_mul (t+1)]; omega))
    rw [run]
    apply sum_bound
    · rw [show (↑(t+1:Nat):Int)-m-1=(t:Int)-m by omega]
      exact ih m
    · cases m with
      | zero =>
        rw [out t _ (by omega),out t _ (by omega)]
        simp; exact Nat.pow_pos (by decide)
      | succ m =>
        rw [show (↑(t+1:Nat):Int)-↑(m+1:Nat)=(t:Int)-m by omega]
        cases m with
        | zero =>
          rw [out t ((t:Int)-↑(0:Nat)+1) (by omega),Nat.zero_add,Nat.mul_one]
          exact ih 0
        | succ m =>
          rw [show (t:Int)-↑(m+1:Nat)+1=(t:Int)-m by omega,
            fib.eq_3 (m+1),Nat.mul_add (t+1),Nat.pow_add]
          exact Nat.mul_le_mul (ih (m+1)) (ih m)

theorem sandwich (t : Nat) : 2^fib (t+1) ≤ X t+1 ∧
    X t+1 ≤ 2^((t+1)*fib (t+1)) := by
  have a := upper t t
  rw [Int.sub_self] at a
  exact ⟨(fib_lower t).1,a⟩

end Lift

/-! ## Pascal -/

namespace Pascal
open U2 Lift

def loc (s t k : Nat) : Int := 2*(k:Int) - t + s
def cell (s t k : Nat) := run pas t (loc s t k)
def src (s t k : Nat) := (orbit r30 t (loc s (t+1) k) &&
  !orbit r30 t (loc s (t+1) k + 1)).toNat

theorem outside (t : Nat) (x : Int) (h : x < -(t:Int) ∨ (t:Int) < x) :
    run pas t x = 0 := by
  induction t generalizing x with
  | zero => simp [run,show x ≠ 0 by omega]
  | succ t ih =>
    rw [run,ih _ (by omega),ih x (by omega),ih _ (by omega)]
    rfl

theorem boundary (s t : Nat) (hs : s ≤ 1) :
    cell s (t+1) 0 = cell s t 0 + src s t 0 := by
  unfold cell src
  rw [run,pas,reduction _ pas_ok,reduction _ pas_ok,
    outside t (loc s (t+1) 0-1) (by unfold loc;omega),
    show loc s (t+1) 0+1=loc s t 0 by unfold loc;omega,Nat.zero_add]

theorem interior (s t k : Nat) :
    cell s (t+1) (k+1) = cell s t k + cell s t (k+1) + src s t (k+1) := by
  unfold cell src
  rw [run,pas,reduction _ pas_ok,reduction _ pas_ok,
    show loc s (t+1) (k+1)-1=loc s t k by unfold loc;omega,
    show loc s (t+1) (k+1)+1=loc s t (k+1) by unfold loc;omega]

def slash (f : Nat → Nat → Nat) : Nat → Nat
| 0 => f 0 0
| n+1 => f (n+1) 0 + slash (fun t k => f t (k+1)) n

theorem split (f : Nat → Nat → Nat) (n : Nat) :
    slash f (n+1) = slash (fun t k => f (t+1) k) n + f 0 (n+1) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [slash,ih,slash.eq_2 (fun t k => f (t+1) k) n]; omega

theorem sum (f g : Nat → Nat → Nat) (n : Nat) :
    slash (fun t k => f t k + g t k) n = slash f n + slash g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [slash,slash.eq_2 f,slash.eq_2 g,ih (fun t k => f t (k+1)) (fun t k => g t (k+1))]
    omega

def shift (f : Nat → Nat → Nat) (t : Nat) : Nat → Nat
| 0 => 0
| k+1 => f t k

theorem shift_sum (f : Nat → Nat → Nat) (n : Nat) :
    slash (shift f) (n+1) = slash f n := by rw [slash,shift,Nat.zero_add]; rfl

def D (s : Nat) := slash (cell s)
def E (s : Nat) := slash (src s)
theorem forcing (s t k : Nat) (hs : s ≤ 1) :
    cell s (t+1) k = shift (cell s) t k + cell s t k + src s t k := by
  cases k with
  | zero => rw [boundary s t hs,shift,Nat.zero_add]
  | succ k => exact interior _ _ _

theorem fibonacci (s n : Nat) (hs : s ≤ 1) :
    D s (n+2) = D s n + D s (n+1) + E s (n+1) := by
  have eq : (fun t k => cell s (t+1) k) =
      fun t k => shift (cell s) t k + cell s t k + src s t k :=
    funext (fun t => funext (fun k => forcing s t k hs))
  have z : cell s 0 (n+2) = 0 := outside _ _ (by unfold loc;omega)
  unfold D E
  rw [split,z,Nat.add_zero,eq,sum (fun t k => shift (cell s) t k + cell s t k)
    (src s),sum,shift_sum]

theorem small (f : Nat → Nat → Nat) (n : Nat) (h : ∀ t k, f t k ≤ 1) :
    slash f n ≤ n+1 := by
  induction n generalizing f with
  | zero => exact h 0 0
  | succ n ih =>
    rw [slash]
    have := ih (fun t k => f t (k+1)) (fun t k => h t (k+1))
    have := h (n+1) 0
    omega

theorem correction (s n : Nat) : E s n ≤ n+1 := by
  apply small
  intro t k
  unfold src
  cases (orbit r30 t (loc s (t+1) k) && !orbit r30 t (loc s (t+1) k + 1)) <;> decide

end Pascal

/-! ## Rates -/

namespace Rates
open Lift Pascal

theorem squareBound (n : Nat) (h : 4 ≤ n) : n*n ≤ 2^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases q : n<4
    · have : n=3 := by omega
      subst n; decide
    have a := ih (by omega)
    have b := Nat.mul_le_mul_right n (show 4 ≤ n by omega)
    rw [Nat.pow_succ,Nat.succ_mul,Nat.mul_succ]; omega

theorem expo (K d : Nat) :
    ∃ N, ∀ n ≥ N, K*(n+2)^d ≤ 2^(n/2) := by
  let c := d+1
  let k := 2*c
  have kp : 2 ≤ k := by unfold k c; omega
  refine ⟨K+k*(2*k+4),fun n hn => ?_⟩
  let m := n/k
  have lo : 2*k+4 ≤ m := (Nat.le_div_iff_mul_le (by omega : 0<k)).mpr
    (by rw [Nat.mul_comm]; omega)
  have cut : n < k*m+k := by
    have a := Nat.mod_add_div n k
    have b := Nat.mod_lt n (show 0<k by omega)
    unfold m; omega
  have est : n+2 ≤ m*m := by
    have b := Nat.mul_le_mul_right m lo
    rw [Nat.add_mul,Nat.mul_assoc] at b
    omega
  have fit : m*c ≤ n/2 := by
    have a : k*m ≤ n := Nat.mul_div_le n k
    rw [Nat.le_div_iff_mul_le (by decide : 0<2)]
    unfold k at a
    rw [Nat.mul_comm 2 c,Nat.mul_assoc,Nat.mul_comm 2 m,← Nat.mul_assoc,Nat.mul_comm c m] at a
    exact a
  calc
    K*(n+2)^d ≤ (n+2)*(n+2)^d := Nat.mul_le_mul_right _ (by omega)
    _ = (n+2)^c := by unfold c; rw [Nat.pow_succ,Nat.mul_comm]
    _ ≤ (2^m)^c := Nat.pow_le_pow_left (Nat.le_trans est (squareBound m (by omega))) _
    _ ≤ 2^(n/2) := by rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) fit

def defect (a b : Nat) := (b*b : Int) - (a:Int)*b - (a:Int)*a

theorem change (a b e : Nat) :
    defect b (a+b+e) = -defect a b + ((e*(2*a+b+e) : Nat) : Int) := by
  unfold defect; grind

theorem start (s : Nat) (h : s ≤ 1) :
    1 ≤ D s 1 ∧ D s 0 ≤ D s 1 ∧ (defect (D s 0) (D s 1)).natAbs ≤ 1 := by
  rcases show s=0 ∨ s=1 by omega with rfl|rfl <;> decide

theorem inc (s n : Nat) (h : s≤1) : D s n ≤ D s (n+1) := by
  cases n with
  | zero => exact (start s h).2.1
  | succ n => rw [fibonacci s n h]; omega

theorem geometric (s n : Nat) (h : s≤1) : 2^(n/2) ≤ D s (n+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact (start s h).1
    | 1 => exact Nat.le_trans (start s h).1 (inc s 1 h)
    | n+2 =>
      have a := ih n (by omega)
      have := inc s (n+1) h
      rw [show (n+2)/2=n/2+1 by omega,Nat.pow_succ,fibonacci s (n+1) h]
      omega

theorem bound (s n : Nat) (h : s≤1) :
    (defect (D s n) (D s (n+1))).natAbs ≤ 2*(n+2)^2*D s (n+1) := by
  induction n with
  | zero =>
    have := (start s h).1
    have := (start s h).2.2
    simp only [Nat.zero_add]; omega
  | succ n ih =>
    let e := E s (n+1)
    let a := D s n
    let b := D s (n+1)
    let c := a+b+e
    have u : b ≤ c := by unfold c; omega
    have v : 2*a+b+e ≤ 2*c := by unfold c; omega
    have w : e ≤ n+2 := correction s _
    have x := Nat.mul_le_mul w v
    have y := Nat.le_trans ih (Nat.mul_le_mul_left (2*(n+2)^2) u)
    rw [fibonacci s n h,change]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_neg,Int.natAbs_natCast]
    apply Nat.le_trans (Nat.add_le_add y x)
    change 2*(n+2)^2*c+(n+2)*(2*c) ≤ 2*(n+1+2)^2*c
    rw [← Nat.mul_assoc,← Nat.add_mul]
    exact Nat.mul_le_mul_right c (by grind)

/-- The absolute residual of r²-r-1 for r=D(n+1)/D(n) tends to zero.
    Both denominators are positive for large n. -/
theorem golden (s : Nat) (h : s≤1) (K : Nat) :
    ∃ N, ∀ n ≥ N, K*(defect (D s (n+1)) (D s (n+2))).natAbs ≤ D s (n+1)^2 := by
  obtain ⟨N,g⟩ := expo (K*32) 2
  obtain ⟨M,e⟩ := expo 1 1
  refine ⟨N+M,fun n hn => ?_⟩
  have gl := geometric s n h
  have small := Nat.le_trans (e n (by omega)) gl
  simp only [Nat.one_mul,Nat.pow_one] at small
  have c := correction s (n+1)
  have u := inc s n h
  have v : D s (n+2) ≤ 3*D s (n+1) := by rw [fibonacci s n h]; omega
  have a := Nat.le_trans (g n (by omega)) gl
  apply Nat.le_trans (Nat.mul_le_mul_left K (bound s (n+1) h))
  apply Nat.le_trans (Nat.mul_le_mul_left K (Nat.mul_le_mul_left _ v))
  have b : K*(2*(n+1+2)^2*(3*D s (n+1))) =
      K*(6*(n+1+2)^2)*D s (n+1) := by grind
  rw [b,Nat.pow_two (D s (n+1))]
  apply Nat.mul_le_mul_right
  apply Nat.le_trans _ a
  rw [Nat.mul_assoc K 32]
  exact Nat.mul_le_mul_left K (by grind)
end Rates

/-! ## Tri -/

namespace Tri
open Lift Pascal
def x (t k : Nat) : Int := (k:Int)-t
def field (t k : Nat) := run tri t (x t k)
def source (t k : Nat) := (bit (run tri t (x (t+1) k)) &&
    bit (run tri t (x (t+1) k+1))).toNat
def w := slash field
def e (n : Nat) := slash source (n+2)

theorem out (n : Nat) (i : Int) (h : i < -(n:Int)) : run tri n i = 0 := by
  induction n generalizing i with
  | zero => simp [run,show i ≠ 0 by omega]
  | succ n ih =>
    rw [run,ih _ (by omega),ih i (by omega),ih _ (by omega)]; rfl

theorem step (t k : Nat) : field (t+1) k =
    shift (shift field) t k + shift field t k + field t k + source t k := by
  unfold field source
  rw [run,tri,show x (t+1) k+1 = x t k by unfold x;omega]
  cases k with
  | zero => rw [out t (x (t+1) 0-1) (by unfold x;omega),
      out t (x (t+1) 0) (by unfold x;omega)]; rfl
  | succ k =>
    rw [show x (t+1) (k+1)=x t k by unfold x;omega]
    cases k with
    | zero => rw [out t (x t 0-1) (by unfold x;omega)]; rfl
    | succ k => rw [show x t (k+1)-1=x t k by unfold x;omega]; rfl

theorem recurrence (n : Nat) : w (n+3)=w n+w (n+1)+w (n+2)+e n := by
  have eq := funext (fun t => funext (fun k => step t k))
  have z : field 0 (n+3) = 0 := by simp [field,run,x];omega
  unfold w e
  rw [split,z,Nat.add_zero,eq,sum _ source,sum _ field,sum _ (shift field),
    shift_sum,shift_sum,shift_sum]

theorem smallE (n : Nat) : e n ≤ n+3 := by
  apply small; intro t k
  unfold source
  cases bit (run tri t (x (t+1) k)) <;> cases bit (run tri t (x (t+1) k+1)) <;> decide

theorem inc (n : Nat) : w n ≤ w (n+1) := by
  match n with
  | 0 | 1 => decide
  | n+2 => rw [recurrence n]; omega

theorem pos (n : Nat) : 1 ≤ w n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.le_trans ih (inc n)

theorem upper (n : Nat) : w n ≤ 4*2^n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 => decide
    | n+3 =>
      have a := ih n (by omega)
      have b := ih (n+1) (by omega)
      have c := ih (n+2) (by omega)
      have := smallE n
      have z := Nat.lt_two_pow_self (n:=n)
      rw [recurrence]
      simp only [Nat.pow_succ] at b c ⊢
      omega

theorem growth (n : Nat) : 4^(n/3) ≤ w n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 => decide
    | n+3 =>
      have a := ih n (by omega)
      have b := inc n
      have c : 2*w n ≤ w (n+2) := by
        cases n with
        | zero => decide
        | succ n => change 2*w (n+1) ≤ w (n+3); have z := recurrence n; have u := inc (n+1); change w (n+1) ≤ w (n+2) at u; omega
      rw [show (n+3)/3=n/3+1 by omega,Nat.pow_succ,recurrence]
      omega

def A (n : Nat) : Int := (w n:Int)*w (n+2) - (w (n+1):Int)*w (n+1)
def B (n : Nat) : Int := (w n:Int)*w (n+3) - (w (n+1):Int)*w (n+2)

theorem cross (n : Nat) :
    B (n+1) = A (n+1) - A n + (w (n+1):Int)*e (n+1) - (w (n+2):Int)*e n ∧
    A (n+2) = -B n - A (n+1) + (w (n+2):Int)*e (n+1) - (w (n+3):Int)*e n := by
  unfold B A
  rw [recurrence (n+1),recurrence n]
  constructor <;> grind

def budget (n : Nat) := 64*(n+4)^2*2^n

theorem next_bound (n a b : Nat) (u v : Int)
    (hu : u.natAbs ≤ budget n) (hv : v.natAbs ≤ budget n)
    (ha : a ≤ 32*2^n) (hb : b ≤ 32*2^n) :
    (u-v+(a:Int)*e (n+1)-(b:Int)*e n).natAbs ≤ budget (n+1) := by
  have l := Nat.mul_le_mul ha (smallE (n+1))
  have r := Nat.mul_le_mul hb (smallE n)
  have f : (u-v+(a:Int)*e (n+1)-(b:Int)*e n).natAbs ≤
      budget n + budget n + 32*2^n*(n+1+3)+32*2^n*(n+3) := by
    simp only [Int.sub_eq_add_neg]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    apply Nat.add_le_add
    · apply Nat.le_trans (Int.natAbs_add_le _ _)
      apply Nat.add_le_add
      · apply Nat.le_trans (Int.natAbs_add_le _ _)
        rw [Int.natAbs_neg]; exact Nat.add_le_add hu hv
      · rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast];exact l
    · rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast];exact r
  apply Nat.le_trans f
  unfold budget
  rw [Nat.pow_succ 2 n]
  grind

theorem minors (n : Nat) : (A n).natAbs ≤ budget n ∧
    (B n).natAbs ≤ budget n ∧ (A (n+1)).natAbs ≤ budget n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have u := upper (n+1)
    have v := upper (n+2)
    have z := upper (n+3)
    simp only [Nat.pow_succ] at u v z
    refine ⟨Nat.le_trans ih.2.2 ?_,?_,?_⟩
    · unfold budget
      rw [Nat.pow_succ 2 n]; grind
    · rw [(cross n).1]
      exact next_bound n _ _ _ _ ih.2.2 ih.1 (by omega) (by omega)
    · rw [(cross n).2]
      exact next_bound n _ _ _ _ (by rw [Int.natAbs_neg]; exact ih.2.1) ih.2.2 (by omega) (by omega)

def residual (n : Nat) :=
  let a := (w n:Int)
  let b := (w (n+1):Int)
  b^3-a*b^2-a^2*b-a^3

theorem algebra (n : Nat) : residual n =
    ((w n:Int)-w (n+1))*A n - (w n:Int)*B n + (w n:Int)^2*e n := by
  unfold residual A B
  rw [recurrence n]; grind

theorem near (n : Nat) : w (n+1) ≤ 6*w n := by
  have u : n+1 ≤ 2*w n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      match n with
      | 0 | 1 | 2 => decide
      | n+3 =>
        have a := ih (n+2) (by omega)
        have b := pos n
        have c := pos (n+1)
        have d := recurrence n
        omega
  match n with
  | 0 | 1 => decide
  | n+2 =>
    have a := inc n
    have b := inc (n+1)
    have c := smallE n
    have d := recurrence n
    change w (n+3) ≤ 6*w (n+2); change w (n+1) ≤ w (n+2) at b; omega

theorem size (n : Nat) : (residual n).natAbs ≤ w n * (8*budget n) := by
  have a : ((w n:Int)-w (n+1)).natAbs ≤ 6*w n := by
    have := near n
    omega
  have b : w n * e n ≤ budget n := by
    apply Nat.le_trans (Nat.mul_le_mul (upper n) (smallE n))
    unfold budget; grind
  rw [algebra,Int.sub_eq_add_neg]
  apply Nat.le_trans (Int.natAbs_add_le _ _)
  apply Nat.le_trans (Nat.add_le_add (Int.natAbs_add_le _ _) (Nat.le_refl _))
  simp only [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast,Int.natAbs_pow]
  have z := Nat.mul_le_mul a (minors n).1
  have y := Nat.mul_le_mul_left (w n) (minors n).2.1
  have g : (w n)^2*e n ≤ w n * budget n := by
    rw [Nat.pow_two,Nat.mul_assoc]; exact Nat.mul_le_mul_left _ b
  apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add z y) g)
  grind

theorem squeeze (K : Nat) :
    ∃ N, ∀ n ≥ N, K*(8*budget n) ≤ w n ^ 2 := by
  obtain ⟨N,h⟩ := Rates.expo (K*8*64*4*9) 2
  refine ⟨3*N,fun n hn => ?_⟩
  let m := n/3
  have low : N ≤ m := by unfold m; omega
  have a : K*8*64*4*9*(m+2)^2 ≤ 2^m :=
    Nat.le_trans (h m low) (Nat.pow_le_pow_right (by decide) (by omega))
  have b : 2^n ≤ 2^(3*m)*4 := by
    rw [show 4=2^2 by decide,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold m;omega)
  have c : (n+4)^2 ≤ (3*(m+2))^2 := Nat.pow_le_pow_left (by unfold m; omega) _
  apply Nat.le_trans _ (Nat.pow_le_pow_left (growth n) 2)
  unfold budget
  apply Nat.le_trans (Nat.mul_le_mul_left K (Nat.mul_le_mul_left 8
    (Nat.mul_le_mul (Nat.mul_le_mul_left 64 c) b)))
  have eq : (4^m)^2=2^m*2^(3*m) := by
    rw [show 4=2^2 by decide,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add]
    congr 1; omega
  change _ ≤ (4^m)^2
  rw [eq]
  apply Nat.le_trans _ (Nat.mul_le_mul_right (2^(3*m)) a)
  grind

theorem tribonacci (K : Nat) :
    ∃ N, ∀ n ≥ N, K*(residual n).natAbs ≤ w n ^ 3 := by
  obtain ⟨N,h⟩ := squeeze K
  refine ⟨N,fun n hn => ?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_left K (size n))
  rw [Nat.mul_left_comm,Nat.pow_succ,Nat.mul_comm (w n ^ 2)]
  exact Nat.mul_le_mul_left _ (h n hn)
end Tri

/-! ## Scale -/

namespace Scale
open Lift
def W (t m : Nat) := run full t ((t:Int)-m)+1
def F (m : Nat) := fib (m+2)
def d (m : Nat) := F m-1
theorem pos (t m : Nat) : 1 ≤ W t m := Nat.succ_pos _
theorem fp (m : Nat) : 1 ≤ F m := fib_pos _
theorem recF (m : Nat) : F (m+2)=F (m+1)+F m := fib.eq_3 _
theorem recD (m : Nat) : d (m+2)=d (m+1)+d m+1 := by
  unfold d; rw [recF]; have := fp m; have := fp (m+1); omega

theorem recW (t m : Nat) :
    W (t+1) (m+2)+1 = W t (m+2)+W t (m+1)*W t m := by
  unfold W
  rw [run,show (↑(t+1:Nat):Int)-↑(m+2:Nat)-1=(t:Int)-↑(m+2:Nat) by omega,
    show (↑(t+1:Nat):Int)-↑(m+2:Nat)=(t:Int)-↑(m+1:Nat) by omega,
    show (t:Int)-↑(m+1:Nat)+1=(t:Int)-↑m by omega]
  simp only [full]; grind

theorem left0 (t : Nat) : W t 0 = 2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold W at *
    rw [run,out t (↑(t+1:Nat)-↑(0:Nat)) (by omega),out t ((↑(t+1:Nat):Int)-↑(0:Nat)+1) (by omega),
        show (↑(t+1:Nat):Int)-↑(0:Nat)-1=(t:Int)-↑(0:Nat) by omega]
    simp [full]; simpa using ih

theorem left1 (t : Nat) : W t 1 = t+1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have u := left0 t
    unfold W at *
    rw [run,show (↑(t+1:Nat):Int)-↑(1:Nat)=(t:Int) by omega,
        out t ((t:Int)+1) (by omega)]
    simp [full] at *
    omega

theorem mono (t u m : Nat) (h : t ≤ u) : W t m ≤ W u m := by
  induction u with
  | zero => rw [show t=0 by omega];exact Nat.le_refl _
  | succ u ih =>
    by_cases q : t=u+1
    · rw [q];exact Nat.le_refl _
    apply Nat.le_trans (ih (by omega))
    match m with
    | 0 => rw [left0,left0];decide
    | 1 => rw [left1,left1]; omega
    | m+2 =>
      have a := recW u m
      have b := Nat.mul_pos (pos u (m+1)) (pos u m)
      omega

theorem segment (t m n : Nat) :
    n*(W t (m+1)*W t m) ≤ W (t+n) (m+2)+n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := recW (t+n) m
    have b := Nat.mul_le_mul (mono t (t+n) (m+1) (by omega)) (mono t (t+n) m (by omega))
    rw [Nat.succ_mul,← Nat.add_assoc t n 1]; omega

theorem degreeLower (m L t : Nat) (a : 2 ≤ L) (h : 4^m*L ≤ t) :
    L^d m ≤ W t m := by
  induction m using Nat.strongRecOn generalizing t with
  | ind m ih =>
    match m with
    | 0 => rw [left0,show d 0 = 0 by decide,Nat.pow_zero]; decide
    | 1 => rw [left1,show d 1 = 1 by decide,Nat.pow_one]; simp at h; omega
    | m+2 =>
      let u := 4^(m+1)*L
      have z : L ≤ u := Nat.le_mul_of_pos_left L (Nat.pow_pos (by decide))
      have tu : u+2*L ≤ t := by
        rw [Nat.pow_succ 4 (m+1),Nat.mul_right_comm] at h
        change u*4 ≤ t at h
        omega
      have b := ih (m+1) (by omega) u (Nat.le_refl _)
      have c := ih m (by omega) u (Nat.mul_le_mul_right L (Nat.pow_le_pow_right (by decide) (by omega)))
      have e := Nat.mul_le_mul b c
      rw [← Nat.pow_add] at e
      have g : 2 ≤ L^(d (m+1)+d m) := by
        have v : 1 ≤ d (m+1) := by
          cases m with
          | zero => decide
          | succ m => rw [recD];omega
        exact Nat.le_trans a (Nat.le_self_pow (by omega) _)
      have j := segment u m (2*L)
      have y := mono (u+2*L) t (m+2) tu
      have l := Nat.mul_le_mul_left (2*L) e
      have f := Nat.mul_le_mul_left L g
      rw [Nat.mul_assoc] at l
      rw [recD,Nat.pow_succ,Nat.mul_comm _ L]
      omega

theorem upper (t m : Nat) : W t m ≤ 2^F m * (t+1)^d m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => rw [left0,show d 0=0 by decide,show F 0=1 by decide]; simp
    | 1 => rw [left1,show d 1=1 by decide,show F 1=2 by decide,Nat.pow_one];omega
    | m+2 =>
      have u (i : Nat) (hi : i ≤ t) :
          W i (m+2) ≤ 1+i*(W t (m+1)*W t m) := by
        induction i with
        | zero =>
          simp [W,run]; omega
        | succ i e =>
          have := e (by omega)
          have := recW i m
          have := Nat.mul_le_mul (mono i t (m+1) (by omega)) (mono i t m (by omega))
          rw [Nat.succ_mul];omega
      apply Nat.le_trans (u t (by omega))
      have v := Nat.mul_le_mul (ih (m+1) (by omega)) (ih m (by omega))
      rw [recF,recD,Nat.pow_add,Nat.pow_succ,Nat.pow_add]
      let b := 2^F (m+1) * (t+1)^d (m+1) * (2^F m * (t+1)^d m)
      have vp : 0 < b := Nat.lt_of_lt_of_le (Nat.mul_pos (pos _ _) (pos _ _)) v
      have z := Nat.mul_le_mul_left t v
      change _ ≤ t*b at z
      apply Nat.le_trans (show 1+t*(W t (m+1)*W t m) ≤ b*(t+1) by rw [Nat.mul_succ,Nat.mul_comm b t]; omega)
      unfold b; grind

theorem power_le {a b k : Nat} (h : a^k ≤ b^k) (p : 0<k) : a ≤ b := by
  apply Nat.le_of_not_gt; intro l
  exact Nat.not_lt_of_ge h (Nat.pow_lt_pow_left l (by omega))

theorem increasing (m : Nat) : m+1 ≤ F m := by
  induction m with
  | zero => decide
  | succ m ih =>
    cases m with
    | zero => decide
    | succ m =>
      have := fp m
      rw [recF]; omega

theorem fixed (r m : Nat) (h : r+1 ≤ F m) :
    ∃ c, ∀ s, (m+6*s+4)^(r*F m) ≤ W (m+s) m ^(r+1)*c^(r*F m) := by
  let k := 4^m
  have hk : 1 ≤ k := Nat.pow_pos (by decide)
  refine ⟨16*k,fun s => ?_⟩
  let l := (m+s)/k
  let u := max 1 l
  have a : u^d m ≤ W (m+s) m := by
    by_cases v : 2≤l
    · rw [show u=l by unfold u; omega]
      exact degreeLower m l _ v (Nat.mul_div_le _ _)
    · rw [show u=1 by unfold u;omega,Nat.one_pow];exact pos _ _
  have g : r*F m ≤ d m*(r+1) := by
    have e : F m = d m+1 := by unfold d;omega
    rw [e,Nat.mul_succ,Nat.mul_succ,Nat.mul_comm r]; omega
  have v : m+s < k*l+k := by
    have y := Nat.mod_add_div (m+s) k
    have z := Nat.mod_lt (m+s) hk
    unfold l;omega
  have bl : m+6*s+4 ≤ u*(16*k) := by
    have x := Nat.mul_le_mul_left k (show l≤u by unfold u;omega)
    have y := Nat.mul_le_mul_left k (show 1≤u by unfold u;omega)
    rw [Nat.mul_one] at y
    rw [Nat.mul_left_comm,Nat.mul_comm u k]; omega
  apply Nat.le_trans (Nat.pow_le_pow_left bl _)
  rw [Nat.mul_pow]
  apply Nat.mul_le_mul_right
  apply Nat.le_trans (Nat.pow_le_pow_right (by unfold u;omega : 0<u) g)
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left a _

theorem weighted (x a b : Nat) (hx : 4 ≤ x) (h : a ≤ 2*b) :
    x^(a+b) ≤ (x-1)^a*(x+4)^b := by
  have u : x^3 ≤ (x-1)^2*(x+4) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hx
    rw [show 4+n-1=3+n by omega];grind
  have v := Nat.pow_le_pow_left u b
  rw [← Nat.pow_mul,Nat.mul_pow,← Nat.pow_mul] at v
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by omega : 0<x-1) (n:=2*b-a))
  rw [← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel h]
  apply Nat.le_trans _ v
  apply Nat.le_trans (Nat.mul_le_mul_right (x^(a+b)) (Nat.pow_le_pow_left (show x-1 ≤ x by omega) (2*b-a)))
  rw [← Nat.pow_add,show 2*b-a+(a+b)=3*b by omega];exact Nat.le_refl _

theorem balance (m : Nat) : F (m+1) ≤ 2*F m := by
  match m with
  | 0 | 1 => decide
  | m+2 =>
    have := recF m
    rw [recF (m+1)]; change F (m+2) + F (m+1) ≤ 2*F (m+2); omega

def Good (r c m : Nat) := ∀ s, (m+6*s+4)^(r*F m) ≤ W (m+s) m ^(r+1)*c^(r*F m)

theorem propagate (r c m : Nat) (a : Good r c m) (b : Good r c (m+1)) :
    Good r c (m+2) := by
  intro s
  let x := m+2+6*s+4
  have v : r*F (m+1) ≤ 2*(r*F m) := by
    rw [Nat.mul_left_comm 2 r]
    exact Nat.mul_le_mul_left _ (balance m)
  have z := weighted x _ _ (by unfold x;omega) v
  rw [show x-1=m+1+6*s+4 by unfold x;omega,
      show x+4=m+6*(s+1)+4 by unfold x;omega] at z
  have y := Nat.le_trans z (Nat.mul_le_mul (b s) (a (s+1)))
  have g : W (m+1+s) (m+1)*W (m+(s+1)) m ≤ W (m+2+s) (m+2) := by
    have e := recW (m+1+s) m
    have j := pos (m+1+s) (m+2)
    rw [show m+(s+1)=m+1+s by omega,show m+2+s=m+1+s+1 by omega]
    omega
  rw [recF,Nat.mul_add]
  apply Nat.le_trans y
  rw [Nat.pow_add]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left g (r+1)))
  rw [Nat.mul_pow]; grind

theorem uniform (r : Nat) : ∃ c, ∀ m ≥ r, Good r c m := by
  obtain ⟨a,u⟩ := fixed r r (increasing _)
  obtain ⟨b,v⟩ := fixed r (r+1) (Nat.le_trans (by omega) (increasing _))
  refine ⟨a+b,fun m hm => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact fun s => Nat.le_trans (u s) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    | 1 => exact fun s => Nat.le_trans (v s) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    | n+2 =>
      rw [← Nat.add_assoc]
      exact propagate _ _ _ (ih n (by omega)) (ih (n+1) (by omega))

theorem centerW (n : Nat) : W n n = X n+1 := by rw [W,Int.sub_self]; rfl

theorem asymptoticLower (k : Nat) : ∃ N, ∀ n ≥ N,
    n^(k*F n) ≤ (X n+1)^(k+1) := by
  obtain ⟨c,h⟩ := uniform (2*k+1)
  let r := 2*k+1
  refine ⟨r+c^(2*r),fun n hn => ?_⟩
  have a : n^(r*F n) ≤ (X n+1)^(r+1)*c^(r*F n) := by
    have t := h n (show r ≤ n by omega) 0
    simp only [Nat.add_zero,Nat.mul_zero,centerW] at t
    exact Nat.le_trans (Nat.pow_le_pow_left (by omega) _) t
  have b : c^(r*F n) ≤ n^F n := by
    rw [Nat.pow_mul]
    apply Nat.pow_le_pow_left
    have t : c^r ≤ c^(2*r) := by
      by_cases q : c=0
      · subst c; rw [Nat.zero_pow (show 0 < r by unfold r;omega)]; exact Nat.zero_le _
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have e := Nat.le_trans a (Nat.mul_le_mul_left _ b)
  rw [show r*F n=2*(k*F n)+F n by unfold r;grind,Nat.pow_add] at e
  have hn' : 0<n := by unfold r at *;omega
  have y := Nat.le_of_mul_le_mul_right e (Nat.pow_pos hn')
  rw [Nat.mul_comm 2, Nat.pow_mul,show r+1=(k+1)*2 by unfold r;omega,Nat.pow_mul (X n+1) (k+1) 2] at y
  exact power_le y (by decide)

theorem asymptoticUpper (k : Nat) : ∃ N, ∀ n ≥ N,
    (X n+1)^k ≤ n^((k+1)*F n) := by
  refine ⟨4^k+1,fun n hn => ?_⟩
  have b := upper n n
  rw [centerW] at b
  have e : d n ≤ F n := by unfold d;omega
  have a : X n+1 ≤ (4*n)^F n := by
    apply Nat.le_trans b
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0<n+1) e))
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by have : 0<4^k := Nat.pow_pos (by decide);omega) _
  apply Nat.le_trans (Nat.pow_le_pow_left a k)
  rw [← Nat.pow_mul,Nat.mul_comm (F n),Nat.pow_mul,Nat.pow_mul n (k+1)]
  apply Nat.pow_le_pow_left
  rw [Nat.mul_pow,Nat.pow_succ,Nat.mul_comm (n^k)]
  exact Nat.mul_le_mul_right _ (by omega)

theorem logEquivalent (k : Nat) : ∃ N, ∀ n ≥ N,
    n^(k*fib (n+2)) ≤ (X n+1)^(k+1) ∧ (X n+1)^k ≤ n^((k+1)*fib (n+2)) := by
  obtain ⟨a,u⟩ := asymptoticLower k
  obtain ⟨b,v⟩ := asymptoticUpper k
  exact ⟨a+b,fun n hn => ⟨u n (by omega),v n (by omega)⟩⟩
end Scale

/-! ## Polynomial -/

namespace Poly
open Lift

def eval (n : Nat) : List Int → Int
| [] => 0
| a::cs => a+(n:Int)*eval n cs

theorem polyBound (n : Nat) (cs : List Int) :
    (eval n cs).natAbs ≤ norm cs*(n+2)^cs.length := by
  induction cs with
  | nil => simp [eval]
  | cons a cs ih =>
    rw [eval,List.length_cons,Nat.pow_succ,show norm (a::cs)=a.natAbs+norm cs by simp [norm]]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    apply Nat.le_trans (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left n ih))
    have z := Nat.pow_pos (n:=cs.length) (show 0<n+2 by omega)
    have g := Nat.mul_le_mul_left a.natAbs (show 1≤(n+2)^cs.length from z)
    grind

theorem nonzero (n : Nat) (cs : List Int) (h : ∃ a ∈ cs, a ≠ 0)
    (hn : norm cs<n) : eval n cs ≠ 0 := by
  induction cs with
  | nil => simp at h
  | cons a cs ih =>
    rw [show norm (a::cs)=a.natAbs+norm cs by simp [norm]] at hn
    rw [eval]
    by_cases q : eval n cs = 0
    · rw [q,Int.mul_zero,Int.add_zero]
      intro e
      apply ih _ (by omega) q
      obtain ⟨b,hb,u⟩ := h
      exact ⟨b,(List.mem_cons.mp hb).resolve_left (by intro k;exact u (k.trans e)),u⟩
    · have u : 1 ≤ (eval n cs).natAbs := by omega
      have g := Nat.mul_le_mul_left n u
      rw [Nat.mul_one] at g
      intro e
      have z := congrArg Int.natAbs (show (n:Int)*eval n cs= -a by omega)
      rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg] at z
      omega

theorem totalBound (ps : List (List Int)) :
    ∃ K d : Nat, ∀ n : Nat, norm (ps.map (eval n)) ≤ K*(n+2)^d := by
  induction ps with
  | nil => exact ⟨0,0,fun _ => by simp [norm]⟩
  | cons p ps ih =>
    obtain ⟨K,d,h⟩ := ih
    refine ⟨norm p+K,p.length+d,fun n => ?_⟩
    change (eval n p).natAbs+norm (ps.map (eval n)) ≤ _
    rw [Nat.add_mul]
    apply Nat.add_le_add
    · exact Nat.le_trans (polyBound n p) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
    exact Nat.le_trans (h n) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))

theorem fast (K d : Nat) :
    ∃ N, ∀ n ≥ N, ∀ t ≥ n, K*(n+2)^d * X t < X (t+1) := by
  obtain ⟨N,h⟩ := Rates.expo (K+1) d
  refine ⟨N+2,fun n hn t ht => ?_⟩
  have a : n/2 ≤ fib t := by
    have := Scale.increasing (t-2)
    unfold Scale.F at this
    rw [Nat.sub_add_cancel (by omega)] at this; omega
  have g := Nat.le_trans (h n (by omega)) (Nat.le_trans
    (Nat.pow_le_pow_right (by decide : 0<2) a) (fib_lower t).2)
  rw [Nat.succ_mul] at g
  have pos := Nat.pow_pos (n:=d) (show 0<n+2 by omega)
  have x := Nat.mul_le_mul_right (X t) (show K*(n+2)^d ≤ Y t by omega)
  have := xpos t
  rw [x_step,Nat.mul_comm (X t) (Y t)]
  omega

theorem noPoly (p : List Int) (ps : List (List Int)) (T : Nat) (nz : ∃ a ∈ p, a ≠ 0) :
    ¬ ∀ n ≥ T, eval n p * (X (n+ps.length) : Int) = dot n (ps.map (eval n)) := by
  intro h
  obtain ⟨K,d,u⟩ := totalBound ps
  obtain ⟨N,b⟩ := fast K d
  let n := T+N+norm p+1
  have e := congrArg Int.natAbs (h n (by unfold n;omega))
  rw [Int.natAbs_mul,Int.natAbs_natCast] at e
  have g := nonzero n p nz (by unfold n;omega)
  have a := Nat.mul_le_mul_right (X (n+ps.length)) (show 1≤(eval n p).natAbs by omega)
  rw [Nat.one_mul,e] at a
  cases ps with
  | nil => simp [dot] at a; have := xpos n; omega
  | cons q qs =>
    rw [List.length_cons,← Nat.add_assoc] at a
    have z := Nat.le_trans a (bound _ _ qs.length (by simp))
    exact Nat.not_lt_of_ge (Nat.le_trans z (Nat.mul_le_mul_right _ (u n)))
      (b n (by unfold n; omega) (n+qs.length) (by omega))
end Poly

/-! ## BinaryPoly -/

namespace BinaryPoly
open Ruliology.CellularAutomata U2 Lift
abbrev Row := Int × List Int
def act (f : Nat → Bool) (t : Nat) : List Int → Int
| [] => 0
| a::v => (if f t then a else 0)+act f (t+1) v

def term (f : Nat → Bool) (t d : Nat) (r : Row) :=
  (if f (t+d) then r.1 else 0) - act f t r.2

def Rec (f : Nat → Bool) := ∃ T d : Nat, ∃ rows : List Row,
    (∀ r ∈ rows, r.2.length ≤ d) ∧ (∃ r ∈ rows, r.1 ≠ 0) ∧
    ∀ t ≥ T, Poly.eval t (rows.map (term f t d)) = 0

def size (rows : List Row) := (rows.map (fun r => r.1.natAbs+norm r.2)).sum

theorem boundAct (f : Nat → Bool) (t : Nat) (v : List Int) : (act f t v).natAbs ≤ norm v := by
  induction v generalizing t with
  | nil => simp [act]
  | cons a v ih =>
    rw [act]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    change _ ≤ a.natAbs+norm v
    exact Nat.add_le_add (by cases f t <;> simp) (ih _)

theorem boundRows (f : Nat → Bool) (t d : Nat) (rows : List Row) :
    norm (rows.map (term f t d)) ≤ size rows := by
  induction rows with
  | nil => simp [norm]
  | cons r rs ih =>
    change (term f t d r).natAbs + norm (rs.map (term f t d)) ≤ r.1.natAbs+norm r.2+size rs
    apply Nat.add_le_add _ ih
    unfold term
    apply Nat.le_trans (Int.natAbs_sub_le _ _)
    exact Nat.add_le_add (by cases f (t+d) <;> simp) (boundAct _ _ _)

theorem constRow (f : Nat → Bool) (h : Rec f) :
    ∃ T d : Nat, ∃ r : Row, r.1 ≠ 0 ∧ r.2.length ≤ d ∧ ∀ t ≥ T, term f t d r = 0 := by
  obtain ⟨T,d,rows,w,⟨r,a,b⟩,u⟩ := h
  refine ⟨T+size rows+1,d,r,b,w _ a,fun t ht => ?_⟩
  apply Classical.byContradiction; intro hn
  exact Poly.nonzero t (rows.map (term f t d))
    ⟨_,List.mem_map.mpr ⟨r,a,rfl⟩,hn⟩
    (Nat.lt_of_le_of_lt (boundRows _ _ _ _) (by omega)) (u t (by omega))

theorem sameAct (f : Nat → Bool) (i j : Nat) (v : List Int)
    (h : ∀ l < v.length, f (i+l)=f (j+l)) : act f i v = act f j v := by
  induction v generalizing i j with
  | nil => rfl
  | cons a v ih =>
    rw [act,act.eq_2 f j,show f i=f j from h 0 (by simp)]
    have b : act f (i+1) v = act f (j+1) v := by
      apply ih
      intro l hl
      rw [show i+1+l=i+(l+1) by omega,show j+1+l=j+(l+1) by omega]
      exact h (l+1) (by simp [hl])
    rw [b]

theorem periodic (f : Nat → Bool) (h : Rec f) : Rule30Jen.EventuallyPeriodic f := by
  obtain ⟨T,d,r,nz,w,u⟩ := constRow f h
  let g := fun i l : Nat => (f (T+i+l),false)
  have col : ∃ i j, i < j ∧ code (g i) d = code (g j) d := by
    apply Classical.byContradiction; intro hn
    have := capacity (4^d+1) (4^d) (fun i => code (g i) d) (fun i _ => small _ _)
      (fun i j a _ e => hn ⟨i,j,a,e⟩)
    omega
  obtain ⟨i,j,a,b⟩ := col
  have eq (n : Nat) : f (T+i+n)=f (T+j+n) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases q : n<d
      · exact congrArg Prod.fst (decode _ _ _ b n q)
      have e := sameAct f (T+i+(n-d)) (T+j+(n-d)) r.2 (by
        intro l hl
        rw [Nat.add_assoc (T+i),Nat.add_assoc (T+j)]
        exact ih _ (by omega))
      have x := u (T+i+(n-d)) (by omega)
      have y := u (T+j+(n-d)) (by omega)
      unfold term at x y
      rw [Nat.add_assoc (T+i),Nat.sub_add_cancel (by omega),e] at x
      rw [Nat.add_assoc (T+j),Nat.sub_add_cancel (by omega)] at y
      cases z : f (T+i+n) <;> cases v : f (T+j+n) <;> simp [z,v] at x y ⊢ <;> omega
  refine ⟨T+i,j-i,by omega,fun t ht => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [show T+i+k+(j-i)=T+j+k by omega]
  exact (eq k).symm

theorem criterion : Rule30Prize.Problem1 ↔ ¬ Rec Rule30Prize.center := by
  constructor
  · exact fun hn r => hn (periodic _ r)
  · rintro hn ⟨T,p,hp,h⟩
    apply hn
    refine ⟨T,p,[(1,[1])],by simp;omega,by simp,fun t ht => ?_⟩
    simp [Poly.eval,term,act,h t ht]
end BinaryPoly

/-! ## Control -/

namespace Control
open U2 Lift
def r150 (a b c : Bool) := a ^^ b ^^ c
def alt (a b c : Nat) := full a b c + (bit b && bit c).toNat
def altPas (a b c : Nat) := a+c+(bit b).toNat
def altTri (a b c : Nat) := a+b+c
def ok (g : Rule) := ∀ a b c, bit (g a b c) = r150 (bit a) (bit b) (bit c)

theorem rules : ok alt ∧ ok altPas ∧ ok altTri := by
  refine ⟨?_,?_,?_⟩ <;> intro a b c <;>
    simp only [alt,altPas,altTri,bit_add,bit_bool,full_ok a b c,r30,r150] <;>
    cases bit a <;> cases bit b <;> cases bit c <;> rfl

theorem symm (t : Nat) (i : Int) : orbit r150 t (-i) = orbit r150 t i := by
  induction t generalizing i with
  | zero => simp [orbit]
  | succ t ih =>
    rw [orbit,orbit,show -i-1= -(i+1) by omega,show -i+1= -(i-1) by omega,ih,ih,ih]
    cases orbit r150 t (i+1) <;> cases orbit r150 t i <;>
      cases orbit r150 t (i-1) <;> rfl

theorem one (t : Nat) : orbit r150 t 0 = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [orbit,ih,show (0:Int)-1= -(0+1) by decide,symm]
    cases orbit r150 t (0+1) <;> rfl

theorem constant (g : Rule) (h : ok g) (t : Nat) : bit (run g t 0) = true := by
  have eq (n : Nat) (x : Int) : bit (run g n x) = orbit r150 n x := by
    induction n generalizing x with
    | zero => by_cases a : x=0 <;> simp [run,orbit,a,bit]
    | succ n ih => rw [run,h,ih,ih,ih,orbit]
  rw [eq,one]

theorem dominates (t : Nat) (x : Int) : run full t x ≤ run alt t x := by
  induction t generalizing x with
  | zero => simp [run]
  | succ t ih =>
    rw [run,run,alt]
    have a := ih (x-1)
    have b := ih x
    have c := ih (x+1)
    have := Nat.mul_le_mul b c
    simp only [full] at *
    omega
end Control

/-! ## ControlRate -/

namespace ControlRate
open Lift Control
def W (t m : Nat) := run alt t ((t:Int)-m)+1

theorem out (n : Nat) (i : Int) (h : i > (n:Int)) : run alt n i = 0 := by
  induction n generalizing i with
  | zero => simp [run,show i ≠ 0 by omega]
  | succ n ih =>
    rw [run,ih _ (by omega),ih i (by omega),ih _ (by omega)]; rfl

theorem recW (t m : Nat) :
    W (t+1) (m+2) ≤ W t (m+2)+W t (m+1)*W t m := by
  unfold W
  rw [run,show (↑(t+1:Nat):Int)-↑(m+2:Nat)-1=(t:Int)-↑(m+2:Nat) by omega,
    show (↑(t+1:Nat):Int)-↑(m+2:Nat)=(t:Int)-↑(m+1:Nat) by omega,
    show (t:Int)-↑(m+1:Nat)+1=(t:Int)-↑m by omega]
  have z (x : Bool) : x.toNat ≤ 1 := by cases x <;> decide
  simp only [alt,full]
  have := z (bit (run alt t ((t:Int)-↑(m+1:Nat))) && bit (run alt t ((t:Int)-m)))
  grind
theorem left0 (t : Nat) : W t 0 = 2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold W at *
    rw [run,out t (↑(t+1:Nat)-↑(0:Nat)) (by omega),out t ((↑(t+1:Nat):Int)-↑(0:Nat)+1) (by omega),
        show (↑(t+1:Nat):Int)-↑(0:Nat)-1=(t:Int)-↑(0:Nat) by omega]
    simp [alt,full,bit]; simpa using ih

theorem left1 (t : Nat) : W t 1 = t+1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have u := left0 t
    unfold W at *
    rw [run,show (↑(t+1:Nat):Int)-↑(1:Nat)=(t:Int) by omega,
        out t ((t:Int)+1) (by omega)]
    simp [alt,full,bit] at *
    omega

theorem pos (t m : Nat) : 1 ≤ W t m := Nat.succ_pos _

theorem mono (t u m : Nat) (h : t ≤ u) : W t m ≤ W u m := by
  induction u with
  | zero => rw [show t=0 by omega];exact Nat.le_refl _
  | succ u ih =>
    by_cases q : t=u+1
    · rw [q];exact Nat.le_refl _
    apply Nat.le_trans (ih (by omega))
    match m with
    | 0 => rw [left0,left0];decide
    | 1 => rw [left1,left1]; omega
    | m+2 =>
      unfold W
      rw [run,show (↑(u+1:Nat):Int)-↑(m+2:Nat)-1=(u:Int)-↑(m+2:Nat) by omega,alt,full]; omega

open Scale (F d recF recD)
theorem upper (t m : Nat) : W t m ≤ 2^F m * (t+1)^d m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => rw [left0,show d 0=0 by decide,show F 0=1 by decide]; simp
    | 1 => rw [left1,show d 1=1 by decide,show F 1=2 by decide,Nat.pow_one];omega
    | m+2 =>
      have u (i : Nat) (hi : i ≤ t) :
          W i (m+2) ≤ 1+i*(W t (m+1)*W t m) := by
        induction i with
        | zero =>
          simp [W,run]; omega
        | succ i e =>
          have := e (by omega)
          have := recW i m
          have := Nat.mul_le_mul (mono i t (m+1) (by omega)) (mono i t m (by omega))
          rw [Nat.succ_mul];omega
      apply Nat.le_trans (u t (by omega))
      have v := Nat.mul_le_mul (ih (m+1) (by omega)) (ih m (by omega))
      rw [recF,recD,Nat.pow_add,Nat.pow_succ,Nat.pow_add]
      let b := 2^F (m+1) * (t+1)^d (m+1) * (2^F m * (t+1)^d m)
      have vp : 0 < b := Nat.lt_of_lt_of_le (Nat.mul_pos (pos _ _) (pos _ _)) v
      have z := Nat.mul_le_mul_left t v
      change _ ≤ t*b at z
      apply Nat.le_trans (show 1+t*(W t (m+1)*W t m) ≤ b*(t+1) by rw [Nat.mul_succ,Nat.mul_comm b t]; omega)
      unfold b; grind

def Xalt (t : Nat) := run alt t 0
theorem centerW (n : Nat) : W n n = Xalt n+1 := by rw [W,Int.sub_self]; rfl

theorem asymptoticUpper (k : Nat) : ∃ N, ∀ n ≥ N,
    (Xalt n+1)^k ≤ n^((k+1)*F n) := by
  refine ⟨4^k+1,fun n hn => ?_⟩
  have b := upper n n
  rw [centerW] at b
  have e : d n ≤ F n := by unfold d;omega
  have a : Xalt n+1 ≤ (4*n)^F n := by
    apply Nat.le_trans b
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0<n+1) e))
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by have : 0<4^k := Nat.pow_pos (by decide);omega) _
  apply Nat.le_trans (Nat.pow_le_pow_left a k)
  rw [← Nat.pow_mul,Nat.mul_comm (F n),Nat.pow_mul,Nat.pow_mul n (k+1)]
  apply Nat.pow_le_pow_left
  rw [Nat.mul_pow,Nat.pow_succ,Nat.mul_comm (n^k)]
  exact Nat.mul_le_mul_right _ (by omega)

theorem sameGrowth (k : Nat) : ∃ N, ∀ n ≥ N,
    n^(k*fib (n+2)) ≤ (Xalt n+1)^(k+1) ∧ (Xalt n+1)^k ≤ n^((k+1)*fib (n+2)) ∧
    bit (Xalt n) = true := by
  obtain ⟨a,u⟩ := Scale.asymptoticLower k
  obtain ⟨b,v⟩ := ControlRate.asymptoticUpper k
  exact ⟨a+b,fun n hn => ⟨Nat.le_trans (u n (by omega))
    (Nat.pow_le_pow_left (Nat.add_le_add_right (dominates n 0) 1) _),
    v n (by omega),constant _ rules.1 n⟩⟩
end ControlRate

/-! ## Source -/

namespace Source
open U2 Visibility Lift

def mark (j d : Nat) := D (j+2) (j+d-1) && !(D (j+1) (j+d-1))

theorem physical (m d : Nat) :
    mark (m+1) d = (orbit r30 (m+d) (-(d:Int)+1) && !orbit r30 (m+d) (-(d:Int))) := by
  unfold mark
  rw [show m+1+d-1=m+d by omega,left,left m]
  rw [show (↑(m+1:Nat):Int)-↑(m+d:Nat) = -(d:Int)+1 by omega,
      show (m:Int)-↑(m+d:Nat) = -(d:Int) by omega]

theorem force (m d : Nat) :
    run side (m+d+1) (-(d:Int)) =
      run side (m+d) (-(d:Int)-1) + run side (m+d) (-(d:Int)) + (mark (m+1) d).toNat := by
  rw [run,side,reduction _ side_ok,reduction _ side_ok,physical]

theorem record_mark (m : Nat) (h : Q m < Q (m+1)) :
    Least (mark (m+1)) (Q m * 2) := by
  have a := local_record m
  have b : P m ≤ Q m := (minimal _).2.2 _ (Nat.pow_pos (by decide))
      (shared (m+2) _ (by omega))
  have eq : Q (m+1) = P (m+1) := by omega
  have z : Least (D (m+1+2)) (Q m * 2) := by
    rw [← record m h,eq]
    exact minimal _
  obtain ⟨T,g⟩ := reset m h
  have same (d : Nat) (hd : T ≤ d) :
      mark (m+1) d = D (m+1+2) (m+d) := by
    unfold mark
    rw [show m+1+d-1=m+d by omega,g _ (by omega)]
    simp
  obtain ⟨s,u⟩ := z.2.1
  refine ⟨z.1,⟨T+s,fun d hd => ?_⟩,?_⟩
  · rw [same _ (by omega),same d (by omega),← Nat.add_assoc,u _ (by omega)]
  · rintro q hq ⟨v,f⟩
    apply z.2.2 _ hq
    refine ⟨m+T+v,fun t ht => ?_⟩
    have e := f (t-m) (by omega)
    rw [same _ (by omega),same _ (by omega),← Nat.add_assoc,
      Nat.add_sub_of_le (by omega)] at e
    exact e

theorem unbounded_mark (N : Nat) :
    ∃ m ≥ N, Least (mark (m+1)) (Q m * 2) ∧ Q (m+1) = Q m * 2 := by
  obtain ⟨m,a,h,e⟩ := infinitely_many_doublings N
  exact ⟨m,a,record_mark m h,e⟩
end Source

/-! ## Telescope -/

namespace Slices
open U2 Visibility Newton Source
def b (j d : Nat) := D (j+2) (j+d)
def src : Nat → S
| 0 => fun _ => true
| j+1 => mark (j+1)

/-- Coefficients of f(z²/(1+z))/(1+z) in characteristic two. -/
def B (f : S) : Nat → Bool
| 0 => f 0
| 1 => f 0
| n+2 => B f (n+1) ^^ B (sh f) n

def G : Nat → S
| 0 => B (src 0)
| j+1 => fun n => G j n ^^ (if j+1 ≤ n then B (src (j+1)) (n-(j+1)) else false)

theorem distrib (f g : S) (n : Nat) :
    B (plus f g) n = (B f n ^^ B g n) := by
  induction n using Nat.strongRecOn generalizing f g with
  | ind n ih =>
    match n with
    | 0 | 1 => rfl
    | n+2 =>
      rw [B,B.eq_3 f,B.eq_3 g,ih (n+1) (by omega),
          show sh (plus f g) = plus (sh f) (sh g) by rfl,ih n (by omega)]
      cases B f (n+1) <;> cases B g (n+1) <;> cases B (sh f) n <;> cases B (sh g) n <;> rfl

theorem atCenter (j : Nat) : b j 0 = C j := by
  rw [b,left,Nat.add_zero,Int.sub_self]; rfl

theorem init0 : b 0 = src 0 := funext (fun d => by
  unfold b; rw [leading]; rfl)

theorem init1 : src 1 = plus (b 1) (b 0) := by
  funext d
  change mark 1 d = _
  rw [mark,show 1+d-1=d by omega,leading]
  unfold plus b
  rw [show 1+d=d+1 by omega,first86,leading]
  simp

theorem source_step (j : Nat) :
    src (j+2) = plus (plus (b (j+2)) (b (j+1))) (sh (b j)) := by
  funext d
  rw [src,mark,show j+1+1+d-1=j+1+d by omega]
  unfold plus sh b
  rw [show j+2+d=j+1+d+1 by omega,show j+(d+1)=j+1+d by omega,regrec (j+2)]
  generalize D (j+2) (j+1+d) = x
  generalize D (j+2+1) (j+1+d) = y
  generalize D (j+2+2) (j+1+d) = z
  cases x <;> cases y <;> cases z <;> rfl

theorem insert (j n : Nat) :
    G (j+1) (j+1+n) = (G j (j+1+n) ^^ B (src (j+1)) n) := by
  simp [G,Nat.le_add_right]

theorem telescope (j n : Nat) :
    G (j+1) (j+1+n) =
      (B (b (j+1)) n ^^ B (b j) (n+1) ^^ B (b j) n) := by
  induction j generalizing n with
  | zero =>
    rw [insert,G,← init0,init1,distrib,show 0+1+n=n+1 by omega]
    cases B (b 0) (n+1) <;> cases B (b 1) n <;> cases B (b 0) n <;> rfl
  | succ j ih =>
    rw [insert,show j+1+1+n=j+1+(n+1) by omega,ih,source_step,
        distrib,distrib,B.eq_3 (b j) n]
    generalize B (b (j+1)) (n+1) = a
    generalize B (b j) (n+1) = c
    generalize B (sh (b j)) n = d
    generalize B (b (j+2)) n = e
    generalize B (b (j+1)) n = f
    cases a <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

theorem prefix_eq (J t : Nat) (h : t ≤ J) : G J t = C t := by
  induction J with
  | zero =>
    have : t=0 := by omega
    subst t; rw [G,← init0,B,atCenter]
  | succ J ih =>
    by_cases q : t=J+1
    · subst t
      have a := telescope J 0
      simp only [Nat.add_zero,B,atCenter] at a
      simpa using a
    simp [G,show ¬ J+1 ≤ t by omega,ih (by omega)]
end Slices

/-! ## PeriodTransfer -/

namespace Slices
open U2 Visibility Newton

def dropN (f : S) (d : Nat) : S := fun i => f (i+d)
def M (f : S) (d : Nat) : S := fun i => f (i+d) ^^ f (i+d+d)

theorem doubled (f : S) (d : Nat) : M (M f d) d = M f (d*2) := by
  funext i
  simp only [M, show i+d+d=i+d*2 by omega,show i+d*2+d+d=i+d*2+d*2 by omega]
  simp

theorem jump (f : S) (k : Nat) :
    M (B f) (2^k) = B (dropN f (2^k)) := by
  induction k generalizing f with
  | zero =>
    funext i
    change (B f (i+1) ^^ B f (i+2)) = B (sh f) i
    rw [B.eq_3 f i]; simp
  | succ k ih =>
    rw [Nat.pow_succ,← doubled,ih,ih]
    congr 1
    funext i
    unfold dropN
    rw [show i+2^k+2^k=i+2^k*2 by omega]

theorem inject (f g : S) (h : B f = B g) : f=g := by
  have e (i : Nat) : B (dropN f i) = B (dropN g i) := by
    induction i with
    | zero => exact h
    | succ i ih =>
      have u := congrArg (fun s => M s (2^0)) ih
      rw [jump,jump] at u
      have l (s : S) : dropN (dropN s i) (2^0) = dropN s (i+1) := by
        funext t; unfold dropN; rw [show t+2^0+i=t+(i+1) by omega]
      rwa [l,l] at u
  funext i
  have u := congrFun (e i) 0
  simpa [B,dropN] using u

theorem divides_aux (d k : Nat) (h : d ∣ 3*2^k) (a : d%2=1) : d ∣ 3 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc] at h
    obtain ⟨m,e⟩ := h
    have v := congrArg (fun x : Nat => x%2) e
    rw [Nat.mul_mod d m,a] at v
    have z : m=2*(m/2) := by omega
    apply ih
    refine ⟨m/2,?_⟩
    rw [z,Nat.mul_left_comm] at e
    omega

theorem exact_B (f : S) (k : Nat)
    (periodic : Per f (2^k*2)) (short : ¬ Per f (2^k)) :
    Least (B f) (3*(2^k*2)) := by
  let r := 2^k
  let s := B f
  have rp : 0 < r := Nat.pow_pos (by decide)
  have full : M s (r*2) = s := by
    change M (B f) (2^k*2) = B f
    rw [← Nat.pow_succ,jump,show dropN f (2^(k+1))=f by
      funext i; rw [dropN,Nat.pow_succ]; exact periodic i]
  have low : M s r ≠ s := by
    intro e
    unfold s r at e
    rw [jump] at e
    exact short (fun t => congrFun (inject _ _ e) t)
  have rel (i : Nat) : (s (i+2*r) ^^ s (i+4*r)) = s i := by
    have := congrFun full i
    unfold M at this
    rwa [show i+r*2+r*2=i+4*r by omega,show i+r*2=i+2*r by omega] at this
  have all : Per s (3*(r*2)) := by
    intro i
    have a := rel i
    have b := rel (i+2*r)
    rw [show i+2*r+2*r=i+4*r by omega,show i+2*r+4*r=i+3*(r*2) by omega] at b
    rw [← a,← b]; cases s (i+4*r) <;> cases s (i+3*(r*2)) <;> rfl
  have big : ¬ Per s (r*2) := by
    intro w
    have a (i : Nat) : s i = false := by
      have b := congrFun full i
      unfold M at b
      rw [w (i+r*2),w i] at b; simpa using b.symm
    apply low; funext i; simp [M,a]
  have mid : ¬ Per s (3*r) := by
    intro w
    apply low; funext i
    have a := rel i
    rw [show i+4*r=i+r+3*r by omega,w,Bool.xor_comm,show i+2*r=i+r+r by omega] at a
    exact a
  have hp : 0 < 3*(r*2) := by omega
  have ht : Tail s (3*(r*2)) := ⟨0,fun i _ => all i⟩
  obtain ⟨p,hp'⟩ := least_exists _ hp ht
  obtain ⟨d,e⟩ := least_dvd hp' ht
  have pos := hp'.1
  have z : 0 < d := Nat.pos_of_ne_zero (by intro u; rw [u,Nat.mul_zero] at e; omega)
  have rep (l n : Nat) (hn : p*l=n) : Per s n := by
    subst n
    exact pure_tail hp all (multiple hp'.2.1 l)
  by_cases a : d%2=0
  · have b : d=d/2*2 := by omega
    rw [b,← Nat.mul_assoc p] at e
    exact False.elim (mid (rep (d/2) _ (by omega)))
  have u := divides_aux d (k+1) (by rw [Nat.pow_succ]; exact ⟨p,e.trans (Nat.mul_comm _ _)⟩)
    (by omega)
  obtain ⟨l,g⟩ := u
  have v := Nat.le_of_dvd (by decide : 0<3) (show d ∣ 3 from ⟨l,g⟩)
  have h : d=1 ∨ d=3 := by omega
  rcases h with h|h
  · rw [h,Nat.mul_one] at e
    change Least s (3*(r*2))
    rwa [e]
  rw [h] at e
  exact False.elim (big (rep 1 _ (by omega)))

theorem vanish (f : S) (h : ∀ i, f i = false) (n : Nat) : B f n = false := by
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    match n with
    | 0 | 1 => exact h 0
    | n+2 =>
      rw [B,ih (n+1) (by omega) _ h,ih n (by omega) (sh f) (fun j => h (j+1))]
      rfl

theorem extract (m k : Nat) (off : ∀ i, b m (i+2^k)=false) :
    M (dropN (G (m+1)) (m+1)) (2^k) = B (dropN (b (m+1)) (2^k)) := by
  have z (i : Nat) : (B (b m) (i+2^k) ^^ B (b m) (i+2^k+2^k)) = false := by
    have e := congrFun (jump (b m) k) i
    exact e.trans (vanish _ off i)
  have a (i : Nat) : B (b m) (i+2^k) = B (b m) (i+2^k+2^k) := by
    have e := z i
    exact (show ∀ x y : Bool, (x ^^ y) = false → x = y by decide) _ _ e
  rw [← jump]
  funext i
  simp only [M,dropN,Nat.add_comm (i+2^k) (m+1),Nat.add_comm (i+2^k+2^k) (m+1),
     telescope,show i+2^k+1=i+1+2^k by omega,show i+2^k+2^k+1=i+1+2^k+2^k by omega]
  rw [a (i+1),a i]
  cases B (b m) (i+1+2^k+2^k) <;> cases B (b m) (i+2^k+2^k) <;>
    cases B (b (m+1)) (i+2^k) <;> cases B (b (m+1)) (i+2^k+2^k) <;> rfl

theorem transfer (m : Nat) (h : Q m < Q (m+1)) :
    ∃ k, Least (M (dropN (G (m+1)) (m+1)) (2^k)) (3*(Q m*2)) := by
  have a := local_record m
  have bnd : P m ≤ Q m := (minimal _).2.2 _ (Nat.pow_pos (by decide))
      (shared (m+2) _ (by omega))
  have eq : Q (m+1) = P (m+1) := by omega
  have z : Least (D (m+1+2)) (Q m * 2) := by
    rw [← record m h,eq]
    exact minimal _
  obtain ⟨T,g⟩ := reset m h
  obtain ⟨U,u⟩ := z.2.1
  let k := T+U
  have high : T+U < 2^k := Nat.lt_two_pow_self
  refine ⟨k,?_⟩
  rw [extract _ _ (by intro i; unfold b; apply g; omega)]
  apply exact_B _ (peak (m+2))
  · intro i
    change D (m+1+2) (m+1+(i+Q m*2+2^k)) = D (m+1+2) (m+1+(i+2^k))
    rw [show m+1+(i+Q m*2+2^k)=m+1+(i+2^k)+Q m*2 by omega,u _ (by omega)]
  · intro bad
    have pos : 0 < Q m := Nat.pow_pos (by decide)
    have v : Tail (D (m+1+2)) (Q m) := by
      refine ⟨m+1+2^k,fun i hi => ?_⟩
      have e := bad (i-(m+1+2^k))
      change D (m+1+2) (m+1+(i-(m+1+2^k)+Q m+2^k)) =
        D (m+1+2) (m+1+(i-(m+1+2^k)+2^k)) at e
      rwa [show m+1+(i-(m+1+2^k)+Q m+2^k)=i+Q m by omega,
        show m+1+(i-(m+1+2^k)+2^k)=i by omega] at e
    have := z.2.2 _ pos v
    omega

theorem divisible (m p : Nat) (h : Q m < Q (m+1)) (hp : Tail (G (m+1)) p) :
    6 * Q m ∣ p := by
  obtain ⟨k,least⟩ := transfer m h
  rw [show 6*Q m=3*(Q m*2) by omega]
  apply least_dvd least
  obtain ⟨T,g⟩ := hp
  refine ⟨T,fun i hi => ?_⟩
  unfold M dropN
  rw [show i+p+2^k+(m+1)=i+2^k+(m+1)+p by omega,
    show i+p+2^k+2^k+(m+1)=i+2^k+2^k+(m+1)+p by omega,g _ (Nat.le_trans hi (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))),g _ (Nat.le_trans hi (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)))]

end Slices

/-! ## IntegerSlices -/

namespace IntegralSlices
open Lift Slices Source Newton U2

def Y (j d : Nat) := run side (j+d) (-(d:Int))
def impulse (j d : Nat) := (src j d).toNat

theorem out (n : Nat) (i : Int) (h : i < -(n:Int)) : run side n i = 0 := by
  induction n generalizing i with
  | zero => simp [run,show i ≠ 0 by omega]
  | succ n ih =>
    rw [run,ih _ (by omega),ih i (by omega),ih _ (by omega)]; rfl

theorem edge_val (d : Nat) : Y 0 d = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    unfold Y at *
    rw [Nat.zero_add] at *
    rw [run,side,out d _ (by omega),out d _ (by omega),
      show -(↑(d+1:Nat):Int)+1= -(d:Int) by omega,ih]; rfl

theorem one_val (d : Nat) : Y 1 d = Y 0 d + impulse 1 d := by
  unfold Y impulse
  rw [show 1+d=0+d+1 by omega,force 0 d,
      out (0+d) (-(d:Int)-1) (by omega),Nat.zero_add (run side _ _)]
  rfl

theorem recY (j d : Nat) : Y (j+2) d = Y (j+1) d + Y j (d+1) + impulse (j+2) d := by
  unfold Y impulse
  rw [show j+2+d=j+1+d+1 by omega,force (j+1) d, Nat.add_comm (run side _ _),
      show j+1+d=j+(d+1) by omega,show -(d:Int)-1= -(↑(d+1:Nat):Int) by omega]
  rfl

def paths (f : Nat → Nat) : Nat → Nat
 | 0 => f 0
 | 1 => f 0
 | n+2 => paths f (n+1) + paths (fun d => f (d+1)) n
def partialSum (j d : Nat) : Nat → Nat
 | 0 => impulse j d
 | n+1 => paths (fun i => impulse j (d+i)) (n+1) + partialSum (j+1) d n

theorem readParity (f : S) (n : Nat) :
    bit (paths (fun d => (f d).toNat) n) = B f n := by
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    match n with
    | 0 | 1 => exact bit_bool _
    | n+2 =>
      rw [paths,bit_add,ih (n+1) (by omega),B.eq_3]; exact congrArg (fun x => B f (n+1) ^^ x) (ih n (by omega) (sh f))

theorem recSum (j d n : Nat) :
    partialSum j d (n+2) = partialSum j d (n+1) + partialSum j (d+1) n + impulse (j+n+2) d := by
  induction n generalizing j with
  | zero =>
    simp only [partialSum,paths,Nat.add_zero]
    ac_rfl
  | succ n ih =>
    rw [partialSum,paths,ih (j+1),partialSum.eq_2 j d (n+1),partialSum.eq_2 j (d+1) n]
    have eq : (fun i => impulse j (d+(i+1))) = (fun i => impulse j (d+1+i)) := by
      funext i; rw [show d+(i+1)=d+1+i by omega]
    rw [eq,show j+1+n+2=j+(n+1)+2 by omega]; omega

theorem decomposition (n d : Nat) : Y n d = partialSum 0 d n := by
  induction n using Nat.strongRecOn generalizing d with
  | ind n ih =>
    match n with
    | 0 => rw [edge_val]; rfl
    | 1 => rw [one_val,edge_val,partialSum,paths,partialSum]; rfl
    | n+2 =>
      rw [recY,ih (n+1) (by omega),ih n (by omega),recSum,Nat.zero_add]

theorem center (n : Nat) : run side n 0 = partialSum 0 0 n := by
  simpa [Y] using decomposition n 0
end IntegralSlices

/-! ## Binomial -/

namespace IntegralSlices
def choose : Nat → Nat → Nat
 | _,0 => 1
 | 0,_+1 => 0
 | n+1,k+1 => choose n (k+1)+choose n k

theorem over (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [choose,ih _ (by omega),ih _ (by omega)]

def weight (n d : Nat) := choose (n-d) d
theorem vanish (n d : Nat) (h : n < 2*d) : weight n d = 0 :=
  over _ _ (by omega)
theorem identity (n d : Nat) : weight (n+2) (d+1) =
    weight (n+1) (d+1)+weight n d := by
  by_cases a : n<d
  · rw [vanish _ _ (by omega),vanish (n+1) _ (by omega),vanish _ _ (by omega)]
  unfold weight
  rw [show n+2-(d+1)=n-d+1 by omega,show n+1-(d+1)=n-d by omega,choose]

def sum (f : Nat → Nat) : Nat → Nat
 | 0 => 0
 | k+1 => sum f k + f k

def formula (f : Nat → Nat) (n k : Nat) := sum (fun d => f d * weight n d) k

theorem sumRule (f : Nat → Nat) (n k : Nat) :
    formula f (n+2) (k+1) = formula f (n+1) (k+1) + formula (fun i => f (i+1)) n k := by
  unfold formula
  induction k with
  | zero => simp [sum,weight,choose]
  | succ k ih =>
    rw [sum,ih,sum.eq_2 (fun d => f d * weight (n+1) d) (k+1),
      sum.eq_2 (fun d => f (d+1)*weight n d) k,identity,Nat.mul_add]
    dsimp only; omega

theorem tiny (f : Nat → Nat) (n k : Nat) (h : n≤1) :
    formula f n (k+1) = f 0 := by
  unfold formula
  induction k with
  | zero => simp [sum,weight,choose]
  | succ k ih => rw [sum,ih,vanish n _ (by omega),Nat.mul_zero,Nat.add_zero]

theorem expansion (f : Nat → Nat) (n k : Nat) (h : n<2*k) :
    paths f n = formula f n k := by
  induction n using Nat.strongRecOn generalizing k f with
  | ind n ih =>
    cases k with
    | zero => omega
    | succ k =>
      match n with
      | 0 | 1 => rw [tiny _ _ _ (by omega)]; rfl
      | n+2 =>
        rw [paths,ih (n+1) (by omega) _ _ (show n+1<2*(k+1) by omega),
          ih n (by omega) _ _ (show n<2*k by omega),sumRule]

def allSlices (j : Nat) : Nat → Nat
 | 0 => impulse j 0
 | n+1 => formula (impulse j) (n+1) ((n+1)/2+1) + allSlices (j+1) n

theorem expand_all (n j : Nat) : partialSum j 0 n = allSlices j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [partialSum,allSlices,ih,show (fun i => impulse j (0+i)) = impulse j by simp,
        expansion _ _ ((n+1)/2+1) (by omega)]

theorem binomial_center (n : Nat) : Lift.run Lift.side n 0 = allSlices 0 n := by
  rw [center,expand_all]
end IntegralSlices

/-! ## FibSlices -/

namespace Smooth
open IntegralSlices Lift U2 Newton Slices

def A (f : S) (d n : Nat) := paths (fun i => (f (d+i)).toNat) n
def F (n : Nat) := fib (n+1)
theorem ff (n : Nat) : F (n+2) = F (n+1)+F n := fib.eq_3 _
theorem fp (n : Nat) : 1 ≤ F n := fib_pos _
theorem fi (n : Nat) : F n ≤ F (n+1) := by
  cases n with
  | zero => decide
  | succ n => rw [ff]; omega
theorem f2 (n : Nat) : F (n+1) ≤ 2*F n := by
  cases n with
  | zero => decide
  | succ n => rw [ff];have := fi n;omega

theorem af (f : S) (d n : Nat) : A f d (n+2) = A f d (n+1) + A f (d+1) n := by
  unfold A
  rw [paths,show (fun i => (f (d+(i+1))).toNat)=(fun i => (f (d+1+i)).toNat) by
    funext i;rw [show d+(i+1)=d+1+i by omega]]

theorem ab (f : S) (d n : Nat) : A f d n ≤ F n := by
  induction n using Nat.strongRecOn generalizing d with
  | ind n ih =>
    match n with
    | 0 | 1 => cases e : f d <;> simp [A,paths,e,F,fib]
    | n+2 => rw [af,ff]; exact Nat.add_le_add (ih _ (by omega) d) (ih _ (by omega) (d+1))

theorem a0 (d n : Nat) : A (src 0) d n = F n := by
  induction n using Nat.strongRecOn generalizing d with
  | ind n ih =>
    match n with
    | 0 | 1 => rfl
    | n+2 => rw [af,ff,ih _ (by omega),ih n (by omega)]

theorem hs (j n : Nat) :
    partialSum j 0 (n+1) = A (src j) 0 (n+1) + partialSum (j+1) 0 n := rfl
theorem band (j n : Nat) : partialSum j 0 n + 1 ≤ F (n+2) := by
  induction n generalizing j with
  | zero =>
    change (src j 0).toNat + 1 ≤ 2
    cases src j 0 <;> decide
  | succ n ih =>
    rw [hs,ff (n+1),show n+1+1=n+2 by rfl]
    have := ih (j+1)
    have := ab (src j) 0 (n+1)
    omega

theorem sandwich (n : Nat) :
    F n ≤ run side n 0 ∧ run side n 0 + 1 ≤ F (n+2) := by
  rw [center]
  refine ⟨?_,band _ _⟩
  cases n with
  | zero => decide
  | succ n => rw [hs,a0];omega

def mass (f : S) (T p : Nat) := sum (fun i => (f (T+i)).toNat) p

theorem periodicA (f : S) (T p : Nat) (h : ∀ i ≥ T, f (i+p)=f i)
    (d n : Nat) (hd : T ≤ d) : A f (d+p) n = A f d n := by
  unfold A
  congr 1
  funext i
  rw [show d+p+i=d+i+p by omega,h _ (by omega)]

theorem slide (f : Nat → Nat) (p : Nat) :
    sum (fun i => f (i+1)) p + f 0 = sum f p + f p := by
  induction p with
  | zero => rfl
  | succ p ih => rw [sum,sum.eq_2 f];omega

theorem linear (f g : Nat → Nat) (p : Nat) :
    sum (fun i => f i+g i) p = sum f p+sum g p := by
  induction p with
  | zero => rfl
  | succ p ih => rw [sum,sum.eq_2 f,sum.eq_2 g,ih];omega

theorem massA (f : S) (p T : Nat) (h : ∀ i ≥ T, f (i+p)=f i)
    (n : Nat) : sum (fun i => A f (T+i) n) p = mass f T p * F n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 => simp [A,paths,mass,F,fib]
    | n+2 =>
      have s := slide (fun i => A f (T+i) n) p
      simp only [Nat.add_zero,periodicA f T p h T n (by omega),Nat.add_right_cancel_iff] at s
      simp only [af]
      rw [linear (fun i => A f (T+i) (n+1)) (fun i => A f (T+i+1) n)]
      simp only [Nat.add_assoc T]
      rw [s,ih (n+1) (by omega),ih n (by omega),ff,Nat.mul_add]

def isum (f : Nat → Int) : Nat → Int
| 0 => 0
| n+1 => isum f n + f n

theorem izero (g : Nat → Nat) (p : Nat) :
    isum (fun i => (p:Int)*g i - sum g p) p = 0 := by
  have h (n : Nat) : isum (fun i => (p:Int)*g i - sum g p) n =
      (p:Int)*sum g n - (n:Int)*sum g p := by
    induction n with
    | zero => simp [isum,sum]
    | succ n ih => rw [isum,ih,sum.eq_2 g n];grind
  rw [h];omega

theorem witness (f : Nat → Int) (p : Nat) (hp : 0 < p) (h : isum f p = 0) :
    ∃ i < p, f i ≤ 0 := by
  apply Classical.byContradiction; intro hn
  have z (n : Nat) (a : n ≤ p) : (n:Int) ≤ isum f n := by
    induction n with
    | zero => simp [isum]
    | succ n ih =>
      have u : 0 < f n := Int.lt_of_not_ge (fun e => hn ⟨n,by omega,e⟩)
      rw [isum]; have := ih (by omega);omega
  have := z p (by omega); omega

theorem shiftZero (z : Nat → Int) (T p : Nat) (h : ∀ i ≥ T, z (i+p) = z i)
    (e : isum (fun i => z (T+i)) p = 0) (d : Nat) (hd : T ≤ d) :
    isum (fun i => z (d+i)) p = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction k with
  | zero => exact e
  | succ k ih =>
    have u (n : Nat) : isum (fun i => z (T+(k+1)+i)) n + z (T+k) =
        isum (fun i => z (T+k+i)) n + z (T+k+n) := by
      induction n with
      | zero => simp [isum]
      | succ n g =>
        rw [isum,isum.eq_2 (fun i => z (T+k+i)),show T+(k+1)+n=T+k+(n+1) by omega]
        omega
    have := u p
    rw [h _ (by omega),ih] at this;omega

def Stable (Z : Nat → Nat → Int) :=
  ∀ d n, Z d (n+2) = Z d (n+1)+Z (d+1) n

theorem reach (Z : Nat → Nat → Int) (recZ : Stable Z)
    (N : Nat) (h : ∀ d n, N ≤ n → 0 ≤ Z d n)
    (n d i k : Nat) (a : N < n) (b : 2*i ≤ k) :
    Z (d+i) n ≤ Z d (n+k) := by
  induction i generalizing d k with
  | zero =>
    induction k with
    | zero => exact Int.le_refl _
    | succ k ih =>
      by_cases q : k=0
      · subst k
        obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤n by omega)
        rw [show 1+j+1=j+2 by omega,recZ,show 1+j=j+1 by omega]
        have := h (d+1) j (by omega);rw [Nat.add_zero]; omega
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤k by omega)
      have v := ih (by omega)
      have u := recZ d (n+j)
      rw [show n+(1+j+1)=n+j+2 by omega]
      rw [show n+(1+j)=n+j+1 by omega] at v
      have := h (d+1) (n+j) (by omega);omega
  | succ i ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤k by omega)
    rw [show n+(2+j)=n+j+2 by omega,recZ,show d+(i+1)=d+1+i by omega]
    have := h d (n+j+1) (by omega);have := ih (d+1) j (by omega);omega

theorem doubleBound (n k : Nat) : F (n+k) ≤ 2^k * F n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,Nat.pow_succ,Nat.mul_comm (2^k),Nat.mul_assoc]
    exact Nat.le_trans (f2 _) (Nat.mul_le_mul_left _ ih)

theorem contract (Z : Nat → Nat → Int) (recZ : Stable Z)
    (D p : Nat) (boundZ : ∀ i j, Z i j ≤ (p:Int)*F j)
    (hit : ∀ d n, ∃ i, 2*i ≤ D ∧ Z (d+i) n ≤ 0) (k : Nat) :
    ∃ N, ∀ d n, N ≤ n → (k:Int)*Z d n ≤ F n := by
  let c := 2^D
  let E := c*(p+1)
  have cp : 1≤c := Nat.pow_pos (by decide)
  have ep : 1≤E := Nat.mul_pos cp (by omega)
  have aux (r : Nat) : ∃ N, ∀ d n, N≤n →
      ((c+r:Nat):Int)*Z d n ≤ (E:Int)*F n := by
    induction r with
    | zero =>
      refine ⟨0,fun d n _ => ?_⟩
      have := Int.mul_le_mul_of_nonneg_left (boundZ d n) (show (0:Int)≤c by omega)
      unfold E; grind
    | succ r ih =>
      obtain ⟨N,h⟩ := ih
      let g := fun d n => (E:Int)*F n - ((c+r:Nat):Int)*Z d n
      have recG : Stable g := by
        intro d n
        unfold g; rw [recZ,ff];grind
      have posG (d n : Nat) (hn : N≤n) : 0 ≤ g d n := by unfold g;have := h d n hn;omega
      refine ⟨N+D+1,fun d n hn => ?_⟩
      let m := n-D
      obtain ⟨i,u,v⟩ := hit d m
      have a := reach g recG N posG m d i D (by unfold m;omega) u
      rw [show m+D=n by unfold m;omega] at a
      have b : (E:Int)*F m ≤ g d n := by
        apply Int.le_trans _ a
        unfold g
        have := Int.mul_nonpos_of_nonneg_of_nonpos (show (0:Int)≤↑(c+r:Nat) by omega) v
        omega
      have w : F n ≤ c*F m := by
        have := doubleBound m D
        rwa [show m+D=n by unfold m;omega] at this
      have y := Int.mul_le_mul_of_nonneg_left (show (F n:Int) ≤ (c:Int)*F m by exact_mod_cast w)
        (show (0:Int) ≤ E by omega)
      have x := Int.mul_le_mul_of_nonneg_left b (show (0:Int) ≤ c by omega)
      have a1 : (c:Int)*Z d n ≤ (c:Int)*g d n := by
        by_cases q : Z d n ≤ 0
        · exact Int.mul_le_mul_of_nonneg_left (Int.le_trans q (posG d n (by omega))) (by omega)
        have z := Int.mul_le_mul_of_nonneg_right (show (c:Int)≤↑(c+r:Nat) by omega)
          (show 0≤Z d n by omega)
        have m1 := h d n (by omega)
        grind
      have a2 := Int.le_of_mul_le_mul_left a1 (by omega)
      unfold g at a2
      grind
  obtain ⟨N,h⟩ := aux (k*E)
  refine ⟨N,fun d n hn => ?_⟩
  have a := h d n hn
  by_cases q : Z d n ≤ 0
  · have := Int.mul_nonpos_of_nonneg_of_nonpos (show (0:Int)≤k by omega) q
    omega
  have b := Int.mul_nonneg (show (0:Int)≤c by omega) (show 0≤Z d n by omega)
  apply Int.le_of_mul_le_mul_left _ (show (0:Int) < E by omega)
  grind

def err (f : S) (T p d n : Nat) := (p:Int)*A f d n - (mass f T p:Int)*F n

theorem errRec (f : S) (T p : Nat) : Stable (err f T p) := by
  intro d n
  unfold err;rw [af,ff];grind

theorem totalErr (f : S) (T p : Nat) (h : ∀ i ≥ T, f (i+p)=f i)
    (n d : Nat) (hd : T≤d) :
    isum (fun i => err f T p (d+i) n) p = 0 := by
  apply shiftZero (fun i => err f T p i n) T p _ _ d hd
  · intro i hi
    unfold err;rw [periodicA f T p h _ _ hi]
  · have g := izero (fun i => A f (T+i) n) p
    rw [massA f p T h n,Int.natCast_mul] at g
    exact g

theorem signHit (z : Nat → Nat → Int) (T p : Nat) (hp : 0 < p)
    (a : ∀ n d, T ≤ d → isum (fun i => z (d+i) n) p = 0) (d n : Nat) :
    ∃ i, 2*i ≤ 2*(T+p) ∧ z (d+i) n ≤ 0 := by
  obtain ⟨i,u,v⟩ := witness _ p hp (a n (d+T) (by omega))
  exact ⟨T+i,by omega,by rw [← Nat.add_assoc];exact v⟩

theorem sliceLimit (f : S) (T p : Nat) (hp : 0<p) (h : ∀ i ≥ T, f (i+p)=f i)
    (K : Nat) : ∃ N, ∀ d n, N ≤ n → K * (err f T p d n).natAbs ≤ F n := by
  have b (d n : Nat) : err f T p d n ≤ (p:Int)*F n := by
    unfold err
    have := Nat.mul_le_mul_left p (ab f d n)
    rw [← Int.natCast_mul,← Int.natCast_mul,← Int.natCast_mul];omega
  have c (d n : Nat) : -err f T p d n ≤ (mass f T p:Int)*F n := by
    unfold err; rw [← Int.natCast_mul,← Int.natCast_mul]; omega
  have g : Stable (fun d n => -err f T p d n) := by
    intro d n;dsimp only;rw [errRec f T p d n];omega
  have s (n d : Nat) (hd : T ≤ d) : isum (fun i => -err f T p (d+i) n) p = 0 := by
    have v (j : Nat) : isum (fun i => -err f T p (d+i) n) j =
        -isum (fun i => err f T p (d+i) n) j := by
      induction j with
      | zero => rfl
      | succ j ih => rw [isum,isum.eq_2 (fun i => err f T p (d+i) n),ih];omega
    rw [v,totalErr _ _ _ h n d hd];rfl
  obtain ⟨M,u⟩ := contract _ (errRec f T p) _ _ b (signHit _ T p hp (totalErr _ _ _ h)) K
  obtain ⟨L,v⟩ := contract _ g _ _ c (signHit (fun d n => -err f T p d n) T p hp s) K
  refine ⟨M+L,fun d n hn => ?_⟩
  have y := u d n (by omega)
  have x := v d n (by omega)
  rw [Int.mul_neg] at x
  have z : ((K:Int)*err f T p d n).natAbs ≤ F n := by omega
  rwa [Int.natAbs_mul,Int.natAbs_natCast] at z

theorem allSlicesLimit (j K : Nat) :
    ∃ T p, 0<p ∧ (∀ i ≥ T, src j (i+p) = src j i) ∧
    ∃ N, ∀ d n, N≤n → K*(err (src j) T p d n).natAbs ≤ F n := by
  cases j with
  | zero =>
    exact ⟨0,1,by decide,fun _ _ => rfl,sliceLimit _ 0 1 (by decide) (fun _ _ => rfl) K⟩
  | succ j =>
    obtain ⟨s,a⟩ := shared (j+3) (j+3) (by omega)
    obtain ⟨t,b⟩ := shared (j+3) (j+2) (by omega)
    have h (i : Nat) (hi : s+t ≤ i) : src (j+1) (i+2^peak (j+3)) = src (j+1) i := by
      have pos : 0 < 2^peak (j+3) := Nat.pow_pos (by decide)
      rw [src,Source.mark,Source.mark,
        show j+1+(i+2^peak (j+3))-1=j+1+i-1+2^peak (j+3) by omega,
        a _ (by omega),b _ (by omega)]
    exact ⟨s+t,_,Nat.pow_pos (by decide),h,sliceLimit _ _ _ (Nat.pow_pos (by decide)) h K⟩
end Smooth

/-! ## Tails -/

namespace Smooth
open IntegralSlices Lift Slices U2

def initial : Nat → Nat → Nat → Nat
 | 0,_,_ => 0
 | k+1,j,n => A (src j) 0 n + initial k (j+1) (n-1)

theorem split (m j n : Nat) :
    partialSum j 0 (n+m) = initial m j (n+m) + partialSum (j+m) 0 n := by
  induction m generalizing j with
  | zero => simp [initial]
  | succ m ih =>
    rw [initial,← Nat.add_assoc,hs,ih,Nat.add_sub_cancel,
      show j+1+m=j+(m+1) by omega,Nat.add_assoc];omega

theorem scale (k n : Nat) : 2^k * F n ≤ F (n+2*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^k),Nat.mul_assoc,show n+2*(k+1)=n+2*k+2 by omega,ff]
    have := fi (n+2*k);omega

theorem uniformTail (k n : Nat) :
    let m := 2+2*k
    let h := run side (n+m) 0
    initial m 0 (n+m) ≤ h ∧ 2^k*(h-initial m 0 (n+m)) ≤ F (n+m) := by
  dsimp only
  rw [center,split,Nat.add_sub_cancel_left]
  refine ⟨Nat.le_add_right _ _,?_⟩
  have v := band (0+(2+2*k)) n
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_succ_le v))
  rw [← Nat.add_assoc n 2]
  exact scale k (n+2)
end Smooth

/-! ## Oriented -/

namespace Smooth
open IntegralSlices Lift Slices U2

def det (x y m : Nat) : Int := (y:Int)*F m - (x:Int)*F (m+1)
def Near (f : Nat → Nat) (m : Nat) := ∀ K : Nat, ∃ N, ∀ n ≥ N,
    K*(det (f n) (f (n+1)) (n+m)).natAbs ≤ F (n+m)^2

theorem cassini (m n : Nat) :
    (det (F n) (F (n+1)) (n+m)).natAbs ≤ 2*F (m+1) := by
  induction n with
  | zero =>
    simp only [det,Nat.zero_add,show F 0=1 by rfl,show F 1=1 by rfl]
    have := fi m; omega
  | succ n ih =>
    have eq : det (F (n+1)) (F (n+1+1)) (n+1+m) = - det (F n) (F (n+1)) (n+m) := by
      unfold det
      rw [show n+1+m=n+m+1 by omega,ff n,ff (n+m)]
      grind
    rw [eq,Int.natAbs_neg]; exact ih

theorem Fge (n m : Nat) : F n ≤ F (n+m) := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih => exact Nat.le_trans ih (fi (n+m))

theorem grows (B : Nat) : ∃ N, ∀ n ≥ N, B ≤ F n := by
  refine ⟨B+1,fun n h => ?_⟩
  have a := Scale.increasing (n-1)
  unfold Scale.F at a
  rw [show n-1+2=n+1 by omega] at a
  unfold F;omega

theorem piece (j m : Nat) : Near (A (src j) 0) m := by
  intro K
  obtain ⟨T,p,hp,h⟩ := (show ∃ T p, 0<p ∧ ∀ i ≥ T, src j (i+p)=src j i by
    obtain ⟨T,p,hp,h,_⟩ := allSlicesLimit j 1
    exact ⟨T,p,hp,h⟩)
  let f := src j
  let a := mass f T p
  let e := err f T p 0
  obtain ⟨N,v⟩ := sliceLimit f T p hp h (8*K)
  obtain ⟨M,u⟩ := grows (2*K*a*(2*F (m+1)))
  refine ⟨N+M,fun n hn => ?_⟩
  let l := n+m
  let D := det (A f 0 n) (A f 0 (n+1)) l
  have eq : (p:Int)*D = e (n+1)*F l - e n*F (l+1) +
      (a:Int)*det (F n) (F (n+1)) l := by
    unfold D det e err a; grind
  have b := Int.natAbs_add_le (e (n+1)*F l - e n*F (l+1)) ((a:Int)*det (F n) (F (n+1)) l)
  have c := Int.natAbs_sub_le (e (n+1)*F l) (e n*F (l+1))
  rw [← eq] at b
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at b c
  have d : D.natAbs ≤ (e (n+1)).natAbs*F l + (e n).natAbs*F (l+1) + a*(2*F (m+1)) := by
    apply Nat.le_trans (Nat.le_mul_of_pos_left _ hp)
    apply Nat.le_trans b
    exact Nat.add_le_add c (Nat.mul_le_mul_left _ (cassini m n))
  have b1 : 8*K*(e (n+1)).natAbs ≤ 2*F l :=
    Nat.le_trans (v 0 _ (by omega)) (Nat.le_trans (f2 _) (Nat.mul_le_mul_left 2 (Fge _ _)))
  have b2 : 8*K*(e n).natAbs ≤ F l := Nat.le_trans (v 0 _ (by omega)) (Fge _ _)
  have b3 : 2*K*a*(2*F (m+1)) ≤ F l := u _ (by unfold l;omega)
  have d1 := Nat.mul_le_mul_right (F l) b1
  have d2 := Nat.mul_le_mul b2 (f2 l)
  have d3 := Nat.le_trans b3 (Nat.le_mul_of_pos_right (F l) (fp l))
  change K*D.natAbs ≤ F l ^ 2
  apply Nat.le_trans (Nat.mul_le_mul_left K d)
  grind

theorem addDet (a b c d n : Nat) :
    (det (a+c) (b+d) n).natAbs ≤ (det a b n).natAbs+(det c d n).natAbs := by
  rw [show det (a+c) (b+d) n = det a b n + det c d n by unfold det;grind]
  exact Int.natAbs_add_le _ _

theorem finiteNear (k j m : Nat) : Near (initial k j) m := by
  induction k generalizing j m with
  | zero =>
    intro K; exact ⟨0,fun _ _ => by simp [initial,det]⟩
  | succ k ih =>
    intro K
    obtain ⟨N,h⟩ := piece j m (2*K)
    obtain ⟨M,u⟩ := ih (j+1) (m+1) (2*K)
    refine ⟨N+M+1,fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ n =>
      rw [initial,initial.eq_2 j (n+1+1) k,Nat.add_sub_cancel,Nat.add_sub_cancel]
      have a := h (n+1) (by omega)
      have b := u n (by omega)
      rw [show n+(m+1)=n+1+m by omega] at b
      apply Nat.le_trans (Nat.mul_le_mul_left K (addDet _ _ _ _ _))
      rw [Nat.mul_add]
      rw [Nat.mul_assoc 2 K] at a b
      omega

theorem orientedRatio : Near (fun n => run side n 0) 0 := by
  intro K
  let k := 8*K
  let m := 2+2*k
  obtain ⟨N,h⟩ := finiteNear m 0 0 (2*K)
  refine ⟨N+m,fun n hn => ?_⟩
  let g := fun i => run side i 0 - initial m 0 i
  have t (i : Nat) (hi : m ≤ i) :
      run side i 0 = initial m 0 i + g i ∧ 8*K*g i ≤ F i := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm m d]
    have z := uniformTail k d
    exact ⟨(Nat.add_sub_of_le z.1).symm,Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self)) z.2⟩
  have a := t n (by omega)
  have b := t (n+1) (by omega)
  have c := h n (by omega)
  simp only [Nat.add_zero] at c ⊢
  rw [a.1,b.1]
  apply Nat.le_trans (Nat.mul_le_mul_left K (addDet _ _ _ _ _))
  have d : (det (g n) (g (n+1)) n).natAbs ≤ g (n+1)*F n + g n*F (n+1) := by
    unfold det
    have := Int.natAbs_sub_le ((g (n+1):Int)*F n) ((g n:Int)*F (n+1))
    simpa [Int.natAbs_mul] using this
  have e := Nat.mul_le_mul_right (F n) (Nat.le_trans b.2 (f2 n))
  have r := Nat.mul_le_mul a.2 (f2 n)
  apply Nat.le_trans (Nat.mul_le_mul_left K (Nat.add_le_add (Nat.le_refl _) d))
  grind
end Smooth

/-! ## Statements in the kit coordinates -/

open U2 Lift
theorem sameCell (t : Nat) (x : Int) :
    orbit r30 t x = Rule30Jen.cell t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [orbit,Rule30Jen.cell,ih,ih,ih]; rfl

theorem kitDiagonal (m t : Nat) : D (m+2) t = Rule30Diagonals.D m t := by
  rw [Visibility.left,sameCell]; rfl

theorem fourLifts (t : Nat) (x : Int) :
    bit (run pas t x) = Rule30Jen.cell t x ∧
    bit (run side t x) = Rule30Jen.cell t x ∧
    bit (run tri t x) = Rule30Jen.cell t x ∧
    bit (run full t x) = Rule30Jen.cell t x := by
  rw [reduction _ pas_ok,reduction _ side_ok,reduction _ tri_ok,reduction _ full_ok,sameCell]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem binomialParity (t : Nat) :
    bit (IntegralSlices.allSlices 0 t) = Rule30Prize.center t := by
  rw [← IntegralSlices.binomial_center]
  exact (fourLifts t 0).2.1

/-- A periodic spaced Boolean difference gives an explicit period of the source. -/
theorem recoverPeriod (f : Nat → Bool) (a d p : Nat)
    (h : Tail (Slices.M (Slices.dropN f a) d) p) :
    Tail f (d*p + d*p) := by
  obtain ⟨T,hT⟩ := multiple h d
  rw [Nat.mul_comm p d] at hT
  let g := fun t => f (t+d*p) ^^ f t
  have move (t : Nat) (ht : T+d+a ≤ t) : g (t+d) = g t := by
    have e := hT (t-d-a) (by omega)
    simp only [Slices.M,Slices.dropN,
      show t-d-a+d*p+d+a = t+d*p by omega,
      show t-d-a+d*p+d+d+a = t+d+d*p by omega,
      show t-d-a+d+a = t by omega,
      show t-d-a+d+d+a = t+d by omega] at e
    unfold g
    cases b : f (t+d*p) <;> cases c : f (t+d+d*p) <;>
      cases u : f t <;> cases v : f (t+d) <;> simp_all
  obtain ⟨U,hU⟩ := multiple (show Tail g d from ⟨T+d+a,move⟩) p
  refine ⟨U,fun t ht => ?_⟩
  have e := hU t ht
  unfold g at e
  rw [← Nat.add_assoc]
  cases b : f (t+d*p+d*p) <;> cases c : f (t+d*p) <;> cases v : f t <;>
    simp [b,c,v] at e ⊢

theorem leastAtRecord (m : Nat) (h : Q m < Q (m+1)) :
    ∃ k p, Least (Slices.G (m+1)) p ∧ 6 * Q m ∣ p ∧ p ∣ 6 * Q m * 2^(k+1) := by
  obtain ⟨k,w⟩ := Slices.transfer m h
  have t := recoverPeriod _ _ _ _ w.2.1
  rw [← Nat.mul_two, Nat.mul_comm (2^k), Nat.mul_assoc, ← Nat.pow_succ,
    show 3*(Q m*2)=6*Q m by omega] at t
  have pos : 0 < 6*Q m := Nat.mul_pos (by decide) (Nat.pow_pos (by decide : 0 < 2))
  obtain ⟨p,hp⟩ := least_exists _ (Nat.mul_pos pos (Nat.pow_pos (by decide))) t
  exact ⟨k,p,hp,Slices.divisible m p h hp.2.1,least_dvd hp t⟩

/-- At each record the odd part of the least eventual period is exactly three. -/
theorem periodShape (m : Nat) (h : Q m < Q (m+1)) :
    ∃ r, Least (Slices.G (m+1)) (6 * Q m * 2^r) := by
  obtain ⟨k,p,hp,⟨q,hq⟩,hu⟩ := leastAtRecord m h
  rw [hq] at hu hp
  have pos : 0 < 6*Q m := Nat.mul_pos (by decide) (Nat.pow_pos (by decide : 0 < 2))
  have hd : q ∣ 2^(k+1) := by
    obtain ⟨c,hc⟩ := hu
    rw [Nat.mul_assoc (6 * Q m) q c] at hc
    exact ⟨c,Nat.eq_of_mul_eq_mul_left pos hc⟩
  obtain ⟨r,hr⟩ := dyadic _ hd
  rw [hr] at hp
  exact ⟨r,hp⟩

theorem recordTruncations (N K : Nat) :
    ∃ m ≥ N, Q (m+1) = Q m * 2 ∧
      (∀ t ≤ m+1, Slices.G (m+1) t = Rule30Prize.center t) ∧
      (∃ p, Least (Slices.G (m+1)) p) ∧
      ∀ p > 0, Tail (Slices.G (m+1)) p → 6 * Q m ∣ p ∧ K < p := by
  obtain ⟨m,hm,hq,hd⟩ := infinitely_many_doublings (N+4^K)
  obtain ⟨_,q,hmin,_⟩ := leastAtRecord m hq
  refine ⟨m,Nat.le_trans (Nat.le_add_right _ _) hm,hd,?_,⟨q,hmin⟩,?_⟩
  · intro t ht
    rw [Slices.prefix_eq _ _ ht]
    exact sameCell t 0
  · intro p hp h
    have d := Slices.divisible m p hq h
    refine ⟨d,?_⟩
    have e := Nat.le_of_dvd hp d
    apply Classical.byContradiction
    intro a
    have u := Nat.pow_le_pow_right (by decide : 0 < 4) (show Q m ≤ K by omega)
    have v := profile_bound m
    omega

end Ruliology.CellularAutomata.Rule30PartialLifting
