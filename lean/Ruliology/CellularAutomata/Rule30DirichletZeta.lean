module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Dirichlet series, dynamical zeta orbit laws, Mersenne shifts, and 2-adic periodicity for Rule 30

This module establishes formal Dirichlet convolution and Möbius inversion, connects `Problem2`
to primitive Möbius-Dirichlet center coefficients via Dirichlet's hyperbola identity, proves
Artin-Mazur orbit congruences and exact stationary Rule 30 zeta coefficients (`1` odd, `3` even)
with Mersenne modular doubling, and proves 2-adic congruence isometry and universal `2 ^ (k - 1)`
Euler-Fermat periodicity for the forward Rule 30 integer operator `intStep x = x ^^^ ((2 * x) ||| (4 * x))`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DirichletZeta
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
/-! ### 0. Finite Integer Summations & Euclidean Division Uniqueness -/

def sum1To : Nat -> (Nat -> Int) -> Int
  | 0, _ => 0
  | n + 1, f => sum1To n f + f (n + 1)

private theorem sum1To_congr {N : Nat} {f g : Nat -> Int}
    (h : forall i, 1 ≤ i -> i ≤ N -> f i = g i) : sum1To N f = sum1To N g := by
  induction N with
  | zero => rfl
  | succ m ih =>
    dsimp only [sum1To]
    rw [ih (fun i h1 hm => h i h1 (by omega)), h (m + 1) (by omega) (by omega)]

private theorem sum1To_zero : forall N : Nat, sum1To N (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by dsimp only [sum1To]; rw [sum1To_zero n]; omega

private theorem sum1To_add (f g : Nat -> Int) : forall N : Nat,
    sum1To N (fun i => f i + g i) = sum1To N f + sum1To N g
  | 0 => rfl
  | n + 1 => by dsimp only [sum1To]; rw [sum1To_add f g n]; omega

private theorem sum1To_mul_right (c : Int) (f : Nat -> Int) : forall N : Nat,
    sum1To N (fun i => f i * c) = sum1To N f * c
  | 0 => by simp [sum1To]
  | n + 1 => by dsimp only [sum1To]; rw [sum1To_mul_right c f n, Int.add_mul]

private theorem sum1To_swap (h : Nat -> Nat -> Int) : forall A B : Nat,
    sum1To A (fun i => sum1To B (fun j => h i j)) = sum1To B (fun j => sum1To A (fun i => h i j))
  | 0, B => by dsimp only [sum1To]; symm; exact sum1To_zero B
  | A + 1, B => by dsimp only [sum1To]; rw [sum1To_swap h A B, ← sum1To_add]

private theorem sum1To_trim (f : Nat -> Int) : forall (u N : Nat), u ≤ N ->
    (forall k, u < k -> k ≤ N -> f k = 0) -> sum1To u f = sum1To N f
  | u, 0, hu, _ => by
    have hu0 : u = 0 := by omega
    rw [hu0]
  | u, n + 1, hu, hz => by
    by_cases hun : u = n + 1
    · rw [hun]
    · dsimp only [sum1To]
      rw [hz (n + 1) (by omega) (Nat.le_refl _),
          sum1To_trim f u n (by omega) (fun k h1 h2 => hz k h1 (by omega))]; omega

private theorem natCast_mul : forall a b : Nat, ((a * b : Nat) : Int) = (a : Int) * (b : Int)
  | 0, _ => by simp
  | a + 1, b => by
    rw [Nat.succ_mul]
    have ih := natCast_mul a b
    have h1 : ((a * b + b : Nat) : Int) = ((a * b : Nat) : Int) + (b : Int) := by omega
    have h2 : ((a + 1 : Nat) : Int) * (b : Int) = (a : Int) * (b : Int) + (b : Int) := by
      rw [show ((a + 1 : Nat) : Int) = (a : Int) + 1 by omega, Int.add_mul, Int.one_mul]
    rw [h1, ih, h2]

private theorem sum1To_single (v : Int) {k : Nat} (hk1 : 1 ≤ k) : forall {N : Nat}, k ≤ N ->
    sum1To N (fun i => if i = k then v else 0) = v
  | 0, _ => by omega
  | m + 1, _ => by
    dsimp only [sum1To]
    by_cases hmk : m + 1 = k
    · rw [ite_eq_left hmk]
      have hz : sum1To m (fun i => if i = k then v else 0) = sum1To m (fun _ => 0) := by
        apply sum1To_congr; intro i _ _; exact ite_eq_right (by omega)
      rw [hz, sum1To_zero]; omega
    · rw [ite_eq_right hmk, sum1To_single v hk1 (by omega)]; omega

private theorem div_mod_unique {n d q r : Nat} (hr : r < d) (heq : r + d * q = n) :
    n % d = r ∧ n / d = q := by
  have hd0 : 0 < d := by omega
  have hm := Nat.mod_add_div n d
  have hlt := Nat.mod_lt n hd0
  have hq : n / d = q := by
    refine Classical.byContradiction fun hne => ?_
    by_cases h1 : q < n / d
    · have hm1 := Nat.mul_le_mul_left d (by omega : q + 1 ≤ n / d)
      rw [Nat.mul_add, Nat.mul_one] at hm1; omega
    · have hm2 := Nat.mul_le_mul_left d (by omega : n / d + 1 ≤ q)
      rw [Nat.mul_add, Nat.mul_one] at hm2; omega
  rw [hq] at hm; exact ⟨by omega, hq⟩

private theorem div_succ_step {N d : Nat} (hd : 1 ≤ d) :
    (N + 1) / d = N / d + (if (N + 1) % d = 0 then 1 else 0) := by
  have hm := Nat.mod_add_div N d
  have hlt := Nat.mod_lt N (by omega : 0 < d)
  by_cases hrem : N % d + 1 = d
  · obtain ⟨hmod, hdiv⟩ := div_mod_unique (n := N + 1) (d := d) (q := N / d + 1) (r := 0)
      (by omega) (by rw [Nat.mul_add, Nat.mul_one]; omega)
    rw [hmod, hdiv]; simp
  · obtain ⟨hmod, hdiv⟩ := div_mod_unique (n := N + 1) (d := d) (q := N / d) (r := N % d + 1)
      (by omega) (by omega)
    rw [hmod, hdiv, ite_eq_right (by omega)]; omega

/-! ### 1. Formal Dirichlet Convolution Ring & Exact Möbius Inversion -/

def dirConv (f g : Nat -> Int) (n : Nat) : Int :=
  sum1To n (fun a => sum1To n (fun b => if a * b = n then f a * g b else 0))

def dirDelta (n : Nat) : Int := if n = 1 then 1 else 0

def dirZeta (_ : Nat) : Int := 1

def mobiusAux : Nat -> Nat -> Int
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 1
  | fuel + 1, n + 2 =>
    - sum1To (n + 1) (fun d => if (n + 2) % d = 0 then mobiusAux fuel d else 0)

def mobius (n : Nat) : Int := mobiusAux n n

private theorem mobiusAux_eq : forall (f1 f2 n : Nat), n ≤ f1 -> n ≤ f2 -> mobiusAux f1 n = mobiusAux f2 n
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, n, h1, _ => by
    have hn0 : n = 0 := by omega
    rw [hn0]; rfl
  | _ + 1, 0, n, _, h2 => by
    have hn0 : n = 0 := by omega
    rw [hn0]; rfl
  | _ + 1, _ + 1, 0, _, _ => rfl
  | _ + 1, _ + 1, 1, _, _ => rfl
  | f1 + 1, f2 + 1, m + 2, h1, h2 => by
    dsimp only [mobiusAux]; congr 1; apply sum1To_congr; intro d _ hd
    by_cases hdiv : (m + 2) % d = 0
    · rw [ite_eq_left hdiv, ite_eq_left hdiv]; exact mobiusAux_eq f1 f2 d (by omega) (by omega)
    · rw [ite_eq_right hdiv, ite_eq_right hdiv]

private theorem mobius_rec {n : Nat} (hn : 2 ≤ n) :
    mobius n = - sum1To (n - 1) (fun d => if n % d = 0 then mobius d else 0) := by
  obtain ⟨m, rfl⟩ : exists m, n = m + 2 := ⟨n - 2, by omega⟩
  change mobiusAux (m + 2) (m + 2) = _
  dsimp only [mobiusAux, Nat.add_sub_cancel]; congr 1; apply sum1To_congr; intro d _ hd
  by_cases hdiv : (m + 2) % d = 0
  · rw [ite_eq_left hdiv, ite_eq_left hdiv]; exact mobiusAux_eq (m + 1) d d (by omega) (Nat.le_refl d)
  · rw [ite_eq_right hdiv, ite_eq_right hdiv]

private theorem mul_pos_le_left {a b n : Nat} (hn : 1 ≤ n) (hab : a * b = n) :
    1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n := by
  have ha0 : a ≠ 0 := fun h => by rw [h, Nat.zero_mul] at hab; omega
  have hb0 : b ≠ 0 := fun h => by rw [h, Nat.mul_zero] at hab; omega
  have ha_le : a * 1 ≤ a * b := Nat.mul_le_mul_left a (by omega)
  have hb_le : 1 * b ≤ a * b := Nat.mul_le_mul_right b (by omega)
  omega

theorem dirConv_eq_divSum (f g : Nat -> Int) {n : Nat} (hn : 1 ≤ n) :
    dirConv f g n = sum1To n (fun d => if n % d = 0 then f d * g (n / d) else 0) := by
  dsimp only [dirConv]; apply sum1To_congr; intro d hd1 _
  by_cases hdiv : n % d = 0
  · rw [ite_eq_left hdiv]
    have hmul : d * (n / d) = n := by have hm := Nat.mod_add_div n d; omega
    obtain ⟨_, _, hq1, hqn⟩ := mul_pos_le_left hn hmul
    have hinner : sum1To n (fun b => if d * b = n then f d * g b else 0) =
        sum1To n (fun b => if b = n / d then f d * g (n / d) else 0) := by
      apply sum1To_congr; intro b _ _
      by_cases hb : b = n / d
      · subst hb; rw [ite_eq_left hmul, ite_eq_left rfl]
      · have hne : d * b ≠ n := fun heq => hb (div_mod_unique (n := n) (d := d) (q := b) (r := 0) hd1 (by rw [Nat.zero_add, heq])).2.symm
        rw [ite_eq_right hne, ite_eq_right hb]
    rw [hinner, sum1To_single _ hq1 hqn]
  · rw [ite_eq_right hdiv]
    have hz : sum1To n (fun b => if d * b = n then f d * g b else 0) = sum1To n (fun _ => 0) := by
      apply sum1To_congr; intro b _ _
      exact ite_eq_right (fun heq => hdiv (div_mod_unique (n := n) (d := d) (q := b) (r := 0) hd1 (by rw [Nat.zero_add, heq])).1)
    rw [hz, sum1To_zero]

private theorem dirConv_comm (f g : Nat -> Int) (n : Nat) : dirConv f g n = dirConv g f n := by
  dsimp only [dirConv]; rw [sum1To_swap]
  apply sum1To_congr; intro b _ _; apply sum1To_congr; intro a _ _
  rw [Nat.mul_comm b a, Int.mul_comm (g b) (f a)]

private theorem dirConv_triple (f g h : Nat -> Int) : forall N : Nat,
    dirConv (dirConv f g) h N =
      sum1To N (fun c => sum1To N (fun a => sum1To N (fun b => if a * b * c = N then f a * g b * h c else 0)))
  | 0 => rfl
  | m + 1 => by
    let N := m + 1
    have hN : 1 ≤ N := by omega
    have h1 : sum1To N (fun u => sum1To N (fun c => if u * c = N then sum1To u (fun a => sum1To u (fun b => if a * b = u then f a * g b else 0)) * h c else 0)) =
        sum1To N (fun u => sum1To N (fun c => sum1To N (fun a => sum1To N (fun b => if u * c = N ∧ a * b = u then f a * g b * h c else 0)))) := by
      apply sum1To_congr; intro u hu1 huN; apply sum1To_congr; intro c _ _
      by_cases huc : u * c = N
      · rw [ite_eq_left huc]
        have step_b : forall a, sum1To u (fun b => if a * b = u then f a * g b else 0) =
            sum1To N (fun b => if a * b = u then f a * g b else 0) := fun a =>
          sum1To_trim _ u N huN (fun b hbu _ => ite_eq_right (fun heq => by have := (mul_pos_le_left hu1 heq).2.2.2; omega))
        have hext : sum1To u (fun a => sum1To u (fun b => if a * b = u then f a * g b else 0)) =
            sum1To N (fun a => sum1To N (fun b => if a * b = u then f a * g b else 0)) := by
          rw [sum1To_congr (fun a _ _ => step_b a)]
          refine sum1To_trim _ u N huN (fun a hau _ => ?_)
          have hz : sum1To N (fun b => if a * b = u then f a * g b else 0) = sum1To N (fun _ => 0) := by
            apply sum1To_congr; intro b _ _; exact ite_eq_right (fun heq => by have := (mul_pos_le_left hu1 heq).2.1; omega)
          rw [hz, sum1To_zero]
        rw [hext, ← sum1To_mul_right]; apply sum1To_congr; intro a _ _
        rw [← sum1To_mul_right]; apply sum1To_congr; intro b _ _
        by_cases hab : a * b = u
        · rw [ite_eq_left hab, ite_eq_left ⟨huc, hab⟩]
        · rw [ite_eq_right hab, ite_eq_right (fun hh => hab hh.2), Int.zero_mul]
      · rw [ite_eq_right huc]; symm
        have hz_outer : sum1To N (fun a => sum1To N (fun b => if u * c = N ∧ a * b = u then f a * g b * h c else 0)) = sum1To N (fun _ => 0) := by
          apply sum1To_congr; intro a _ _
          have hz_in : sum1To N (fun b => if u * c = N ∧ a * b = u then f a * g b * h c else 0) = sum1To N (fun _ => 0) :=
            sum1To_congr (fun b _ _ => ite_eq_right (fun hh => huc hh.1))
          rw [hz_in, sum1To_zero]
        rw [hz_outer, sum1To_zero]
    change sum1To N (fun u => sum1To N (fun c => if u * c = N then sum1To u (fun a => sum1To u (fun b => if a * b = u then f a * g b else 0)) * h c else 0)) = _
    rw [h1, sum1To_swap]; apply sum1To_congr; intro c _ _
    rw [sum1To_swap]; apply sum1To_congr; intro a _ _
    rw [sum1To_swap]; apply sum1To_congr; intro b _ _
    by_cases habc : a * b * c = N
    · rw [ite_eq_left habc]
      obtain ⟨hu1, huN, _, _⟩ := mul_pos_le_left hN habc
      have heq_u : sum1To N (fun u => if u * c = N ∧ a * b = u then f a * g b * h c else 0) =
          sum1To N (fun u => if u = a * b then f a * g b * h c else 0) := by
        apply sum1To_congr; intro u _ _
        by_cases hu : u = a * b
        · subst hu; rw [ite_eq_left ⟨habc, rfl⟩, ite_eq_left rfl]
        · rw [ite_eq_right (fun hh => hu hh.2.symm), ite_eq_right hu]
      rw [heq_u, sum1To_single _ hu1 huN]
    · rw [ite_eq_right habc]
      have hz : sum1To N (fun u => if u * c = N ∧ a * b = u then f a * g b * h c else 0) = sum1To N (fun _ => 0) :=
        sum1To_congr (fun u _ _ => ite_eq_right (fun (hh : u * c = N ∧ a * b = u) => habc (hh.2 ▸ hh.1)))
      rw [hz, sum1To_zero]

private theorem dirConv_congr_pos {f1 f2 g1 g2 : Nat -> Int}
    (hf : forall a, 1 ≤ a -> f1 a = f2 a) (hg : forall b, 1 ≤ b -> g1 b = g2 b) (n : Nat) :
    dirConv f1 g1 n = dirConv f2 g2 n := by
  dsimp only [dirConv]; apply sum1To_congr; intro a ha1 _; apply sum1To_congr; intro b hb1 _
  rw [hf a ha1, hg b hb1]

private theorem dirConv_assoc (f g h : Nat -> Int) (n : Nat) :
    dirConv (dirConv f g) h n = dirConv f (dirConv g h) n := by
  have hcgh : dirConv (dirConv g h) f n = dirConv (dirConv h g) f n :=
    dirConv_congr_pos (fun u _ => dirConv_comm g h u) (fun _ _ => rfl) n
  rw [dirConv_triple f g h n, dirConv_comm f (dirConv g h) n, hcgh, dirConv_triple h g f n]
  conv => rhs; rw [sum1To_swap]
  apply sum1To_congr; intro c _ _; apply sum1To_congr; intro a _ _; apply sum1To_congr; intro b _ _
  have hm_nat : c * b * a = a * b * c := by
    rw [Nat.mul_comm c b, Nat.mul_assoc b c a, Nat.mul_comm c a, ← Nat.mul_assoc b a c, Nat.mul_comm b a]
  have hm_int : h c * g b * f a = f a * g b * h c := by
    rw [Int.mul_comm (h c) (g b), Int.mul_assoc (g b) (h c) (f a), Int.mul_comm (h c) (f a),
        ← Int.mul_assoc (g b) (f a) (h c), Int.mul_comm (g b) (f a)]
  rw [hm_nat, hm_int]

private theorem dirConv_delta_right (f : Nat -> Int) {n : Nat} (hn : 1 ≤ n) :
    dirConv f dirDelta n = f n := by
  rw [dirConv_eq_divSum f dirDelta hn]
  have heq : sum1To n (fun d => if n % d = 0 then f d * dirDelta (n / d) else 0) =
      sum1To n (fun d => if d = n then f n else 0) := by
    apply sum1To_congr; intro d hd1 hdn; dsimp only [dirDelta]
    by_cases hdn_eq : d = n
    · subst hdn_eq
      obtain ⟨hm, hd⟩ := div_mod_unique (n := d) (d := d) (q := 1) (r := 0) (by omega) (by omega)
      rw [hm, hd]; simp
    · rw [ite_eq_right hdn_eq]
      by_cases hmod : n % d = 0
      · rw [ite_eq_left hmod]
        have hq_ne : n / d ≠ 1 := fun hq1 => by have hm := Nat.mod_add_div n d; rw [hmod, hq1] at hm; omega
        rw [ite_eq_right hq_ne, Int.mul_zero]
      · rw [ite_eq_right hmod]
  rw [heq, sum1To_single (f n) hn (Nat.le_refl n)]

private theorem mobius_zeta {n : Nat} (hn : 1 ≤ n) : dirConv mobius dirZeta n = dirDelta n := by
  rw [dirConv_eq_divSum mobius dirZeta hn]
  by_cases hn1 : n = 1
  · subst hn1; rfl
  · obtain ⟨m, rfl⟩ : exists m, n = m + 2 := ⟨n - 2, by omega⟩
    dsimp only [dirDelta, dirZeta]; rw [ite_eq_right (by omega : m + 2 ≠ 1)]
    rw [show sum1To (m + 2) (fun d => if (m + 2) % d = 0 then mobius d * 1 else 0) =
          sum1To (m + 1) (fun d => if (m + 2) % d = 0 then mobius d * 1 else 0) +
            (if (m + 2) % (m + 2) = 0 then mobius (m + 2) * 1 else 0) from rfl]
    rw [Nat.mod_self, ite_eq_left rfl, Int.mul_one, mobius_rec (by omega : 2 ≤ m + 2),
        show m + 2 - 1 = m + 1 by omega]
    have h1 : sum1To (m + 1) (fun d => if (m + 2) % d = 0 then mobius d * 1 else 0) =
        sum1To (m + 1) (fun d => if (m + 2) % d = 0 then mobius d else 0) := by
      apply sum1To_congr; intro d _ _; by_cases h : (m + 2) % d = 0 <;> simp [h]
    rw [h1]; omega

/-- Formal Dirichlet convolution ring laws (`dirConv` commutativity, associativity, unit `dirDelta`),
`mobius * dirZeta = dirDelta`, and exact Möbius inversion for arithmetic functions on `n >= 1`. -/
theorem dirichlet_conv_ring_and_mobius_inversion :
    (forall f g : Nat -> Int, forall n : Nat, dirConv f g n = dirConv g f n) ∧
    (forall f g h : Nat -> Int, forall n : Nat, dirConv (dirConv f g) h n = dirConv f (dirConv g h) n) ∧
    (forall f : Nat -> Int, forall n : Nat, 1 ≤ n -> dirConv f dirDelta n = f n) ∧
    (forall n : Nat, 1 ≤ n -> dirConv mobius dirZeta n = dirDelta n) ∧
    (forall f g : Nat -> Int,
      (forall n : Nat, 1 ≤ n -> g n = dirConv f dirZeta n) ↔
      (forall n : Nat, 1 ≤ n -> f n = dirConv g mobius n)) := by
  refine ⟨dirConv_comm, dirConv_assoc, fun f n hn => dirConv_delta_right f hn, fun n hn => mobius_zeta hn, ?_⟩
  intro f g; constructor
  · intro hfg n hn
    have hc1 : dirConv g mobius n = dirConv (dirConv f dirZeta) mobius n :=
      dirConv_congr_pos hfg (fun _ _ => rfl) n
    have hc2 : dirConv f (dirConv dirZeta mobius) n = dirConv f dirDelta n :=
      dirConv_congr_pos (fun _ _ => rfl) (fun b hb => (dirConv_comm dirZeta mobius b).trans (mobius_zeta hb)) n
    rw [hc1, dirConv_assoc, hc2, dirConv_delta_right f hn]
  · intro hgf n hn
    have hc1 : dirConv f dirZeta n = dirConv (dirConv g mobius) dirZeta n :=
      dirConv_congr_pos hgf (fun _ _ => rfl) n
    have hc2 : dirConv g (dirConv mobius dirZeta) n = dirConv g dirDelta n :=
      dirConv_congr_pos (fun _ _ => rfl) (fun b hb => mobius_zeta hb) n
    rw [hc1, dirConv_assoc, hc2, dirConv_delta_right g hn]

/-! ### 2. Dirichlet Hyperbola Formula & `Problem2` Möbius-Series Equivalence -/

def signedCenter (n : Nat) : Int := if center (n - 1) then 1 else -1

def primCenterDirichlet : Nat -> Int := dirConv signedCenter mobius

theorem dirichlet_hyperbola (b : Nat -> Int) : forall N : Nat,
    sum1To N (fun n => dirConv b dirZeta n) = sum1To N (fun d => b d * ((N / d : Nat) : Int))
  | 0 => rfl
  | N + 1 => by
    have ih := dirichlet_hyperbola b N
    rw [show sum1To (N + 1) (fun n => dirConv b dirZeta n) = sum1To N (fun n => dirConv b dirZeta n) + dirConv b dirZeta (N + 1) from rfl]
    rw [ih, dirConv_eq_divSum b dirZeta (by omega : 1 ≤ N + 1)]
    dsimp only [dirZeta]
    rw [show sum1To (N + 1) (fun d => if (N + 1) % d = 0 then b d * 1 else 0) =
          sum1To N (fun d => if (N + 1) % d = 0 then b d * 1 else 0) +
            (if (N + 1) % (N + 1) = 0 then b (N + 1) * 1 else 0) from rfl]
    rw [show sum1To (N + 1) (fun d => b d * (((N + 1) / d : Nat) : Int)) =
          sum1To N (fun d => b d * (((N + 1) / d : Nat) : Int)) + b (N + 1) * (((N + 1) / (N + 1) : Nat) : Int) from rfl]
    rw [Nat.mod_self, ite_eq_left rfl, Int.mul_one]
    obtain ⟨_, hself⟩ := div_mod_unique (n := N + 1) (d := N + 1) (q := 1) (r := 0) (by omega) (by omega)
    rw [hself, show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one]
    have hmerge : sum1To N (fun d => b d * ((N / d : Nat) : Int)) +
        sum1To N (fun d => if (N + 1) % d = 0 then b d * 1 else 0) =
        sum1To N (fun d => b d * (((N + 1) / d : Nat) : Int)) := by
      rw [← sum1To_add]; apply sum1To_congr; intro d hd1 _
      rw [div_succ_step hd1]
      by_cases hdv : (N + 1) % d = 0
      · rw [ite_eq_left hdv, ite_eq_left hdv]; simp [Int.mul_add]
      · rw [ite_eq_right hdv, ite_eq_right hdv]; simp
    rw [← hmerge]; omega

private theorem blackCount_discrepancy_eq_sum : forall N : Nat,
    2 * (blackCount N : Int) - (N : Int) = sum1To N signedCenter
  | 0 => rfl
  | N + 1 => by
    have ih := blackCount_discrepancy_eq_sum N
    have hbc : blackCount (N + 1) = blackCount N + (if center N then 1 else 0) := by
      simp only [blackCount, List.range_succ, List.filter_append, List.length_append, List.filter]
      cases center N <;> simp
    dsimp only [sum1To, signedCenter]; rw [Nat.add_sub_cancel, hbc]
    cases hc : center N <;> simp <;> omega

/-- Dirichlet hyperbola identity and exact Möbius-Dirichlet characterization of `Problem2`:
`2 * blackCount N - N` equals `sum_{d=1}^N primCenterDirichlet d * floor(N / d)` for every `N`,
and `Problem2` holds iff those Möbius-Dirichlet floor sums are `o(N)`. -/
theorem dirichlet_hyperbola_and_problem2_iff :
    (forall (b : Nat -> Int) (N : Nat),
      sum1To N (fun n => dirConv b dirZeta n) = sum1To N (fun d => b d * ((N / d : Nat) : Int))) ∧
    (forall N : Nat,
      2 * (blackCount N : Int) - (N : Int) =
        sum1To N (fun d => primCenterDirichlet d * ((N / d : Nat) : Int))) ∧
    (Problem2 ↔
      forall k : Nat, 0 < k -> exists M : Nat, forall N : Nat, M ≤ N ->
        k * (sum1To N (fun d => primCenterDirichlet d * ((N / d : Nat) : Int))).natAbs ≤ N) := by
  have hdisc : forall N : Nat,
      2 * (blackCount N : Int) - (N : Int) =
        sum1To N (fun d => primCenterDirichlet d * ((N / d : Nat) : Int)) := by
    intro N; rw [blackCount_discrepancy_eq_sum N]
    have hinv := (dirichlet_conv_ring_and_mobius_inversion.2.2.2.2 primCenterDirichlet signedCenter).mpr
      (fun _ _ => rfl)
    rw [sum1To_congr (fun n hn _ => hinv n hn), dirichlet_hyperbola]
  refine ⟨dirichlet_hyperbola, hdisc, ?_⟩
  dsimp only [Problem2]
  constructor <;> intro h k hk <;> obtain ⟨M, hM⟩ := h k hk <;> refine ⟨M, fun N hN => ?_⟩
  · rw [← hdisc N]; exact hM N hN
  · rw [hdisc N]; exact hM N hN

/-! ### 3. Artin-Mazur Dynamical Zeta Orbit Laws & Gauss-Euler Congruence -/

def NoDup {α : Type} : List α -> Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

def allFin : (M : Nat) -> List (Fin M)
  | 0 => []
  | M + 1 => ⟨0, Nat.succ_pos M⟩ :: (allFin M).map (fun x => ⟨x.val + 1, by omega⟩)

def iterFin {M : Nat} (φ : Fin M -> Fin M) : Nat -> Fin M -> Fin M
  | 0, x => x
  | k + 1, x => φ (iterFin φ k x)

def noPosFixBelow {M : Nat} (φ : Fin M -> Fin M) (x : Fin M) : Nat -> Bool
  | 0 => true
  | 1 => true
  | m + 2 => !(decide (iterFin φ (m + 1) x = x)) && noPosFixBelow φ x (m + 1)

def isMinPeriod {M : Nat} (φ : Fin M -> Fin M) (d : Nat) (x : Fin M) : Bool :=
  decide (1 ≤ d) && decide (iterFin φ d x = x) && noPosFixBelow φ x d

def fixCount {M : Nat} (φ : Fin M -> Fin M) (n : Nat) : Int :=
  (((allFin M).filter (fun x => decide (iterFin φ n x = x))).length : Int)

def primPointCount {M : Nat} (φ : Fin M -> Fin M) (d : Nat) : Int :=
  (((allFin M).filter (fun x => isMinPeriod φ d x)).length : Int)

private theorem mem_allFin : forall (M : Nat) (x : Fin M), x ∈ allFin M
  | 0, ⟨_, h⟩ => nomatch h
  | M + 1, ⟨0, _⟩ => List.mem_cons_self
  | M + 1, ⟨v + 1, hv⟩ => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨v, by omega⟩, mem_allFin M _, rfl⟩)

private theorem noDup_allFin : forall M : Nat, NoDup (allFin M)
  | 0 => trivial
  | M + 1 => by
    refine ⟨?_, ?_⟩
    · intro hm; rcases List.mem_map.mp hm with ⟨x, _, heq⟩; injection heq with hv; omega
    · have ih := noDup_allFin M
      clear noDup_allFin; revert ih
      generalize allFin M = xs
      intro ih; induction xs with
      | nil => trivial
      | cons a as ihas =>
        rcases ih with ⟨hna, hnd⟩
        refine ⟨?_, ihas hnd⟩
        intro hm; rcases List.mem_map.mp hm with ⟨b, hb, heq⟩
        injection heq with hv; have hab : b = a := Fin.ext (by omega)
        exact hna (hab ▸ hb)

private theorem iterFin_add {M : Nat} (φ : Fin M -> Fin M) : forall (a b : Nat) (x : Fin M),
    iterFin φ (a + b) x = iterFin φ a (iterFin φ b x)
  | 0, b, x => by simp [Nat.zero_add, iterFin]
  | a + 1, b, x => by rw [Nat.succ_add]; dsimp only [iterFin]; rw [iterFin_add φ a b x]

private theorem iterFin_mul_fix {M : Nat} {φ : Fin M -> Fin M} {d : Nat} {x : Fin M}
    (h : iterFin φ d x = x) : forall q : Nat, iterFin φ (d * q) x = x
  | 0 => rfl
  | q + 1 => by rw [Nat.mul_succ, Nat.add_comm, iterFin_add, iterFin_mul_fix h q, h]

private theorem noPosFixBelow_iff {M : Nat} (φ : Fin M -> Fin M) (x : Fin M) : forall d : Nat,
    noPosFixBelow φ x d = true ↔ (forall k, 1 ≤ k -> k < d -> iterFin φ k x ≠ x)
  | 0 => ⟨fun _ _ h1 h2 => by omega, fun _ => rfl⟩
  | 1 => ⟨fun _ _ h1 h2 => by omega, fun _ => rfl⟩
  | m + 2 => by
    dsimp only [noPosFixBelow]; rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, noPosFixBelow_iff φ x (m + 1)]
    constructor
    · rintro ⟨hne, hlow⟩ k hk1 hkm
      by_cases htop : k = m + 1
      · subst htop; exact hne
      · exact hlow k hk1 (by omega)
    · intro hall; exact ⟨hall (m + 1) (by omega) (by omega), fun k hk1 hlt => hall k hk1 (by omega)⟩

private theorem isMinPeriod_unique {M : Nat} {φ : Fin M -> Fin M} {d1 d2 : Nat} {x : Fin M}
    (h1 : isMinPeriod φ d1 x = true) (h2 : isMinPeriod φ d2 x = true) : d1 = d2 := by
  simp only [isMinPeriod, Bool.and_eq_true, decide_eq_true_eq, noPosFixBelow_iff] at h1 h2
  rcases h1 with ⟨⟨hd1, hf1⟩, hn1⟩; rcases h2 with ⟨⟨hd2, hf2⟩, hn2⟩
  refine Classical.byContradiction fun hne => ?_
  by_cases hlt : d1 < d2
  · exact hn2 d1 hd1 hlt hf1
  · exact hn1 d2 hd2 (by omega) hf2

private theorem exists_minPeriod_aux {M : Nat} (φ : Fin M -> Fin M) (x : Fin M) :
    forall B k : Nat, k ≤ B -> 1 ≤ k -> iterFin φ k x = x ->
      exists d : Nat, 1 ≤ d ∧ d ≤ k ∧ isMinPeriod φ d x = true
  | 0, _, hkB, hk1, _ => by omega
  | B + 1, k, hkB, hk1, hfk => by
    by_cases hsmall : exists m : Nat, 1 ≤ m ∧ m < k ∧ iterFin φ m x = x
    · obtain ⟨m, hm1, hmk, hfm⟩ := hsmall
      obtain ⟨d, hd1, hdm, hmin⟩ := exists_minPeriod_aux φ x B m (by omega) hm1 hfm
      exact ⟨d, hd1, by omega, hmin⟩
    · refine ⟨k, hk1, Nat.le_refl k, ?_⟩
      simp only [isMinPeriod, Bool.and_eq_true, decide_eq_true_eq, noPosFixBelow_iff]
      exact ⟨⟨hk1, hfk⟩, fun m hm1 hmk hfm => hsmall ⟨m, hm1, hmk, hfm⟩⟩

private theorem minPeriod_divides_fix {M : Nat} {φ : Fin M -> Fin M} {n : Nat} {x : Fin M}
    (hn : 1 ≤ n) (hfn : iterFin φ n x = x) :
    exists d : Nat, 1 ≤ d ∧ d ≤ n ∧ n % d = 0 ∧ isMinPeriod φ d x = true := by
  obtain ⟨d, hd1, hdn, hmin⟩ := exists_minPeriod_aux φ x n n (Nat.le_refl n) hn hfn
  refine ⟨d, hd1, hdn, ?_, hmin⟩
  simp only [isMinPeriod, Bool.and_eq_true, decide_eq_true_eq, noPosFixBelow_iff] at hmin
  rcases hmin with ⟨⟨_, hfd⟩, hlow⟩
  have hrem_fix : iterFin φ (n % d) x = x := by
    have hm := (Nat.mod_add_div n d).symm
    have hstep : iterFin φ n x = iterFin φ (n % d) (iterFin φ (d * (n / d)) x) := by
      conv => lhs; rw [hm]; rw [iterFin_add]
    rw [iterFin_mul_fix hfd, hfn] at hstep; exact hstep.symm
  have hlt := Nat.mod_lt n (by omega : 0 < d)
  refine Classical.byContradiction fun hnz => hlow (n % d) (by omega) hlt hrem_fix

private theorem sumListInt_swap {α : Type} (f : α -> Nat -> Int) (N : Nat) :
    forall xs : List α,
      xs.foldr (fun x acc => sum1To N (f x) + acc) 0 =
        sum1To N (fun d => xs.foldr (fun x acc => f x d + acc) 0)
  | [] => by symm; exact sum1To_zero N
  | x :: xs => by dsimp only [List.foldr]; rw [sumListInt_swap f N xs, ← sum1To_add]

private theorem filter_len_eq_foldr {α : Type} (p : α -> Bool) :
    forall xs : List α, ((xs.filter p).length : Int) = xs.foldr (fun x acc => (if p x then 1 else 0) + acc) 0
  | [] => rfl
  | x :: xs => by
    dsimp only [List.filter, List.foldr]
    cases p x <;> simp [filter_len_eq_foldr p xs] <;> omega

private theorem fixCount_eq_dirConv {M : Nat} (φ : Fin M -> Fin M) {n : Nat} (hn : 1 ≤ n) :
    fixCount φ n = dirConv (primPointCount φ) dirZeta n := by
  rw [dirConv_eq_divSum _ _ hn]
  dsimp only [fixCount, primPointCount, dirZeta]
  rw [filter_len_eq_foldr]
  have h1 : sum1To n (fun d => if n % d = 0 then (((allFin M).filter (isMinPeriod φ d)).length : Int) * 1 else 0) =
      sum1To n (fun d => (allFin M).foldr (fun x acc => (if n % d = 0 ∧ isMinPeriod φ d x = true then 1 else 0) + acc) 0) := by
    apply sum1To_congr; intro d _ _; rw [filter_len_eq_foldr, Int.mul_one]
    by_cases hdv : n % d = 0
    · rw [ite_eq_left hdv]; clear hn
      induction allFin M with
      | nil => rfl
      | cons x xs ih => dsimp only [List.foldr]; rw [← ih]; by_cases hm : isMinPeriod φ d x = true <;> simp [hdv, hm]
    · rw [ite_eq_right hdv]; symm; clear hn
      induction allFin M with
      | nil => rfl
      | cons x xs ih => dsimp only [List.foldr]; rw [ih]; simp [hdv]
  rw [h1, ← sumListInt_swap]; clear h1
  have hpt : forall x : Fin M,
      (if decide (iterFin φ n x = x) = true then (1 : Int) else 0) =
        sum1To n (fun d => if n % d = 0 ∧ isMinPeriod φ d x = true then 1 else 0) := by
    intro x; by_cases hfx : iterFin φ n x = x
    · rw [decide_eq_true hfx, ite_eq_left rfl]
      obtain ⟨d0, hd1, hdn, hmod0, hmin0⟩ := minPeriod_divides_fix hn hfx
      have hs : sum1To n (fun d => if n % d = 0 ∧ isMinPeriod φ d x = true then 1 else 0) =
          sum1To n (fun d => if d = d0 then 1 else 0) := by
        apply sum1To_congr; intro d _ _
        by_cases hdd : d = d0
        · subst hdd; rw [ite_eq_left ⟨hmod0, hmin0⟩, ite_eq_left rfl]
        · rw [ite_eq_right (fun hh => hdd (isMinPeriod_unique hh.2 hmin0)), ite_eq_right hdd]
      rw [hs, sum1To_single 1 hd1 hdn]
    · simp only [decide_eq_false hfx, Bool.false_eq_true, ↓reduceIte]
      have hs : sum1To n (fun d => if n % d = 0 ∧ isMinPeriod φ d x = true then (1 : Int) else 0) = sum1To n (fun _ => 0) := by
        apply sum1To_congr; intro d _ _; refine ite_eq_right ?_
        rintro ⟨hmod, hmin⟩
        simp only [isMinPeriod, Bool.and_eq_true, decide_eq_true_eq] at hmin
        have hm : d * (n / d) = n := by have := Nat.mod_add_div n d; omega
        have hfn := iterFin_mul_fix hmin.1.2 (n / d); rw [hm] at hfn; exact hfx hfn
      rw [hs, sum1To_zero]
  have hfold : forall xs : List (Fin M),
      xs.foldr (fun x acc => (if decide (iterFin φ n x = x) = true then (1 : Int) else 0) + acc) 0 =
        xs.foldr (fun x acc => sum1To n (fun d => if n % d = 0 ∧ isMinPeriod φ d x = true then 1 else 0) + acc) 0 := by
    intro xs; induction xs with
    | nil => rfl
    | cons x rest ih => dsimp only [List.foldr]; rw [hpt x, ih]
  exact hfold (allFin M)

private theorem mem_of_filter {α : Type} {p : α -> Bool} {x : α} {xs : List α} (h : x ∈ xs.filter p) : x ∈ xs :=
  (List.mem_filter.mp h).1

private theorem filter_neq_exact_len {α : Type} [DecidableEq α] :
    forall {xs : List α} {a : α}, NoDup xs -> a ∈ xs ->
      NoDup (xs.filter (fun z => !decide (z = a))) ∧
      (xs.filter (fun z => !decide (z = a))).length + 1 = xs.length
  | [], _, _, h => nomatch h
  | x :: xs, a, ⟨hnx, hnd⟩, hmem => by
    by_cases hxa : x = a
    · subst hxa; simp only [List.filter, decide_true, Bool.not_true, List.length]
      have hid : forall (ys : List α), x ∉ ys -> ys.filter (fun z => !decide (z = x)) = ys := by
        intro ys; induction ys with
        | nil => intros; rfl
        | cons y rest ih =>
          intro hny
          have hyx : y ≠ x := fun heq => hny (heq ▸ List.mem_cons_self)
          simp only [List.filter, decide_eq_false hyx, Bool.not_false]
          rw [ih (fun hm => hny (List.mem_cons_of_mem y hm))]
      rw [hid xs hnx]; exact ⟨hnd, rfl⟩
    · rcases List.mem_cons.mp hmem with rfl | hm
      · exact absurd rfl hxa
      · obtain ⟨nd', len'⟩ := filter_neq_exact_len hnd hm
        simp only [List.filter, decide_eq_false hxa, Bool.not_false, List.length]
        refine ⟨⟨fun hm' => hnx (mem_of_filter hm'), nd'⟩, by omega⟩

private theorem filter_not_mem_exact_len {α : Type} [DecidableEq α] :
    forall (os xs : List α), NoDup os -> NoDup xs -> (forall y, y ∈ os -> y ∈ xs) ->
      NoDup (xs.filter (fun z => !decide (z ∈ os))) ∧
      (xs.filter (fun z => !decide (z ∈ os))).length + os.length = xs.length
  | [], xs, _, hndx, _ => by
    have hid : forall ws : List α, ws.filter (fun z => !decide (z ∈ ([] : List α))) = ws := by
      intro ws; induction ws with
      | nil => rfl
      | cons w rest ih =>
        have hnw : w ∉ ([] : List α) := fun h => nomatch h
        simp only [List.filter, decide_eq_false hnw, Bool.not_false]
        rw [ih]
    rw [hid xs]; exact ⟨hndx, by simp⟩
  | a :: os, xs, ⟨hna, hndo⟩, hndx, hsub => by
    obtain ⟨nd1, len1⟩ := filter_neq_exact_len hndx (hsub a List.mem_cons_self)
    have hsub1 : forall y, y ∈ os -> y ∈ xs.filter (fun z => !decide (z = a)) := by
      intro y hy; refine List.mem_filter.mpr ⟨hsub y (List.mem_cons_of_mem a hy), ?_⟩
      simp [show y ≠ a from fun heq => hna (heq ▸ hy)]
    obtain ⟨nd2, len2⟩ := filter_not_mem_exact_len os (xs.filter (fun z => !decide (z = a))) hndo nd1 hsub1
    have hfeq : forall ws : List α, ws.filter (fun z => !decide (z ∈ a :: os)) =
        (ws.filter (fun z => !decide (z = a))).filter (fun z => !decide (z ∈ os)) := by
      intro ws; induction ws with
      | nil => rfl
      | cons w rest ih =>
        by_cases hwa : w = a
        · have hm1 : w ∈ a :: os := hwa ▸ List.mem_cons_self
          simp only [List.filter, decide_eq_true hm1, decide_eq_true hwa, Bool.not_true]
          exact ih
        · by_cases hwo : w ∈ os
          · have hm1 : w ∈ a :: os := List.mem_cons_of_mem a hwo
            simp only [List.filter, decide_eq_true hm1, decide_eq_false hwa, decide_eq_true hwo, Bool.not_true, Bool.not_false]
            exact ih
          · have hm1 : w ∉ a :: os := fun h => (List.mem_cons.mp h).elim hwa hwo
            simp only [List.filter, decide_eq_false hm1, decide_eq_false hwa, decide_eq_false hwo, Bool.not_false]
            rw [ih]
    rw [hfeq xs]; dsimp only [List.length]; exact ⟨nd2, by omega⟩

private theorem isMinPeriod_shift {M : Nat} {φ : Fin M -> Fin M} {n : Nat} {x : Fin M}
    (hmin : isMinPeriod φ n x = true) (k : Nat) : isMinPeriod φ n (iterFin φ k x) = true := by
  simp only [isMinPeriod, Bool.and_eq_true, decide_eq_true_eq, noPosFixBelow_iff] at hmin ⊢
  rcases hmin with ⟨⟨hn1, hfn⟩, hlow⟩
  have hcomm : forall m, iterFin φ m (iterFin φ k x) = iterFin φ k (iterFin φ m x) := by
    intro m; rw [← iterFin_add, ← iterFin_add, Nat.add_comm]
  refine ⟨⟨hn1, by rw [hcomm n, hfn]⟩, fun m hm1 hmn heq => ?_⟩
  have hm_mod : k % n < n := Nat.mod_lt k (by omega)
  have hback : iterFin φ m x = x := by
    have hstep := congrArg (iterFin φ (n - k % n)) heq
    rw [hcomm m, ← iterFin_add, ← iterFin_add, ← iterFin_add] at hstep
    have hmult : n - k % n + k = n * (k / n + 1) := by
      have hd := Nat.mod_add_div k n; rw [Nat.mul_add, Nat.mul_one]; omega
    rw [hmult, Nat.add_comm _ m, iterFin_add, iterFin_mul_fix hfn] at hstep
    exact hstep
  exact hlow m hm1 hmn hback

private theorem orbit_noDup {M : Nat} {φ : Fin M -> Fin M} {n : Nat} {x : Fin M}
    (hmin : isMinPeriod φ n x = true) : forall m, m ≤ n -> NoDup ((List.range m).map (fun k => iterFin φ k x))
  | 0, _ => trivial
  | m + 1, hmn => by
    rw [List.range_succ, List.map_append]; dsimp only [List.map]
    have ih := orbit_noDup hmin m (by omega)
    clear orbit_noDup
    have hnot : iterFin φ m x ∉ (List.range m).map (fun k => iterFin φ k x) := by
      intro hmem; rcases List.mem_map.mp hmem with ⟨k, hk, heq⟩
      have hkm : k < m := List.mem_range.mp hk
      simp only [isMinPeriod, Bool.and_eq_true, decide_eq_true_eq, noPosFixBelow_iff] at hmin
      have hstep := congrArg (iterFin φ (n - m)) heq
      rw [← iterFin_add, ← iterFin_add, show n - m + m = n by omega, hmin.1.2] at hstep
      exact hmin.2 (n - m + k) (by omega) (by omega) hstep
    revert ih hnot
    generalize (List.range m).map (fun k => iterFin φ k x) = xs
    intro ih hnot
    induction xs with
    | nil => dsimp only [List.nil_append, NoDup]; exact ⟨(fun h => nomatch h), trivial⟩
    | cons y ys ihxs =>
      dsimp only [NoDup] at ih; rcases ih with ⟨hny, hndy⟩
      dsimp only [List.cons_append, NoDup]
      refine ⟨?_, ihxs hndy (fun hm => hnot (List.mem_cons_of_mem y hm))⟩
      intro hm; rcases List.mem_append.mp hm with h1 | h2
      · exact hny h1
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact hnot List.mem_cons_self
        · nomatch h3

private theorem closed_prim_list_dvd {M : Nat} (φ : Fin M -> Fin M) {n : Nat} (hn : 1 ≤ n) :
    forall (B : Nat) (S : List (Fin M)), S.length ≤ B -> NoDup S ->
      (forall x, x ∈ S -> isMinPeriod φ n x = true) ->
      (forall x k, x ∈ S -> k < n -> iterFin φ k x ∈ S) ->
      exists q : Nat, S.length = n * q
  | 0, S, hB, _, _, _ => ⟨0, by omega⟩
  | B + 1, [], _, _, _, _ => ⟨0, by simp⟩
  | B + 1, x :: xs, hB, hnd, hmin, hclosed => by
    let orb := (List.range n).map (fun k => iterFin φ k x)
    have horb_len : orb.length = n := by simp [orb]
    have horb_nd : NoDup orb := orbit_noDup (hmin x List.mem_cons_self) n (Nat.le_refl n)
    have horb_sub : forall y, y ∈ orb -> y ∈ x :: xs := by
      intro y hy; rcases List.mem_map.mp hy with ⟨k, hk, rfl⟩
      exact hclosed x k List.mem_cons_self (List.mem_range.mp hk)
    obtain ⟨nd', len'⟩ := filter_not_mem_exact_len orb (x :: xs) horb_nd hnd horb_sub
    let S' := (x :: xs).filter (fun z => !decide (z ∈ orb))
    have hlenS' : S'.length + n = (x :: xs).length := by dsimp only [S']; omega
    have hmin' : forall z, z ∈ S' -> isMinPeriod φ n z = true := fun z hz => hmin z (mem_of_filter hz)
    have hclosed' : forall z k, z ∈ S' -> k < n -> iterFin φ k z ∈ S' := by
      intro z k hz hkn
      obtain ⟨hzS, hz_not⟩ := List.mem_filter.mp hz
      refine List.mem_filter.mpr ⟨hclosed z k hzS hkn, ?_⟩
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hz_not ⊢
      intro hbad; rcases List.mem_map.mp hbad with ⟨j, hj, heq⟩
      have hmin_z := hmin z hzS; have hmin_x := hmin x List.mem_cons_self
      simp only [isMinPeriod, Bool.and_eq_true, decide_eq_true_eq] at hmin_z hmin_x
      have hstep := congrArg (iterFin φ (n - k)) heq
      rw [← iterFin_add, ← iterFin_add, show n - k + k = n by omega, hmin_z.1.2] at hstep
      let r := (n - k + j) % n
      have hr : iterFin φ (n - k + j) x = iterFin φ r x := by
        conv => lhs; rw [(Nat.mod_add_div (n - k + j) n).symm, iterFin_add, iterFin_mul_fix hmin_x.1.2]
      rw [hr] at hstep
      exact hz_not (List.mem_map.mpr ⟨r, List.mem_range.mpr (Nat.mod_lt _ (by omega)), hstep⟩)
    obtain ⟨q', hq'⟩ := closed_prim_list_dvd φ hn B S' (by omega) nd' hmin' hclosed'
    exact ⟨q' + 1, by rw [Nat.mul_add, Nat.mul_one]; omega⟩

private theorem noDup_filter {α : Type} (p : α -> Bool) : forall {xs : List α}, NoDup xs -> NoDup (xs.filter p)
  | [], _ => trivial
  | x :: xs, ⟨hnx, hnd⟩ => by
    dsimp only [List.filter]; cases p x
    · exact noDup_filter p hnd
    · exact ⟨fun hm => hnx (mem_of_filter hm), noDup_filter p hnd⟩

/-- Artin-Mazur dynamical zeta orbit decomposition, Möbius inversion of primitive periodic points,
and Gauss-Euler congruence `(n : Int) | dirConv (fixCount φ) mobius n` for any `φ : Fin M -> Fin M`. -/
theorem dynamical_zeta_mobius_and_gauss_congruence {M : Nat} (φ : Fin M -> Fin M) :
    (forall n : Nat, 1 ≤ n -> fixCount φ n = dirConv (primPointCount φ) dirZeta n) ∧
    (forall n : Nat, 1 ≤ n -> primPointCount φ n = dirConv (fixCount φ) mobius n) ∧
    (forall n : Nat, 1 ≤ n -> exists q : Nat, dirConv (fixCount φ) mobius n = (n : Int) * (q : Int)) := by
  have hfix : forall n : Nat, 1 ≤ n -> fixCount φ n = dirConv (primPointCount φ) dirZeta n :=
    fun n hn => fixCount_eq_dirConv φ hn
  have hprim : forall n : Nat, 1 ≤ n -> primPointCount φ n = dirConv (fixCount φ) mobius n :=
    (dirichlet_conv_ring_and_mobius_inversion.2.2.2.2 (primPointCount φ) (fixCount φ)).mp hfix
  refine ⟨hfix, hprim, fun n hn => ?_⟩
  rw [← hprim n hn]; dsimp only [primPointCount]
  let S := (allFin M).filter (isMinPeriod φ n)
  have hndS : NoDup S := noDup_filter _ (noDup_allFin M)
  have hminS : forall x, x ∈ S -> isMinPeriod φ n x = true := fun x hx => (List.mem_filter.mp hx).2
  have hclosedS : forall x k, x ∈ S -> k < n -> iterFin φ k x ∈ S := fun x k hx _ =>
    List.mem_filter.mpr ⟨mem_allFin M _, isMinPeriod_shift (hminS x hx) k⟩
  obtain ⟨q, hq⟩ := closed_prim_list_dvd φ hn S.length S (Nat.le_refl _) hndS hminS hclosedS
  exact ⟨q, by rw [hq, natCast_mul]⟩

/-! ### 4. Stationary Rule 30 Zeta Coefficients & Mersenne Cyclic Doubling -/

def rotLeftNat (N x : Nat) : Nat := (x % 2 ^ (N - 1)) * 2 + x / 2 ^ (N - 1)

def rule30Step (x : Int -> Bool) (i : Int) : Bool := rule (x (i - 1)) (x i) (x (i + 1))

def allWhite : Int -> Bool := fun _ => false
def evenAlt : Int -> Bool := fun i => decide (i % 2 = 0)
def oddAlt : Int -> Bool := fun i => decide (i % 2 = 1)

def packBits : Nat -> (Nat -> Bool) -> Nat
  | 0, _ => 0
  | k + 1, f => (if f 0 then 1 else 0) + 2 * packBits k (fun i => f (i + 1))

theorem packBits_lt : forall (N : Nat) (f : Nat -> Bool), packBits N f < 2 ^ N
  | 0, _ => by simp [packBits]
  | k + 1, f => by
    have ih := packBits_lt k (fun i => f (i + 1))
    rw [Nat.pow_succ]; dsimp only [packBits]; cases f 0 <;> simp <;> omega

private theorem packBits_testBit : forall (N : Nat) (f : Nat -> Bool) (i : Nat),
    i < N -> (packBits N f).testBit i = f i
  | 0, _, _, h => by omega
  | k + 1, f, 0, _ => by
    dsimp only [packBits]; rw [Nat.testBit_zero]; cases f 0 <;> simp <;> omega
  | k + 1, f, i + 1, hi => by
    dsimp only [packBits]; rw [Nat.testBit_succ]
    have hdiv : ((if f 0 then 1 else 0) + 2 * packBits k (fun j => f (j + 1))) / 2 = packBits k (fun j => f (j + 1)) := by
      cases f 0 <;> simp <;> omega
    rw [hdiv, packBits_testBit k (fun j => f (j + 1)) i (by omega)]

private theorem packBits_of_testBit : forall (N u : Nat), u < 2 ^ N -> packBits N (fun i => u.testBit i) = u
  | 0, u, hu => by dsimp only [packBits]; simp at hu; omega
  | k + 1, u, hu => by
    rw [Nat.pow_succ] at hu; dsimp only [packBits]
    have hsucc : (fun i => u.testBit (i + 1)) = (fun i => (u / 2).testBit i) := by
      funext i; exact Nat.testBit_succ u i
    rw [hsucc, packBits_of_testBit k (u / 2) (by omega)]
    simp only [Nat.testBit_zero]
    by_cases hm : u % 2 = 1 <;> simp [hm] <;> omega

def liftRing (N : Nat) (u : Fin (2 ^ N)) (i : Int) : Bool := u.val.testBit ((i % (N : Int)).toNat)

def ringStepFin (N : Nat) (u : Fin (2 ^ N)) : Fin (2 ^ N) :=
  ⟨packBits N (fun j => rule30Step (liftRing N u) (j : Int)), packBits_lt N _⟩

private theorem rule30Step_fixed_iff (x : Int -> Bool) :
    rule30Step x = x ↔ x = allWhite ∨ x = evenAlt ∨ x = oddAlt := by
  have h_rec : forall {y : Int -> Bool}, rule30Step y = y ->
      (forall i : Int, ¬ (y (i - 1) = true ∧ y i = true)) ∧
      (forall i : Int, y (i + 1) = ((!y i) && y (i - 1))) ∧
      (forall i : Int, y (i - 1) = ((!y i) && y (i + 1))) := by
    intro y hy
    have hf : forall i : Int, rule (y (i - 1)) (y i) (y (i + 1)) = y i := fun i => congrFun hy i
    refine ⟨fun i ⟨h1, h2⟩ => ?_, fun i => ?_, fun i => ?_⟩
    · have e := hf i; rw [h1, h2] at e; cases y (i + 1) <;> simp [rule] at e
    · have e1 := hf i; have e2 := hf (i + 1)
      rw [show i + 1 - 1 = i by omega] at e2
      cases ha : y (i - 1) <;> cases hb : y i <;> cases hc : y (i + 1) <;> simp [rule, ha, hb, hc] at e1 e2 ⊢
    · have e1 := hf i
      cases ha : y (i - 1) <;> cases hb : y i <;> cases hc : y (i + 1) <;> simp [rule, ha, hb, hc] at e1 ⊢
  have h_uniq : forall {y z : Int -> Bool}, rule30Step y = y -> rule30Step z = z ->
      y 0 = z 0 -> y 1 = z 1 -> y = z := by
    intro y z hy hz h0 h1
    obtain ⟨_, hyR, hyL⟩ := h_rec hy; obtain ⟨_, hzR, hzL⟩ := h_rec hz
    have hpos : forall n : Nat, y (n : Int) = z (n : Int) ∧ y ((n : Int) + 1) = z ((n : Int) + 1) := by
      intro n; induction n with
      | zero => exact ⟨h0, h1⟩
      | succ m ih =>
        refine ⟨ih.2, ?_⟩
        have eq_idx : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
        rw [eq_idx, hyR ((m : Int) + 1), hzR ((m : Int) + 1), show (m : Int) + 1 - 1 = (m : Int) by omega, ih.1, ih.2]
    have hneg : forall n : Nat, y (- (n : Int)) = z (- (n : Int)) ∧ y (1 - (n : Int)) = z (1 - (n : Int)) := by
      intro n; induction n with
      | zero => simpa using ⟨h0, h1⟩
      | succ m ih =>
        have hsecond : y (1 - ((m + 1 : Nat) : Int)) = z (1 - ((m + 1 : Nat) : Int)) := by
          have e1 : (1 : Int) - ((m + 1 : Nat) : Int) = - (m : Int) := by omega
          rw [e1]; exact ih.1
        refine ⟨?_, hsecond⟩
        have eq_m : - ((m + 1 : Nat) : Int) = - (m : Int) - 1 := by omega
        rw [eq_m, hyL (- (m : Int)), hzL (- (m : Int)), show - (m : Int) + 1 = 1 - (m : Int) by omega, ih.1, ih.2]
    funext i; by_cases hi : 0 ≤ i
    · have := (hpos i.toNat).1; rwa [show (i.toNat : Int) = i by omega] at this
    · have := (hneg (-i).toNat).1; rwa [show - ((-i).toNat : Int) = i by omega] at this
  have h_aw : rule30Step allWhite = allWhite := by funext i; rfl
  have h_ea : rule30Step evenAlt = evenAlt := by
    funext i; dsimp only [rule30Step, evenAlt]
    by_cases h0 : i % 2 = 0
    · have h1 : (i - 1) % 2 ≠ 0 := by omega
      have h2 : (i + 1) % 2 ≠ 0 := by omega
      simp [h0, h1, h2, rule]
    · have h1 : (i - 1) % 2 = 0 := by omega
      have h2 : (i + 1) % 2 = 0 := by omega
      simp [h0, h1, h2, rule]
  have h_oa : rule30Step oddAlt = oddAlt := by
    funext i; dsimp only [rule30Step, oddAlt]
    by_cases h0 : i % 2 = 1
    · have h1 : (i - 1) % 2 ≠ 1 := by omega
      have h2 : (i + 1) % 2 ≠ 1 := by omega
      simp [h0, h1, h2, rule]
    · have h1 : (i - 1) % 2 = 1 := by omega
      have h2 : (i + 1) % 2 = 1 := by omega
      simp [h0, h1, h2, rule]
  constructor
  · intro hx
    obtain ⟨hnadj, _, _⟩ := h_rec hx
    cases hx0 : x 0 <;> cases hx1 : x 1
    · left; exact h_uniq hx h_aw hx0 hx1
    · right; right; exact h_uniq hx h_oa hx0 hx1
    · right; left; exact h_uniq hx h_ea hx0 hx1
    · exfalso; have hn1 := hnadj 1; rw [show (1 : Int) - 1 = 0 by omega] at hn1; exact hn1 ⟨hx0, hx1⟩
  · rintro (rfl | rfl | rfl)
    · exact h_aw
    · exact h_ea
    · exact h_oa

private theorem ringStepFin_fixed_iff {N : Nat} (hN : 1 ≤ N) (u : Fin (2 ^ N)) :
    ringStepFin N u = u ↔ rule30Step (liftRing N u) = liftRing N u := by
  constructor
  · intro hfix; funext i
    let r := (i % (N : Int)).toNat
    have h0_i : 0 ≤ i % (N : Int) := Int.emod_nonneg i (by omega)
    have h1_i : i % (N : Int) < (N : Int) := Int.emod_lt_of_pos i (by omega)
    have hr_lt : r < N := by omega
    have hbit : (ringStepFin N u).val.testBit r = u.val.testBit r := by rw [hfix]
    dsimp only [ringStepFin] at hbit
    rw [packBits_testBit N _ r hr_lt] at hbit
    have hmod_eq : forall d : Int, ((i + d) % (N : Int)) = (((r : Int) + d) % (N : Int)) := by
      intro d
      have hr_int : (r : Int) = i % (N : Int) := by omega
      have hidem : (i % (N : Int)) % (N : Int) = i % (N : Int) := Int.emod_eq_of_lt h0_i h1_i
      rw [hr_int, Int.add_emod i d, Int.add_emod (i % (N : Int)) d, hidem]
    have hl1 : liftRing N u (i - 1) = liftRing N u ((r : Int) - 1) := by
      dsimp only [liftRing]; rw [show i - 1 = i + (-1) by omega, show (r : Int) - 1 = (r : Int) + (-1) by omega, hmod_eq (-1)]
    have hl0 : liftRing N u i = liftRing N u (r : Int) := by
      dsimp only [liftRing]; simpa using congrArg (fun z : Int => u.val.testBit z.toNat) (hmod_eq 0)
    have hlp : liftRing N u (i + 1) = liftRing N u ((r : Int) + 1) := by
      dsimp only [liftRing]; rw [hmod_eq 1]
    dsimp only [rule30Step] at hbit ⊢
    rw [hl1, hl0, hlp, hbit]; dsimp only [liftRing]
    have hrmod : (r : Int) % (N : Int) = (r : Int) := Int.emod_eq_of_lt (by omega) (by omega)
    have hrmod : (r : Int) % (N : Int) = (r : Int) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hrmod, show ((r : Int).toNat) = r by omega]
  · intro hstep; apply Fin.ext; dsimp only [ringStepFin]
    have hp_congr : forall (k : Nat) (f g : Nat -> Bool), (forall j, j < k -> f j = g j) -> packBits k f = packBits k g := by
      intro k; induction k with
      | zero => intros; rfl
      | succ m ih =>
        intro f g hfg; dsimp only [packBits]
        rw [hfg 0 (by omega), ih _ _ (fun j hj => hfg (j + 1) (by omega))]
    rw [hp_congr N _ (fun j => u.val.testBit j) (fun j hj => by
      rw [congrFun hstep (j : Int)]; dsimp only [liftRing]
      rw [Int.emod_eq_of_lt (by omega) (by omega), show ((j : Int).toNat) = j by omega])]
    exact packBits_of_testBit N u.val u.isLt

/-- Mersenne modular doubling (`rotLeftNat N x = (2 * x) % (2 ^ N - 1)` for `x < 2 ^ N - 1`),
bi-infinite Rule 30 fixed-point trichotomy, and exact stationary Artin-Mazur zeta coefficients
`fixCount (ringStepFin N) 1 = if N % 2 = 0 then 3 else 1` for every `N >= 1`. -/
theorem rule30_stationary_zeta_and_mersenne_shift :
    (forall (N x : Nat), 2 ≤ N -> x < 2 ^ N - 1 -> rotLeftNat N x = (2 * x) % (2 ^ N - 1)) ∧
    (forall x : Int -> Bool, rule30Step x = x ↔ x = allWhite ∨ x = evenAlt ∨ x = oddAlt) ∧
    (forall N : Nat, 1 ≤ N -> fixCount (ringStepFin N) 1 = (if N % 2 = 0 then 3 else 1)) := by
  have hmers : forall (N x : Nat), 2 ≤ N -> x < 2 ^ N - 1 -> rotLeftNat N x = (2 * x) % (2 ^ N - 1) := by
    intro N x hN hx
    have hp_pos : 2 ≤ 2 ^ (N - 1) := by
      obtain ⟨m, hm⟩ : exists m, N - 1 = m + 1 := ⟨N - 2, by omega⟩
      rw [hm, Nat.pow_succ]; have := Nat.two_pow_pos m; omega
    have hpowN : 2 ^ N = 2 ^ (N - 1) * 2 := by
      conv => lhs; rw [show N = (N - 1) + 1 by omega, Nat.pow_succ]
    have hm := Nat.mod_add_div x (2 ^ (N - 1))
    have hlt_m := Nat.mod_lt x (by omega : 0 < 2 ^ (N - 1))
    let q := x / 2 ^ (N - 1)
    by_cases hq0 : q = 0
    · have hx_eq : x % 2 ^ (N - 1) = x := by dsimp only [q] at hq0; rw [hq0] at hm; omega
      obtain ⟨hmod, _⟩ := div_mod_unique (n := 2 * x) (d := 2 ^ N - 1) (q := 0) (r := rotLeftNat N x)
        (by dsimp only [rotLeftNat]; change (x % 2 ^ (N - 1)) * 2 + q < _; rw [hq0, hx_eq]; omega)
        (by dsimp only [rotLeftNat]; change (x % 2 ^ (N - 1)) * 2 + q + _ = _; rw [hq0, hx_eq]; omega)
      exact hmod.symm
    · have hq1 : q = 1 := by
        dsimp only [q] at hq0 ⊢
        rcases hq_eq : x / 2 ^ (N - 1) with _ | _ | k
        · exact absurd hq_eq hq0
        · rfl
        · exfalso; rw [hq_eq] at hm; rw [hpowN] at hx
          have hmul := Nat.mul_le_mul_left (2 ^ (N - 1)) (by omega : 2 ≤ k + 1 + 1); omega
      have hsum1 : x % 2 ^ (N - 1) + 2 ^ (N - 1) = x := by
        have hq1' : x / 2 ^ (N - 1) = 1 := hq1
        rw [hq1', Nat.mul_one] at hm; exact hm
      obtain ⟨hmod, _⟩ := div_mod_unique (n := 2 * x) (d := 2 ^ N - 1) (q := 1) (r := rotLeftNat N x)
        (by dsimp only [rotLeftNat]; change (x % 2 ^ (N - 1)) * 2 + q < _; rw [hq1, hpowN]; omega)
        (by dsimp only [rotLeftNat]; change (x % 2 ^ (N - 1)) * 2 + q + _ = _; rw [hq1, Nat.mul_one, hpowN]; omega)
      exact hmod.symm
  refine ⟨hmers, rule30Step_fixed_iff, fun N hN => ?_⟩
  have lift_inj : forall u v : Fin (2 ^ N), liftRing N u = liftRing N v -> u = v := by
    intro u v huv; apply Fin.ext
    rw [← packBits_of_testBit N u.val u.isLt, ← packBits_of_testBit N v.val v.isLt]
    have hcong : forall (k : Nat) (f g : Nat -> Bool), (forall j, j < k -> f j = g j) -> packBits k f = packBits k g := by
      intro k; induction k with
      | zero => intros; rfl
      | succ m ih => intro f g hfg; dsimp only [packBits]; rw [hfg 0 (by omega), ih _ _ (fun j hj => hfg (j + 1) (by omega))]
    refine hcong N _ _ (fun j hj => ?_)
    have hj_eq := congrFun huv (j : Int); dsimp only [liftRing] at hj_eq
    rwa [Int.emod_eq_of_lt (by omega) (by omega), show ((j : Int).toNat) = j by omega] at hj_eq
  let uW : Fin (2 ^ N) := ⟨packBits N (fun _ => false), packBits_lt N _⟩
  have hlW : liftRing N uW = allWhite := by
    funext i; dsimp only [liftRing, uW, allWhite]
    have hr : (i % (N : Int)).toNat < N := by
      have := Int.emod_nonneg i (by omega : (N : Int) ≠ 0); have := Int.emod_lt_of_pos i (by omega : (0 : Int) < N); omega
    exact packBits_testBit N _ _ hr
  by_cases hpar : N % 2 = 0
  · rw [ite_eq_left hpar]
    have hN2 : 2 ≤ N := by omega
    let uE : Fin (2 ^ N) := ⟨packBits N (fun j => decide (j % 2 = 0)), packBits_lt N _⟩
    let uO : Fin (2 ^ N) := ⟨packBits N (fun j => decide (j % 2 = 1)), packBits_lt N _⟩
    have hstep_mod2 : forall j : Int, (((j + 1) % (N : Int)).toNat % 2 : Nat) = 1 - ((j % (N : Int)).toNat % 2) := by
      intro j
      have hj0 : 0 ≤ j % (N : Int) := Int.emod_nonneg j (by omega)
      have hj1 : j % (N : Int) < (N : Int) := Int.emod_lt_of_pos j (by omega)
      have h1mod : (1 : Int) % (N : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      rw [Int.add_emod j 1, h1mod]
      by_cases hwrap : j % (N : Int) + 1 = (N : Int)
      · rw [hwrap, Int.emod_self]; omega
      · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    have hmod2_pos : forall n : Nat, (((n : Int) % (N : Int)).toNat % 2 : Nat) = ((n : Int) % 2).toNat := by
      intro n; induction n with
      | zero => simp [Int.emod_eq_of_lt (by omega : (0 : Int) ≤ 0) (by omega : (0 : Int) < N)]
      | succ m ih =>
        rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega, hstep_mod2 (m : Int), ih]; omega
    have hmod2_neg : forall n : Nat, (((- (n : Int)) % (N : Int)).toNat % 2 : Nat) = ((- (n : Int)) % 2).toNat := by
      intro n; induction n with
      | zero => simp [Int.emod_eq_of_lt (by omega : (0 : Int) ≤ 0) (by omega : (0 : Int) < N)]
      | succ m ih =>
        have hprev := hstep_mod2 (- ((m + 1 : Nat) : Int))
        rw [show - ((m + 1 : Nat) : Int) + 1 = - (m : Int) by omega, ih] at hprev
        omega
    have hmod2 : forall i : Int, ((i % (N : Int)).toNat % 2 : Nat) = (i % 2).toNat := by
      intro i; by_cases hi : 0 ≤ i
      · have h := hmod2_pos i.toNat; rwa [show (i.toNat : Int) = i by omega] at h
      · have h := hmod2_neg (-i).toNat; rwa [show - ((-i).toNat : Int) = i by omega] at h
    have hlE : liftRing N uE = evenAlt := by
      funext i; dsimp only [liftRing, uE, evenAlt]
      have hr : (i % (N : Int)).toNat < N := by
        have := Int.emod_nonneg i (by omega : (N : Int) ≠ 0); have := Int.emod_lt_of_pos i (by omega : (0 : Int) < N); omega
      rw [packBits_testBit N _ _ hr, hmod2 i]
      have h3 : 0 ≤ i % 2 := Int.emod_nonneg i (by omega)
      by_cases hi2 : i % 2 = 0 <;> simp [hi2] <;> omega
    have hlO : liftRing N uO = oddAlt := by
      funext i; dsimp only [liftRing, uO, oddAlt]
      have hr : (i % (N : Int)).toNat < N := by
        have := Int.emod_nonneg i (by omega : (N : Int) ≠ 0); have := Int.emod_lt_of_pos i (by omega : (0 : Int) < N); omega
      rw [packBits_testBit N _ _ hr, hmod2 i]
      have h3 : 0 ≤ i % 2 := Int.emod_nonneg i (by omega)
      have h4 : i % 2 < 2 := Int.emod_lt_of_pos i (by omega)
      by_cases hi2 : i % 2 = 1 <;> simp [hi2] <;> omega
    have hneWE : uW ≠ uE := fun heq => by have := congrFun (hlW.symm.trans (congrArg (liftRing N) heq |>.trans hlE)) 0; simp [allWhite, evenAlt] at this
    have hneWO : uW ≠ uO := fun heq => by have := congrFun (hlW.symm.trans (congrArg (liftRing N) heq |>.trans hlO)) 1; simp [allWhite, oddAlt] at this
    have hneEO : uE ≠ uO := fun heq => by have := congrFun (hlE.symm.trans (congrArg (liftRing N) heq |>.trans hlO)) 0; simp [evenAlt, oddAlt] at this
    have hiff : forall u : Fin (2 ^ N), iterFin (ringStepFin N) 1 u = u ↔ u ∈ [uW, uE, uO] := by
      intro u; dsimp only [iterFin]
      rw [ringStepFin_fixed_iff hN u, rule30Step_fixed_iff]
      constructor
      · rintro (h | h | h)
        · rw [lift_inj u uW (h.trans hlW.symm)]; simp
        · rw [lift_inj u uE (h.trans hlE.symm)]; simp
        · rw [lift_inj u uO (h.trans hlO.symm)]; simp
      · intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · left; exact hlW
        · right; left; exact hlE
        · right; right; exact hlO
    have hnd3 : NoDup [uW, uE, uO] := by simp [NoDup, hneWE, hneWO, hneEO]
    let F := (allFin (2 ^ N)).filter (fun u => decide (iterFin (ringStepFin N) 1 u = u))
    have hndF : NoDup F := noDup_filter _ (noDup_allFin (2 ^ N))
    have hsub1 : forall u, u ∈ [uW, uE, uO] -> u ∈ F := fun u hu => List.mem_filter.mpr ⟨mem_allFin _ u, decide_eq_true ((hiff u).mpr hu)⟩
    have hsub2 : forall u, u ∈ F -> u ∈ [uW, uE, uO] := fun u hu => (hiff u).mp (of_decide_eq_true (List.mem_filter.mp hu).2)
    obtain ⟨_, l1⟩ := filter_not_mem_exact_len [uW, uE, uO] F hnd3 hndF hsub1
    obtain ⟨_, l2⟩ := filter_not_mem_exact_len F [uW, uE, uO] hndF hnd3 hsub2
    dsimp only [fixCount]; change (F.length : Int) = 3; simp at l1 l2; omega
  · rw [ite_eq_right hpar]
    have hiff : forall u : Fin (2 ^ N), iterFin (ringStepFin N) 1 u = u ↔ u ∈ [uW] := by
      intro u; dsimp only [iterFin]
      rw [ringStepFin_fixed_iff hN u, rule30Step_fixed_iff]
      constructor
      · rintro (h | h | h)
        · rw [lift_inj u uW (h.trans hlW.symm)]; simp
        · exfalso
          have hp0 := congrFun h 0; have hpN := congrFun h (N : Int)
          dsimp only [liftRing, evenAlt] at hp0 hpN
          rw [Int.emod_eq_of_lt (by omega : (0 : Int) ≤ 0) (by omega : (0 : Int) < N)] at hp0
          rw [Int.emod_self] at hpN; rw [hp0] at hpN; simp at hpN; omega
        · exfalso
          have hp0 := congrFun h 0; have hpN := congrFun h (N : Int)
          dsimp only [liftRing, oddAlt] at hp0 hpN
          rw [Int.emod_eq_of_lt (by omega : (0 : Int) ≤ 0) (by omega : (0 : Int) < N)] at hp0
          rw [Int.emod_self] at hpN; rw [hp0] at hpN; simp at hpN; omega
      · intro hm; simp at hm; subst hm; left; exact hlW
    have hnd1 : NoDup [uW] := by dsimp only [NoDup]; exact ⟨(fun h => nomatch h), trivial⟩
    let F := (allFin (2 ^ N)).filter (fun u => decide (iterFin (ringStepFin N) 1 u = u))
    have hndF : NoDup F := noDup_filter _ (noDup_allFin (2 ^ N))
    have hsub1 : forall u, u ∈ [uW] -> u ∈ F := fun u hu => List.mem_filter.mpr ⟨mem_allFin _ u, decide_eq_true ((hiff u).mpr hu)⟩
    have hsub2 : forall u, u ∈ F -> u ∈ [uW] := fun u hu => (hiff u).mp (of_decide_eq_true (List.mem_filter.mp hu).2)
    obtain ⟨_, l1⟩ := filter_not_mem_exact_len [uW] F hnd1 hndF hsub1
    obtain ⟨_, l2⟩ := filter_not_mem_exact_len F [uW] hndF hnd1 hsub2
    dsimp only [fixCount]; change (F.length : Int) = 1; simp at l1 l2; omega

/-! ### 5. 2-Adic Isometry & Universal `2 ^ (k - 1)` Euler-Fermat Law for `intStep` -/

def intStep (x : Nat) : Nat := x ^^^ ((2 * x) ||| (4 * x))

def intRow : Nat -> Nat
  | 0 => 1
  | t + 1 => intStep (intRow t)

def iterNat {α : Type} (f : α -> α) : Nat -> α -> α
  | 0, x => x
  | k + 1, x => f (iterNat f k x)

def lowMask (x : Nat) : Nat -> Bool
  | 0 => false
  | 1 => x.testBit 0
  | i + 2 => x.testBit (i + 1) || x.testBit i

private theorem intStep_testBit (x : Nat) : forall i : Nat, (intStep x).testBit i = (x.testBit i ^^ lowMask x i)
  | 0 => by
    dsimp only [intStep, lowMask]; rw [Nat.testBit_xor, Nat.testBit_or]; simp only [Nat.testBit_zero]
    have h2 : (2 * x) % 2 = 0 := by omega
    have h4 : (4 * x) % 2 = 0 := by omega
    simp [h2, h4]
  | 1 => by
    dsimp only [intStep, lowMask]; rw [Nat.testBit_xor, Nat.testBit_or]
    rw [show (2 * x).testBit 1 = (2 * x / 2).testBit 0 from Nat.testBit_succ _ 0,
        show (4 * x).testBit 1 = (4 * x / 2).testBit 0 from Nat.testBit_succ _ 0]
    have h2 : (2 * x) / 2 = x := by omega
    have h4 : (4 * x) / 2 = 2 * x := by omega
    rw [h2, h4, show (2 * x).testBit 0 = decide ((2 * x) % 2 = 1) from Nat.testBit_zero _]
    have h2m : (2 * x) % 2 = 0 := by omega
    simp [h2m]
  | i + 2 => by
    dsimp only [intStep, lowMask]; rw [Nat.testBit_xor, Nat.testBit_or]
    rw [show (2 * x).testBit (i + 2) = (2 * x / 2).testBit (i + 1) from Nat.testBit_succ _ _,
        show (4 * x).testBit (i + 2) = (4 * x / 2 / 2).testBit i from (Nat.testBit_succ _ _).trans (Nat.testBit_succ _ _)]
    have h2 : (2 * x) / 2 = x := by omega
    have h4 : (4 * x) / 2 / 2 = x := by omega
    rw [h2, h4]

private theorem cell_gt_right : forall (t : Nat) (p : Int), (t : Int) < p -> cell t p = false
  | 0, p, hp => by dsimp only [cell]; simp [show p ≠ 0 by omega]
  | t + 1, p, hp => by
    change rule (cell t (p - 1)) (cell t p) (cell t (p + 1)) = false
    rw [cell_gt_right t (p - 1) (by omega), cell_gt_right t p (by omega), cell_gt_right t (p + 1) (by omega)]; rfl

private theorem intRow_testBit_eq_cell : forall (t i : Nat), (intRow t).testBit i = cell t ((t : Int) - (i : Int))
  | 0, 0 => rfl
  | 0, i + 1 => by
    dsimp only [intRow, cell]; rw [Nat.testBit_succ]; simp; omega
  | t + 1, 0 => by
    dsimp only [intRow]; rw [intStep_testBit, intRow_testBit_eq_cell t 0]; dsimp only [lowMask]
    change (cell t ((t : Int) - ((0 : Nat) : Int)) ^^ false) = rule (cell t (((t + 1 : Nat) : Int) - ((0 : Nat) : Int) - 1)) (cell t (((t + 1 : Nat) : Int) - ((0 : Nat) : Int))) (cell t (((t + 1 : Nat) : Int) - ((0 : Nat) : Int) + 1))
    have e1 : (t : Int) - ((0 : Nat) : Int) = (t : Int) := by omega
    have e2 : ((t + 1 : Nat) : Int) - ((0 : Nat) : Int) - 1 = (t : Int) := by omega
    rw [e1, e2, cell_gt_right t (((t + 1 : Nat) : Int) - ((0 : Nat) : Int)) (by omega),
        cell_gt_right t (((t + 1 : Nat) : Int) - ((0 : Nat) : Int) + 1) (by omega)]; simp [rule]
  | t + 1, 1 => by
    dsimp only [intRow]; rw [intStep_testBit, intRow_testBit_eq_cell t 1]; dsimp only [lowMask]
    rw [intRow_testBit_eq_cell t 0]
    change _ = rule (cell t (((t + 1 : Nat) : Int) - ((1 : Nat) : Int) - 1)) (cell t (((t + 1 : Nat) : Int) - ((1 : Nat) : Int))) (cell t (((t + 1 : Nat) : Int) - ((1 : Nat) : Int) + 1))
    have e1 : ((t + 1 : Nat) : Int) - ((1 : Nat) : Int) - 1 = (t : Int) - ((1 : Nat) : Int) := by omega
    have e2 : ((t + 1 : Nat) : Int) - ((1 : Nat) : Int) = (t : Int) - ((0 : Nat) : Int) := by omega
    rw [cell_gt_right t (((t + 1 : Nat) : Int) - ((1 : Nat) : Int) + 1) (by omega), e1, e2]; simp [rule]
  | t + 1, i + 2 => by
    dsimp only [intRow]; rw [intStep_testBit, intRow_testBit_eq_cell t (i + 2)]; dsimp only [lowMask]
    rw [intRow_testBit_eq_cell t (i + 1), intRow_testBit_eq_cell t i]
    change _ = rule (cell t (((t + 1 : Nat) : Int) - ((i + 2 : Nat) : Int) - 1)) (cell t (((t + 1 : Nat) : Int) - ((i + 2 : Nat) : Int))) (cell t (((t + 1 : Nat) : Int) - ((i + 2 : Nat) : Int) + 1))
    have e1 : ((t + 1 : Nat) : Int) - ((i + 2 : Nat) : Int) - 1 = (t : Int) - ((i + 2 : Nat) : Int) := by omega
    have e2 : ((t + 1 : Nat) : Int) - ((i + 2 : Nat) : Int) = (t : Int) - ((i + 1 : Nat) : Int) := by omega
    have e3 : ((t + 1 : Nat) : Int) - ((i + 2 : Nat) : Int) + 1 = (t : Int) - (i : Int) := by omega
    rw [e1, e3, e2]; rfl

private theorem mod_two_pow_eq_iff_testBit : forall (k x y : Nat),
    x % 2 ^ k = y % 2 ^ k ↔ (forall i : Nat, i < k -> x.testBit i = y.testBit i)
  | 0, x, y => ⟨fun _ _ h => by omega, fun _ => by simp; omega⟩
  | k + 1, x, y => by
    have hsplit : forall z : Nat, z % 2 ^ (k + 1) = z % 2 + 2 * ((z / 2) % 2 ^ k) := by
      intro z
      have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hd1 := Nat.mod_add_div z 2
      have hd2 := Nat.mod_add_div (z / 2) (2 ^ k)
      have hlt1 := Nat.mod_lt z (by omega : 0 < 2)
      have hlt2 := Nat.mod_lt (z / 2) (Nat.two_pow_pos k)
      obtain ⟨hmod, _⟩ := div_mod_unique (n := z) (d := 2 ^ (k + 1)) (q := (z / 2) / 2 ^ k)
        (r := z % 2 + 2 * ((z / 2) % 2 ^ k)) (by omega)
        (by rw [hp, Nat.mul_assoc]; have hm := Nat.mul_add 2 ((z / 2) % 2 ^ k) (2 ^ k * (z / 2 / 2 ^ k)); omega)
      exact hmod
    rw [hsplit x, hsplit y]; constructor
    · intro heq i hi
      have h0 : x % 2 = y % 2 := by omega
      have h1 : (x / 2) % 2 ^ k = (y / 2) % 2 ^ k := by omega
      cases i with
      | zero => rw [Nat.testBit_zero, Nat.testBit_zero, h0]
      | succ j => rw [Nat.testBit_succ, Nat.testBit_succ]; exact (mod_two_pow_eq_iff_testBit k (x / 2) (y / 2)).mp h1 j (by omega)
    · intro hall
      have h0 := hall 0 (by omega); rw [Nat.testBit_zero, Nat.testBit_zero] at h0
      have hm0 : x % 2 = y % 2 := by by_cases hx2 : x % 2 = 1 <;> by_cases hy2 : y % 2 = 1 <;> simp [hx2, hy2] at h0 <;> omega
      have hm1 : (x / 2) % 2 ^ k = (y / 2) % 2 ^ k := (mod_two_pow_eq_iff_testBit k (x / 2) (y / 2)).mpr (fun j hj => by
        have := hall (j + 1) (by omega); rwa [Nat.testBit_succ, Nat.testBit_succ] at this)
      rw [hm0, hm1]

private theorem lowMask_congr {x y i : Nat} (h : forall j, j < i -> x.testBit j = y.testBit j) :
    lowMask x i = lowMask y i := by
  cases i with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => dsimp only [lowMask]; exact h 0 (by omega)
    | succ r => dsimp only [lowMask]; rw [h (r + 1) (by omega), h r (by omega)]

private theorem intStep_isometry_bits {x y : Nat} :
    forall k : Nat, (forall i, i < k -> (intStep x).testBit i = (intStep y).testBit i) ↔
      (forall i, i < k -> x.testBit i = y.testBit i)
  | 0 => ⟨fun _ _ h => by omega, fun _ _ h => by omega⟩
  | k + 1 => by
    have ih := intStep_isometry_bits (x := x) (y := y) k
    constructor
    · intro hstep
      have hlow := ih.mp (fun i hi => hstep i (by omega))
      intro i hi; by_cases hik : i < k
      · exact hlow i hik
      · have hi_eq : i = k := by omega
        subst hi_eq
        have htop := hstep i (by omega)
        rw [intStep_testBit, intStep_testBit, lowMask_congr hlow] at htop
        revert htop; cases x.testBit i <;> cases y.testBit i <;> cases lowMask y i <;> decide
    · intro hbits i hi
      rw [intStep_testBit, intStep_testBit, hbits i hi, lowMask_congr (fun j hj => hbits j (by omega))]

private def xorChain : Nat -> Nat -> Nat -> Bool
  | 0, _, _ => false
  | M + 1, w, m => xorChain M w m ^^ lowMask (iterNat intStep M w) m

private theorem iter_intStep_testBit (m w : Nat) : forall M : Nat,
    (iterNat intStep M w).testBit m = (w.testBit m ^^ xorChain M w m)
  | 0 => by simp [iterNat, xorChain]
  | M + 1 => by
    dsimp only [iterNat, xorChain]
    rw [intStep_testBit, iter_intStep_testBit m w M, Bool.xor_assoc]

private theorem iter_intStep_lipschitz {k x y : Nat} (h : x % 2 ^ k = y % 2 ^ k) :
    forall s : Nat, (iterNat intStep s x) % 2 ^ k = (iterNat intStep s y) % 2 ^ k
  | 0 => h
  | s + 1 => by
    dsimp only [iterNat]
    rw [mod_two_pow_eq_iff_testBit, intStep_isometry_bits, ← mod_two_pow_eq_iff_testBit]
    exact iter_intStep_lipschitz h s

private theorem xorChain_congr {m x y : Nat} (h : x % 2 ^ m = y % 2 ^ m) : forall M : Nat,
    xorChain M x m = xorChain M y m
  | 0 => rfl
  | M + 1 => by
    dsimp only [xorChain]; rw [xorChain_congr h M]
    have hs := (mod_two_pow_eq_iff_testBit m _ _).mp (iter_intStep_lipschitz h M)
    rw [lowMask_congr hs]

private theorem iterNat_add {α : Type} (f : α -> α) : forall (a b : Nat) (x : α),
    iterNat f (a + b) x = iterNat f a (iterNat f b x)
  | 0, b, x => by simp [Nat.zero_add, iterNat]
  | a + 1, b, x => by rw [Nat.succ_add]; dsimp only [iterNat]; rw [iterNat_add f a b x]

private theorem euler_fermat_two_adic : forall (m x : Nat),
    (iterNat intStep (2 ^ m) x) % 2 ^ (m + 1) = x % 2 ^ (m + 1)
  | 0, x => by
    rw [mod_two_pow_eq_iff_testBit]; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    dsimp only [Nat.pow_zero, iterNat]; rw [intStep_testBit]; simp [lowMask]
  | m + 1, x => by
    let y := iterNat intStep (2 ^ m) x
    have hy : y % 2 ^ (m + 1) = x % 2 ^ (m + 1) := euler_fermat_two_adic m x
    have hz_low : (iterNat intStep (2 ^ m) y) % 2 ^ (m + 1) = y % 2 ^ (m + 1) := euler_fermat_two_adic m y
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    rw [hpow, iterNat_add intStep (2 ^ m) (2 ^ m) x]
    change (iterNat intStep (2 ^ m) y) % 2 ^ (m + 2) = x % 2 ^ (m + 2)
    rw [mod_two_pow_eq_iff_testBit]; intro i hi
    by_cases him : i < m + 1
    · exact (mod_two_pow_eq_iff_testBit (m + 1) _ _).mp (hz_low.trans hy) i him
    · have hieq : i = m + 1 := by omega
      subst hieq
      rw [iter_intStep_testBit (m + 1) y (2 ^ m)]
      have hy_bit : y.testBit (m + 1) = (x.testBit (m + 1) ^^ xorChain (2 ^ m) x (m + 1)) :=
        iter_intStep_testBit (m + 1) x (2 ^ m)
      rw [hy_bit, xorChain_congr hy (2 ^ m), Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

private theorem intRow_eq_iter : forall t : Nat, intRow t = iterNat intStep t 1
  | 0 => rfl
  | t + 1 => by dsimp only [intRow, iterNat]; rw [intRow_eq_iter t]

/-- 2-adic congruence isometry, universal `2 ^ (k - 1)` Euler-Fermat periodicity, and pure
2-adic periodicity of `intRow` from `t = 0` for the Rule 30 integer operator `intStep`. -/
theorem intStep_two_adic_isometry_and_euler_fermat :
    (forall t : Nat, center t = (intRow t).testBit t) ∧
    (forall (k x y : Nat), intStep x % 2 ^ k = intStep y % 2 ^ k ↔ x % 2 ^ k = y % 2 ^ k) ∧
    (forall (k x : Nat), 1 ≤ k -> (iterNat intStep (2 ^ (k - 1)) x) % 2 ^ k = x % 2 ^ k) ∧
    (forall (k t : Nat), 1 ≤ k -> intRow (t + 2 ^ (k - 1)) % 2 ^ k = intRow t % 2 ^ k ∧ intRow t % 2 = 1) := by
  have hcen : forall t : Nat, center t = (intRow t).testBit t := by
    intro t; rw [intRow_testBit_eq_cell t t, Int.sub_self]; rfl
  have hiso : forall (k x y : Nat), intStep x % 2 ^ k = intStep y % 2 ^ k ↔ x % 2 ^ k = y % 2 ^ k := by
    intro k x y; rw [mod_two_pow_eq_iff_testBit, mod_two_pow_eq_iff_testBit]; exact intStep_isometry_bits k
  have hef : forall (k x : Nat), 1 ≤ k -> (iterNat intStep (2 ^ (k - 1)) x) % 2 ^ k = x % 2 ^ k := by
    intro k x hk; obtain ⟨m, rfl⟩ : exists m, k = m + 1 := ⟨k - 1, by omega⟩
    simpa using euler_fermat_two_adic m x
  refine ⟨hcen, hiso, hef, fun k t hk => ⟨?_, ?_⟩⟩
  · rw [intRow_eq_iter, intRow_eq_iter, Nat.add_comm, iterNat_add]
    exact hef k (iterNat intStep t 1) hk
  · induction t with
    | zero => rfl
    | succ s ih =>
      dsimp only [intRow]
      have h1 := hef 1 (intRow s) (Nat.le_refl 1)
      exact h1.trans ih

end Ruliology.CellularAutomata.Rule30DirichletZeta
