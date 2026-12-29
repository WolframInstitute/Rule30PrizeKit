module

public import Ruliology.CellularAutomata.Rule30UndisturbedLists
public import Ruliology.CellularAutomata.Rule30LeftRichness
public import Ruliology.CellularAutomata.Rule30SevenCellChannel
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversity
public import Ruliology.CellularAutomata.Rule30FourFronts

/-!
# A repeating column needs early period doublings of the left diagonals

Take a pattern with leftmost black cell at `0`. While all left diagonals up to number `d` have the common period `L`, the column `L` places further left
copies a repeating column `L` ticks later. The cells right of the strip between them act only through the mask `column or right neighbor`. So a list of
mask words that covers every row (`Rule30HorizontalDiversity.Covers`) bounds the number of states of the strip.

* `no_return`: no state of the strip comes back. Two neighboring diagonals determine all diagonals before them, so a return would bring back the black
  left edge inside the white part.
* `level_short`: let column `i` have period `P` and all diagonals up to number `d` have the common period `L ≤ m`, both from tick `T` on, with
  `0 ≤ T + i + L`. If the list has at most `C` words of `m` masks beside every column word, then `d ≤ T + i + L + P * C`.
* `level_short_two`, `level_short_four`, `level_short_seven`: the two-cell count of `Rule30MaskedForkRate` gives `C = 2^(n+1)` for `L ≤ 2 n`, the
  four-cell count of `Rule30Certificates.HorizontalDiversity` gives `C = ⌊6 (5/4)^L⌋`, and the seven-cell count of `Rule30SevenCellChannel` gives
  `C = ⌊24 (63/53)^L⌋`. The first is the best of them for small `L`, the second at `L = 16`, the third from `L = 28` on.
* `no_period_of_long_levels`: so no column of an undisturbed start (`Rule30UndisturbedStarts`) is eventually periodic if common periods `L` last
  longer than every multiple of `(63/53)^L`. Whether every undisturbed start satisfies this condition is not known.
* `no_early_period`: with the common period 16 up to diagonal 87,866 (`Rule30FourFronts`), no column of an undisturbed start has a period `P` from
  tick `T` on if `213 P + 16` and `T + i + 213 P + 16` are below 87,866. `no_early_period_any` is the same for every pattern with a leftmost black cell and
  `T ≥ 177,575`.

For the single black cell `no_early_period_any` concerns columns far to the left only. Nothing here decides whether its center column is periodic.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30UndisturbedLevels

open Rule30Realization (evol)
open Rule30FiniteConfigs (evol_left evol_left_edge)
open Rule30UndisturbedStarts (Undisturbed)
open Rule30UndisturbedLists (diag diag_step)
open Rule30MaskedForkRate (segment)
open Rule30HorizontalDiversity (Covers)
open Rule30LeftRichness (segment_length' segment_at segment_congr flatMap_length_le)
open Rule30FiniteDiagonals (Ld)
open Rule30FourLeftSides (Sp Sp_add_mul A0_return A1_return B0_return B1_return)

theorem step (x : Int → Bool) (t : Nat) (p : Int) : evol x (t+1) p = xor (evol x t (p-1)) (evol x t p || evol x t (p+1)) := rfl

/-- Equal readings of column `i` and of its masks give equal cells to the left. -/
theorem left_eq {x : Int → Bool} {i : Int} {a b m : Nat} (hc : ∀ k, k ≤ m → evol x (a+k) i = evol x (b+k) i)
    (ho : ∀ k, k < m → (evol x (a+k) i || evol x (a+k) (i+1)) = (evol x (b+k) i || evol x (b+k) (i+1))) :
    ∀ j k : Nat, k + j ≤ m → evol x (a+k) (i-j) = evol x (b+k) (i-j) := by
  have both : ∀ j : Nat, (∀ k, k + j ≤ m → evol x (a+k) (i-j) = evol x (b+k) (i-j)) ∧
      ∀ k, k + (j+1) ≤ m → evol x (a+k) (i-j-1) = evol x (b+k) (i-j-1) := by
    intro j; induction j with
    | zero => refine ⟨fun k h => by simpa using hc k (by omega), fun k h => ?_⟩
              simp only [Int.natCast_zero, Int.sub_zero]
              rw [evol_left x (a+k), evol_left x (b+k), Nat.add_assoc, Nat.add_assoc, hc (k+1) (by omega), ho k (by omega)]
    | succ j ih =>
      have e : i - ((j+1:Nat):Int) = i-j-1 := by omega
      refine ⟨fun k h => by rw [e]; exact ih.2 k h, fun k h => ?_⟩
      rw [e, evol_left x (a+k), evol_left x (b+k), Nat.add_assoc, Nat.add_assoc, ih.2 (k+1) (by omega), ih.2 k (by omega), Int.sub_add_cancel,
          ih.1 k (by omega)]
  exact fun j => (both j).1

theorem many {f : Nat → Bool} {T P : Nat} (per : ∀ t, T ≤ t → f (t+P) = f t) : ∀ q t, T ≤ t → f (t + P*q) = f t := by
  intro q; induction q with
  | zero => intro t _; rfl
  | succ q ih => intro t ht; rw [Nat.mul_succ, ← Nat.add_assoc, per _ (by omega), ih t ht]

/-- The column at a later tick of the same phase. -/
theorem phase {f : Nat → Bool} {T P : Nat} (per : ∀ t, T ≤ t → f (t+P) = f t) : ∀ t, T ≤ t → f t = f (T + (t-T) % P) := by
  intro t ht
  have hd := Nat.mod_add_div (t-T) P
  have := many per ((t-T)/P) (T + (t-T) % P) (by omega)
  rwa [show T + (t-T) % P + P * ((t-T)/P) = t by omega] at this

/-- Two sequences of period `L` that agree on `L` ticks agree from there on. -/
theorem extend {f g : Nat → Bool} {L r : Nat} (hL : 0 < L) (pf : ∀ s, r ≤ s → f (s+L) = f s) (pg : ∀ s, r ≤ s → g (s+L) = g s)
    (h : ∀ s, s < L → f (r+s) = g (r+s)) : ∀ s, r ≤ s → f s = g s := by
  have all : ∀ s, f (r+s) = g (r+s) := by
    intro s; induction s using Nat.strongRecOn with
    | ind s ih =>
      by_cases c : s < L
      · exact h s c
      · have := ih (s-L) (by omega)
        rw [← pf _ (by omega), ← pg _ (by omega)] at this; rwa [show r+(s-L)+L = r+s by omega] at this
  intro s hs; have := all (s-r); rwa [show r+(s-r) = s by omega] at this

theorem segment_eq (f : Nat → Bool) (t n : Nat) : Rule30Certificates.HorizontalDiversity.segment f t n = segment f t n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp only [Rule30Certificates.HorizontalDiversity.segment, segment, ih]

/-- The words of `Rule30MaskedForkRate` cover every row. -/
theorem two_cover : Covers fun c => Rule30MaskedForkRate.words c .free := by
  intro x t n; rw [segment_eq, segment_eq]; exact Rule30MaskedForkRate.observations_mem x t n .free trivial

/-- If a list of mask words covers every row and has at most `C` words of `m` masks beside every column word, then among `P * C + 1` ticks two have the
same phase and the same `m` masks. -/
theorem two_equal {cand : List Bool → List (List Bool)} (cover : Covers cand) {m C : Nat} (count : ∀ c, c.length = m → (cand c).length ≤ C)
    {x : Int → Bool} {i : Int} {S P : Nat} (hp : 0 < P) (per : ∀ t, S ≤ t → evol x (t+P) i = evol x t i) :
    ∃ a b, S ≤ a ∧ a < b ∧ b ≤ S + P * C ∧ (∃ q, b = a + P*q) ∧ (∀ k, evol x (a+k) i = evol x (b+k) i) ∧
      ∀ k, k < m → (evol x (a+k) i || evol x (a+k) (i+1)) = (evol x (b+k) i || evol x (b+k) (i+1)) := by
  let mask : Nat → Bool := fun t => evol x t i || evol x t (i+1)
  let key : Nat → Nat × List Bool := fun j => (j % P, segment mask (S+j) m)
  let all : List (Nat × List Bool) := (List.range P).flatMap fun p => (cand (segment (fun t => evol x t i) (S+p) m)).map fun w => (p, w)
  have ph : ∀ j k, evol x (S+j+k) i = evol x (S + j % P + k) i := by
    intro j k
    rw [phase (f := fun t => evol x t i) per (S+j+k) (by omega), phase (f := fun t => evol x t i) per (S+j%P+k) (by omega),
      show S+j+k-S = j+k by omega, show S+j%P+k-S = j%P+k by omega, Nat.mod_add_mod]
  have mem : ∀ j, key j ∈ all := by
    intro j
    refine List.mem_flatMap.mpr ⟨j % P, List.mem_range.mpr (Nat.mod_lt _ hp), List.mem_map.mpr ⟨segment mask (S+j) m, ?_, rfl⟩⟩
    have obs := cover (fun p => x (p+i)) (S+j) m
    have sh : ∀ t p, evol (fun p => x (p+i)) t p = evol x t (p+i) := Rule30FiniteConfigs.evol_shiftConfig x i
    simp only [segment_eq, sh, Int.zero_add, Int.add_comm 1 i] at obs
    rwa [segment_congr (f := fun t => evol x t i) (g := fun t => evol x t i) (i := S+j) (j := S+j%P) fun k _ => ph j k] at obs
  have size : all.length ≤ P * C := by
    have := flatMap_length_le (List.range P) (fun p => (cand (segment (fun t => evol x t i) (S+p) m)).map fun w => (p, w)) C
      fun p _ => by rw [List.length_map]; exact count _ (segment_length' _ _ _)
    rwa [List.length_range] at this
  have twice : ∃ a b, a < b ∧ b ≤ P * C ∧ key a = key b := by
    refine Classical.byContradiction fun no => ?_
    have nd : ((List.range (P * C + 1)).map key).Nodup := by
      refine Rule30Jen.nodup_map_of_inj key List.nodup_range fun a ha b hb e => ?_
      have ha := List.mem_range.mp ha; have hb := List.mem_range.mp hb
      rcases Nat.lt_trichotomy a b with h | h | h
      · exact absurd ⟨a, b, h, by omega, e⟩ no
      · exact h
      · exact absurd ⟨b, a, h, by omega, e.symm⟩ no
    have := Rule30Jen.length_le_of_subset nd fun y hy => by obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy; exact mem j
    rw [List.length_map, List.length_range] at this; omega
  obtain ⟨a, b, lt, le, e⟩ := twice
  have e1 : a % P = b % P := (Prod.mk.inj e).1
  have e2 := (Prod.mk.inj e).2
  have m1 := Nat.mod_add_div a P; have m2 := Nat.mod_add_div b P
  have m3 : a / P ≤ b / P := Nat.div_le_div_right (Nat.le_of_lt lt)
  refine ⟨S+a, S+b, by omega, by omega, by omega, ⟨b/P - a/P, ?_⟩, fun k => by rw [ph a k, ph b k, e1], fun k hk => segment_at (f := mask) e2 k hk⟩
  rw [Nat.mul_sub]; have := Nat.mul_le_mul_left P m3; omega

/-- **No state of the strip comes back.** If diagonals `d` and `d + 1` agree with diagonals `d + q` and `d + 1 + q`, seen `q` ticks later, all diagonals
before them agree, too, and the black edge would come back. -/
theorem no_return {x : Int → Bool} (x0 : x 0 = true) (white : ∀ p, p < 0 → x p = false) {d q r : Nat} (hq : 0 < q)
    (h0 : ∀ s, r ≤ s → diag x d s = diag x (d+q) (s+q)) (h1 : ∀ s, r ≤ s → diag x (d+1) s = diag x (d+1+q) (s+q)) : False := by
  have back : ∀ k : Nat, (∀ s, r ≤ s → diag x ((d:Int)-k) s = diag x ((d:Int)-k+q) (s+q)) ∧
      ∀ s, r ≤ s → diag x ((d:Int)-k+1) s = diag x ((d:Int)-k+1+q) (s+q) := by
    intro k; induction k with
    | zero => simpa using ⟨h0, h1⟩
    | succ k ih =>
      have e : (d:Int) - ((k+1:Nat):Int) = d-k-1 := by omega
      rw [e]
      refine ⟨fun s hs => ?_, fun s hs => by rw [show (d:Int)-k-1+1 = d-k by omega]; exact ih.1 s hs⟩
      have A := diag_step x ((d:Int)-k-1) s
      have B := diag_step x ((d:Int)-k-1+q) (s+q)
      rw [show (d:Int)-k-1+2 = d-k+1 by omega, show (d:Int)-k-1+1 = d-k by omega] at A
      rw [show (d:Int)-k-1+q+2 = d-k+1+q by omega, show (d:Int)-k-1+q+1 = d-k+q by omega, show s+q+1 = s+1+q by omega] at B
      rw [ih.2 (s+1) (by omega), ih.2 s hs, ih.1 s hs, B] at A
      revert A; cases diag x ((d:Int)-k-1) s <;> cases diag x ((d:Int)-k-1+q) (s+q) <;> cases (diag x ((d:Int)-k+q)
          (s+q) || diag x ((d:Int)-k+1+q) (s+q)) <;> decide
  have := (back (d+q)).1 r (Nat.le_refl r)
  rw [show (d:Int) - ((d+q:Nat):Int) + q = 0 by omega, show diag x 0 (r+q) = true from evol_left_edge x0 white _] at this
  have z : diag x ((d:Int) - ((d+q:Nat):Int)) r = false :=
    Rule30FiniteConfigs.evol_eq_false_of_lt white r _ (by omega)
  rw [z] at this; exact absurd this (by decide)

/-- **Main step.** Take a pattern with leftmost black cell at `0`. Let column `i` have period `P` from tick `T` on, and let all left diagonals up to
number `d` have the common period `L ≤ m` from tick `T` on. If some list of mask words covers every row and has at most `C` words of `m` masks beside
every column word, then `d ≤ T + i + L + P * C`. -/
theorem level_short {cand : List Bool → List (List Bool)} (cover : Covers cand) {m C : Nat} (count : ∀ c, c.length = m → (cand c).length ≤ C)
    {x : Int → Bool} (x0 : x 0 = true) (white : ∀ p, p < 0 → x p = false) {i : Int} {T P L d : Nat} (hp : 0 < P)
    (hT : 0 ≤ T + i + L) (hL : 0 < L) (hn : L ≤ m) (per : ∀ t, T ≤ t → evol x (t+P) i = evol x t i)
    (common : ∀ e : Int, e ≤ d → ∀ s, T ≤ s → diag x e (s+L) = diag x e s) : (d:Int) ≤ T + i + L + P * C := by
  refine Classical.byContradiction fun big => ?_
  obtain ⟨a, b, ha, ab, hb, ⟨q, hq⟩, col, msk⟩ := two_equal cover count (x := x) (i := i) (S := T+L) hp fun t h => per t (by omega)
  have hb' : (b:Int) + i + 1 ≤ d := by have : (b:Int) ≤ T + L + (P * C : Nat) := by omega
                                       push_cast at this big; omega
  have row : ∀ j : Nat, j ≤ L → evol x a (i-j) = evol x b (i-j) := fun j hj => by
    simpa using left_eq (m := m) (fun k _ => col k) msk j 0 (by omega)
  -- the column `L` places to the left copies column `i`
  have copy : ∀ t : Nat, T + L ≤ t → (t:Int) + i ≤ d + L → evol x t (i-L) = evol x (t-L) i := by
    intro t h1 h2
    have := common ((t:Int)+i-L) (by omega) (t-L) (by omega)
    unfold diag at this
    rwa [show t-L+L = t by omega, show (t:Int)+i-L-t = i-L by omega, show (t:Int)+i-L-((t-L:Nat):Int) = i by omega] at this
  have far : ∀ s, s ≤ L → evol x (a+s) (i-L) = evol x (b+s) (i-L) := by
    intro s hs
    rw [copy (a+s) (by omega) (by omega), copy (b+s) (by omega) (by omega), show b+s-L = a+s-L+P*q by omega]
    exact (many (f := fun t => evol x t i) per q (a+s-L) (by omega)).symm
  have strip : ∀ s, s ≤ L → ∀ j : Nat, j ≤ L → evol x (a+s) (i-j) = evol x (b+s) (i-j) := by
    intro s; induction s with
    | zero => exact fun _ => row
    | succ s ih =>
      intro hs j hj
      by_cases j0 : j = 0
      · subst j0; simpa using col (s+1)
      by_cases jL : j = L
      · subst jL; exact far (s+1) hs
      have A := ih (by omega) (j-1) (by omega)
      have B := ih (by omega) j hj
      have C := ih (by omega) (j+1) (by omega)
      rw [show i-((j-1:Nat):Int) = i-j+1 by omega] at A
      rw [show i-((j+1:Nat):Int) = i-j-1 by omega] at C
      rw [← Nat.add_assoc, ← Nat.add_assoc, step, step, A, B, C]
  obtain ⟨e, he⟩ : ∃ e : Nat, (e:Int) = a + i := ⟨((a:Int)+i).toNat, by omega⟩
  refine no_return x0 white (d := e) (q := b-a) (r := a+1) (by omega) (fun s hs => ?_) fun s hs => ?_
  · refine extend (f := diag x e) (g := fun s => diag x ((e:Int)+(b-a:Nat)) (s+(b-a))) hL (fun s hs => common e (by omega) s (by omega))
      (fun s hs => by have := common ((e:Int)+(b-a:Nat)) (by omega) (s+(b-a)) (by omega); rwa [show s+(b-a)+L = s+L+(b-a) by omega] at this)
      (fun s hs => ?_) s (show a ≤ s by omega)
    have := strip s (by omega) s (by omega)
    unfold diag
    rwa [show (e:Int) - ((a+s:Nat):Int) = i-s by omega, show a+s+(b-a) = b+s by omega, show (e:Int)+(b-a:Nat)-((b+s:Nat):Int) = i-s by omega]
  · refine extend (f := diag x ((e:Int)+1)) (g := fun s => diag x ((e:Int)+1+(b-a:Nat)) (s+(b-a))) hL (fun s hs => common _ (by omega) s (by omega))
      (fun s hs => by have := common ((e:Int)+1+(b-a:Nat)) (by omega) (s+(b-a)) (by omega); rwa [show s+(b-a)+L = s+L+(b-a) by omega] at this)
      (fun s hs => ?_) s (show a+1 ≤ s by omega)
    have := strip (s+1) (by omega) s (by omega)
    unfold diag
    rwa [show (e:Int)+1 - ((a+1+s:Nat):Int) = i-s by omega, show a+1+s = a+(s+1) by omega, show a+(s+1)+(b-a) = b+(s+1) by omega,
      show (e:Int)+1+(b-a:Nat)-((b+(s+1):Nat):Int) = i-s by omega]

/-- With the two-cell count of `Rule30MaskedForkRate`: `d ≤ T + i + L + P * 2^(n+1)` for `L ≤ 2 n`. This is the better one for small `L`. -/
theorem level_short_two {x : Int → Bool} (x0 : x 0 = true) (white : ∀ p, p < 0 → x p = false) {i : Int} {T P L n d : Nat} (hp : 0 < P)
    (hT : 0 ≤ T + i + L) (hL : 0 < L) (hn : L ≤ 2*n) (per : ∀ t, T ≤ t → evol x (t+P) i = evol x t i)
    (common : ∀ e : Int, e ≤ d → ∀ s, T ≤ s → diag x e (s+L) = diag x e s) : (d:Int) ≤ T + i + L + P * (2^(n+1) : Nat) :=
  level_short two_cover (fun c hc => Rule30MaskedForkRate.masked_word_count n c hc) x0 white hp hT hL hn per common

/-- With the four-cell count of `Rule30Certificates.HorizontalDiversity`: `d ≤ T + i + L + P * ⌊6 (5/4)^L⌋`. This is the better one at `L = 16`. -/
theorem level_short_four {x : Int → Bool} (x0 : x 0 = true) (white : ∀ p, p < 0 → x p = false) {i : Int} {T P L d : Nat} (hp : 0 < P)
    (hT : 0 ≤ T + i + L) (hL : 0 < L) (per : ∀ t, T ≤ t → evol x (t+P) i = evol x t i)
    (common : ∀ e : Int, e ≤ d → ∀ s, T ≤ s → diag x e (s+L) = diag x e s) : (d:Int) ≤ T + i + L + P * (6 * 5^L / 4^L : Nat) :=
  level_short (cand := fun c => Rule30Certificates.HorizontalDiversity.words c 0) Rule30Certificates.HorizontalDiversity.observations_mem (m := L)
    (fun c hc => by
      have := Rule30Certificates.HorizontalDiversity.masked_word_count c; rw [hc] at this
      exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 4))).mpr this) x0 white hp hT hL (Nat.le_refl _) per common

/-- With the seven-cell count of `Rule30SevenCellChannel`: `d ≤ T + i + L + P * ⌊24 (63/53)^L⌋`. This is the better one from `L = 28` on. -/
theorem level_short_seven {x : Int → Bool} (x0 : x 0 = true) (white : ∀ p, p < 0 → x p = false) {i : Int} {T P L d : Nat} (hp : 0 < P)
    (hT : 0 ≤ T + i + L) (hL : 0 < L) (per : ∀ t, T ≤ t → evol x (t+P) i = evol x t i)
    (common : ∀ e : Int, e ≤ d → ∀ s, T ≤ s → diag x e (s+L) = diag x e s) : (d:Int) ≤ T + i + L + P * (24 * 63^L / 53^L : Nat) :=
  level_short Rule30SevenCellChannel.candidate_cover (m := L) (fun c hc => by
    have := Rule30SevenCellChannel.masked_word_count c; rw [hc] at this
    exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 53))).mpr this) x0 white hp hT hL (Nat.le_refl _) per common

theorem le_pow (L : Nat) : (53 + 10*L) * 53^L ≤ 53 * 63^L := by
  induction L with
  | zero => decide
  | succ L ih =>
    have h1 : (53 + 10*(L+1)) * 53^(L+1) ≤ 63 * ((53 + 10*L) * 53^L) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc 63, Nat.mul_comm (53^L) 53, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    have h2 := Nat.mul_le_mul_left 63 ih
    rw [Nat.pow_succ 63, Nat.mul_comm (63^L) 63, Nat.mul_left_comm 53]; exact Nat.le_trans h1 h2

/-- **Criterion.** If the common periods `L` of the left diagonals last longer than every multiple of `(63/53)^L`, no column of the undisturbed pattern
is eventually periodic. -/
theorem no_period_of_long_levels {x : Int → Bool} (u : Undisturbed x)
    (long : ∀ C : Nat, ∃ L d : Nat, 0 < L ∧ C * 63^L < d * 53^L ∧ ∀ e : Nat, e ≤ d → ∀ s, diag x e (s+L) = diag x e s) (i : Int)
    (T : Nat) {P : Nat} (hp : 0 < P) : ¬ ∀ t, T ≤ t → evol x (t+P) i = evol x t i := by
  intro per
  obtain ⟨L, d, hL, big, common⟩ := long (T + 2*i.natAbs + 6 + 24*P)
  have neg : ∀ e : Int, e < 0 → ∀ s, diag x e s = false := fun e he s => Rule30FiniteConfigs.evol_eq_false_of_lt u.white s _ (by omega)
  have main := level_short_seven u.edge u.white (i := i) (T := T + i.natAbs) (L := L) (d := d) hp (by omega) hL
      (fun t h => per t (by omega))
    fun e he s _ => by
      by_cases h : e < 0
      · rw [neg e h, neg e h]
      · obtain ⟨m, rfl⟩ : ∃ m : Nat, e = m := ⟨e.toNat, by omega⟩
        exact common m (by omega) s
  have h1 : d ≤ (T + 2*i.natAbs + L) + P * (24 * 63^L / 53^L) := by
    have c : (P:Int) * ((24 * 63^L / 53^L : Nat):Int) = ((P * (24 * 63^L / 53^L) : Nat):Int) := by rw [Int.natCast_mul]
    rw [c] at main
    clear big; generalize P * (24 * 63^L / 53^L) = Q at *; omega
  have h2 := Nat.mul_le_mul_right (53^L) h1
  have h3 : P * (24 * 63^L / 53^L) * 53^L ≤ 24*P * 63^L := by
    rw [Nat.mul_assoc, Nat.mul_comm 24 P, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have h4 : (T + 2*i.natAbs) * 53^L ≤ (T + 2*i.natAbs) * 63^L := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) L)
  have h5 : L * 53^L ≤ 6 * 63^L := by
    have := le_pow L; rw [Nat.add_mul, Nat.mul_assoc] at this; omega
  rw [Nat.add_mul, Nat.add_mul] at h2
  rw [Nat.add_mul, Nat.add_mul] at big
  omega

/-! ### Numbers -/

theorem diag_white {x : Int → Bool} (white : ∀ p, p < 0 → x p = false) {e : Int} (he : e < 0) (s : Nat) : diag x e s = false :=
  Rule30FiniteConfigs.evol_eq_false_of_lt white s _ (by omega)

theorem diag_Ld (x : Int → Bool) (j s : Nat) : diag x j s = Ld x 0 j s := by
  unfold diag Ld; rw [show (0:Int) - s + j = j - s by omega]

/-- In every pattern with leftmost black cell at `0`, the left diagonals up to number 87,866 have period 16 from tick 177,575 on
(`Rule30FourFronts.forced_front_four_left_side`). -/
theorem sixteen {x : Int → Bool} (x0 : x 0 = true) (white : ∀ p, p < 0 → x p = false) {e : Int} (he : e ≤ 87866) {s : Nat} (hs : 177575 ≤ s) :
    diag x e (s+16) = diag x e s := by
  by_cases h : e < 0
  · rw [diag_white white h, diag_white white h]
  obtain ⟨j, rfl⟩ : ∃ j : Nat, e = j := ⟨e.toNat, by omega⟩
  rw [diag_Ld, diag_Ld]
  obtain ⟨r, hr, c⟩ := Rule30FourFronts.forced_front_four_left_side white x0
  have go : ∀ v, Rule30UniversalLeftSide.rowAt 87867 v 16 = v →
      Rule30FourFrontsBase.OnStrip (Ld x 0) v r 177560 87866 → Ld x 0 j (s+16) = Ld x 0 j s := by
    intro v hv o
    have h1 := o j (by omega) (s-r+16) (by omega)
    have h2 := o j (by omega) (s-r) (by omega)
    rw [show s-r+16+r = s+16 by omega] at h1; rw [show s-r+r = s by omega] at h2
    rw [h1, h2]; exact Sp_add_mul hv j (s-r) 1
  rcases c with c | c | c | c
  · exact go _ A0_return c
  · exact go _ A1_return c
  · exact go _ B0_return c
  · exact go _ B1_return c

/-- In an undisturbed pattern they have period 16 from the first tick on. -/
theorem sixteen_undisturbed {x : Int → Bool} (u : Undisturbed x) {e : Int} (he : e ≤ 87866) (s : Nat) : diag x e (s+16) = diag x e s := by
  by_cases h : e < 0
  · rw [diag_white u.white h, diag_white u.white h]
  obtain ⟨j, rfl⟩ : ∃ j : Nat, e = j := ⟨e.toNat, by omega⟩
  obtain ⟨L, pos, per⟩ := u.periodic j
  have m := many (f := diag x j) (T := 0) (P := L) fun t _ => per t
  have big : 177575 ≤ s + L*177575 := by have := Nat.le_mul_of_pos_left 177575 pos; omega
  rw [← m 177575 (s+16) (Nat.zero_le _), ← m 177575 s (Nat.zero_le _), show s+16+L*177575 = s+L*177575+16 by omega]
  exact sixteen u.edge u.white he big

theorem early_of_common {x : Int → Bool} (x0 : x 0 = true) (white : ∀ p, p < 0 → x p = false) {i : Int} {T P : Nat} (hp : 0 < P)
    (small : 213*P + 16 < 87866) (early : T + i + 213*P + 16 < 87866)
    (common : ∀ e : Int, e ≤ 87866 → ∀ s, T ≤ s → diag x e (s+16) = diag x e s) :
    ¬ ∀ t, T ≤ t → evol x (t+P) i = evol x t i := by
  intro per
  have key : ∀ S : Nat, T ≤ S → 0 ≤ (S:Int) + i → (S:Int) + i + 213*P + 16 < 87866 → False := fun S h1 h2 h3 => by
    have := level_short_four x0 white (i := i) (T := S) (P := P) (L := 16) (d := 87866) hp (by omega) (by omega)
      (fun t h => per t (by omega)) fun e he s hs => common e he s (by omega)
    rw [show 6 * 5^16 / 4^16 = 213 by decide] at this; omega
  by_cases h : 0 ≤ (T:Int) + i
  · exact key T (Nat.le_refl _) h early
  · exact key (-i).toNat (by omega) (by omega) (by omega)

/-- **No column near the left edge of an undisturbed pattern has a small period from early on.** For example `P ≤ 400` and `T + i ≤ 2600`. -/
theorem no_early_period {x : Int → Bool} (u : Undisturbed x) {i : Int} {T P : Nat} (hp : 0 < P) (small : 213*P + 16 < 87866)
    (early : T + i + 213*P + 16 < 87866) : ¬ ∀ t, T ≤ t → evol x (t+P) i = evol x t i :=
  early_of_common u.edge u.white hp small early fun _ he s _ => sixteen_undisturbed u he s

/-- The same in every pattern with a leftmost black cell, for `T ≥ 177,575`. These are columns far to the left. -/
theorem no_early_period_any {x : Int → Bool} (x0 : x 0 = true) (white : ∀ p, p < 0 → x p = false) {i : Int} {T P : Nat} (hp : 0 < P)
    (hT : 177575 ≤ T) (small : 213*P + 16 < 87866) (early : T + i + 213*P + 16 < 87866) : ¬ ∀ t, T ≤ t → evol x (t+P) i = evol x t i :=
  early_of_common x0 white hp small early fun _ he _ hs => sixteen x0 white he (by omega)

end Ruliology.CellularAutomata.Rule30UndisturbedLevels
