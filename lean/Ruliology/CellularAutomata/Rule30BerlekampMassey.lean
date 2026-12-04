module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Linear feedback shift registers, Massey's jump bound, and Berlekamp-Massey linear complexity

This module formalizes LFSRs over `F_2`, proves exact equivalence with `EventuallyPeriodic`
(with explicit period bound `P <= 2 ^ L`) and `Problem1`, proves Massey's 1969 `N + 1 - L`
discrepancy jump lower bound, proves exact minimality of the executable Berlekamp-Massey
synthesizer `bmRun`, proves `Problem1` iff `linComp center N` is unbounded, and proves
Gustavson's step recurrence and universal `±1` complement stability of `linComp`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30BerlekampMassey
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
/-! ### 0. Finite XOR Summations & LFSR Discrepancy Algebra over `F_2` -/

def xorRange : Nat -> (Nat -> Bool) -> Bool
  | 0, _ => false
  | n + 1, g => xorRange n g ^^ g n

private theorem bxor_four (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem band_bxor_right (a b d : Bool) : ((a ^^ b) && d) = ((a && d) ^^ (b && d)) := by
  cases a <;> cases b <;> cases d <;> rfl

private theorem band_not_right (a b : Bool) : (a && (!b)) = ((a && b) ^^ a) := by
  cases a <;> cases b <;> rfl

private theorem band_swap_left (a b d : Bool) : (a && (b && d)) = (b && (a && d)) := by
  cases a <;> cases b <;> cases d <;> rfl

private theorem xorRange_false : forall M : Nat, xorRange M (fun _ => false) = false
  | 0 => rfl
  | n + 1 => by dsimp only [xorRange]; rw [xorRange_false n]; rfl

private theorem xorRange_congr {M : Nat} {f g : Nat -> Bool}
    (h : forall i, i < M -> f i = g i) : xorRange M f = xorRange M g := by
  induction M with
  | zero => rfl
  | succ n ih =>
    dsimp only [xorRange]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem xorRange_xor (f g : Nat -> Bool) : forall M : Nat,
    xorRange M (fun i => f i ^^ g i) = (xorRange M f ^^ xorRange M g)
  | 0 => rfl
  | n + 1 => by dsimp only [xorRange]; rw [xorRange_xor f g n, bxor_four]

private theorem xorRange_and_left (b : Bool) (g : Nat -> Bool) : forall M : Nat,
    xorRange M (fun i => b && g i) = (b && xorRange M g)
  | 0 => by cases b <;> rfl
  | n + 1 => by
    dsimp only [xorRange]; rw [xorRange_and_left b g n]
    cases b <;> cases xorRange n g <;> cases g n <;> rfl

private theorem xorRange_swap (h : Nat -> Nat -> Bool) : forall A B : Nat,
    xorRange A (fun i => xorRange B (fun j => h i j)) = xorRange B (fun j => xorRange A (fun i => h i j))
  | 0, B => by dsimp only [xorRange]; symm; exact xorRange_false B
  | A + 1, B => by dsimp only [xorRange]; rw [xorRange_swap h A B, ← xorRange_xor]

private theorem xorRange_trim (g : Nat -> Bool) : forall (u M : Nat), u ≤ M ->
    (forall i, u ≤ i -> i < M -> g i = false) -> xorRange u g = xorRange M g
  | u, 0, hu, _ => by
    have hu0 : u = 0 := by omega
    rw [hu0]
  | u, n + 1, hu, hz => by
    by_cases hun : u = n + 1
    · rw [hun]
    · dsimp only [xorRange]
      rw [hz n (by omega) (by omega), Bool.xor_false]
      exact xorRange_trim g u n (by omega) (fun i h1 h2 => hz i h1 (by omega))

private theorem xorRange_single (v : Bool) {k : Nat} : forall {M : Nat}, k < M ->
    xorRange M (fun i => if i = k then v else false) = v
  | 0, h => by omega
  | n + 1, h => by
    dsimp only [xorRange]
    by_cases hnk : n = k
    · rw [hnk, ite_eq_left rfl]
      have hz : xorRange k (fun i => if i = k then v else false) = xorRange k (fun _ => false) := by
        apply xorRange_congr; intro i hi; exact ite_eq_right (by omega)
      rw [hz, xorRange_false, Bool.false_xor]
    · rw [ite_eq_right hnk, Bool.xor_false, xorRange_single v (by omega)]

private theorem xorRange_shift (sh : Nat) (g : Nat -> Bool) : forall K : Nat,
    xorRange (sh + K) (fun i => if sh ≤ i then g (i - sh) else false) = xorRange K g
  | 0 => by
    rw [Nat.add_zero]; dsimp only [xorRange]
    have hz : xorRange sh (fun i => if sh ≤ i then g (i - sh) else false) = xorRange sh (fun _ => false) := by
      apply xorRange_congr; intro i hi; exact ite_eq_right (by omega)
    rw [hz, xorRange_false]
  | K + 1 => by
    rw [show sh + (K + 1) = (sh + K) + 1 by omega]
    dsimp only [xorRange]
    rw [xorRange_shift sh g K, ite_eq_left (by omega : sh ≤ sh + K), show sh + K - sh = K by omega]

def tapCoeff (L : Nat) (c : Nat -> Bool) (i : Nat) : Bool :=
  if i = 0 then true else if i ≤ L then c i else false

def lfsrDiscrepancy (f : Nat -> Bool) (L : Nat) (c : Nat -> Bool) (n : Nat) : Bool :=
  xorRange (L + 1) (fun i => tapCoeff L c i && f (n - i))

def GeneratesPrefix (f : Nat -> Bool) (L : Nat) (c : Nat -> Bool) (N : Nat) : Prop :=
  forall n : Nat, L ≤ n -> n < N -> lfsrDiscrepancy f L c n = false

def GeneratesFrom (f : Nat -> Bool) (T L : Nat) (c : Nat -> Bool) : Prop :=
  forall n : Nat, T + L ≤ n -> lfsrDiscrepancy f L c n = false

theorem lfsrDiscrepancy_eq_split (f : Nat -> Bool) (L : Nat) (c : Nat -> Bool) (n : Nat) :
    lfsrDiscrepancy f L c n = (f n ^^ xorRange L (fun j => c (j + 1) && f (n - (j + 1)))) := by
  dsimp only [lfsrDiscrepancy]
  induction L with
  | zero => dsimp only [xorRange, tapCoeff]; simp
  | succ m ih =>
    have htrim : xorRange (m + 1) (fun i => tapCoeff (m + 1) c i && f (n - i)) =
        xorRange (m + 1) (fun i => tapCoeff m c i && f (n - i)) := by
      apply xorRange_congr; intro i hi; dsimp only [tapCoeff]
      by_cases hi0 : i = 0
      · rw [ite_eq_left hi0, ite_eq_left hi0]
      · rw [ite_eq_right hi0, ite_eq_right hi0, ite_eq_left (by omega), ite_eq_left (by omega)]
    rw [show xorRange (m + 2) (fun i => tapCoeff (m + 1) c i && f (n - i)) =
          (xorRange (m + 1) (fun i => tapCoeff (m + 1) c i && f (n - i)) ^^ (tapCoeff (m + 1) c (m + 1) && f (n - (m + 1)))) from rfl]
    rw [show xorRange (m + 1) (fun j => c (j + 1) && f (n - (j + 1))) =
          (xorRange m (fun j => c (j + 1) && f (n - (j + 1))) ^^ (c (m + 1) && f (n - (m + 1)))) from rfl]
    rw [htrim, ih]
    dsimp only [tapCoeff]; rw [ite_eq_right (by omega : m + 1 ≠ 0), ite_eq_left (Nat.le_refl _), Bool.xor_assoc]

/-! ### 1. Finite State-Space Pigeonhole & LFSR-Periodicity Equivalence -/

def NoDup {α : Type} : List α -> Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

def allFin : (M : Nat) -> List (Fin M)
  | 0 => []
  | M + 1 => ⟨0, Nat.succ_pos M⟩ :: (allFin M).map (fun x => ⟨x.val + 1, by omega⟩)

private theorem allFin_length : forall M : Nat, (allFin M).length = M
  | 0 => rfl
  | M + 1 => by dsimp only [allFin, List.length]; rw [List.length_map, allFin_length M]

private theorem mem_allFin : forall (M : Nat) (x : Fin M), x ∈ allFin M
  | 0, ⟨_, h⟩ => nomatch h
  | M + 1, ⟨0, _⟩ => List.mem_cons_self
  | M + 1, ⟨v + 1, hv⟩ => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨v, by omega⟩, mem_allFin M _, rfl⟩)

private theorem filter_neq_len_lt {α : Type} [DecidableEq α] :
    forall {ys : List α} {x : α}, x ∈ ys -> (ys.filter (fun z => !decide (z = x))).length < ys.length
  | [], _, h => nomatch h
  | y :: ys, x, hmem => by
    by_cases hyx : y = x
    · subst hyx; simp only [List.filter, decide_true, Bool.not_true, List.length]
      have hle : forall ws : List α, (ws.filter (fun z => !decide (z = y))).length ≤ ws.length := by
        intro ws; induction ws with
        | nil => simp
        | cons w rest ih => dsimp only [List.filter]; cases !decide (w = y) <;> dsimp only [List.length] <;> omega
      have := hle ys; omega
    · rcases List.mem_cons.mp hmem with rfl | hm
      · exact absurd rfl hyx
      · simp only [List.filter, decide_eq_false hyx, Bool.not_false, List.length]
        have := filter_neq_len_lt hm; omega

private theorem noDup_subset_len_le {α : Type} [DecidableEq α] :
    forall (xs ys : List α), NoDup xs -> (forall x, x ∈ xs -> x ∈ ys) -> xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, ⟨hnx, hnd⟩, hsub => by
    have hx : x ∈ ys := hsub x List.mem_cons_self
    have hlt := filter_neq_len_lt hx
    have hsub' : forall z, z ∈ xs -> z ∈ ys.filter (fun w => !decide (w = x)) := by
      intro z hz; refine List.mem_filter.mpr ⟨hsub z (List.mem_cons_of_mem x hz), ?_⟩
      simp [show z ≠ x from fun heq => hnx (heq ▸ hz)]
    have ih := noDup_subset_len_le xs (ys.filter (fun w => !decide (w = x))) hnd hsub'
    dsimp only [List.length]; omega

private theorem fin_pigeonhole {M : Nat} (g : Nat -> Fin M) :
    exists a b : Nat, a < b ∧ b ≤ M ∧ g a = g b := by
  refine Classical.byContradiction fun hnone => ?_
  have hnd : forall k : Nat, k ≤ M + 1 -> NoDup ((List.range k).map g) := by
    intro k; induction k with
    | zero => intros; trivial
    | succ m ih =>
      intro hm; rw [List.range_succ, List.map_append]; dsimp only [List.map]
      have ihm := ih (by omega)
      have hnot : g m ∉ (List.range m).map g := by
        intro hmem; rcases List.mem_map.mp hmem with ⟨a, ha, heq⟩
        exact hnone ⟨a, m, List.mem_range.mp ha, by omega, heq⟩
      revert ihm hnot; generalize (List.range m).map g = xs; intro ihm hnot
      induction xs with
      | nil => dsimp only [List.nil_append, NoDup]; exact ⟨(fun h => nomatch h), trivial⟩
      | cons y ys ihxs =>
        rcases ihm with ⟨hny, hndy⟩; dsimp only [List.cons_append, NoDup]
        refine ⟨?_, ihxs hndy (fun hm' => hnot (List.mem_cons_of_mem y hm'))⟩
        intro hm'; rcases List.mem_append.mp hm' with h1 | h2
        · exact hny h1
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hnot List.mem_cons_self
          · nomatch h3
  have hle := noDup_subset_len_le ((List.range (M + 1)).map g) (allFin M)
    (hnd (M + 1) (Nat.le_refl _)) (fun x _ => mem_allFin M x)
  rw [List.length_map, List.length_range, allFin_length] at hle; omega

def packState (f : Nat -> Bool) : (L : Nat) -> Nat -> Fin (2 ^ L)
  | 0, _ => ⟨0, by decide⟩
  | L + 1, t =>
    let sub := packState f L (t + 1)
    ⟨(if f t then 1 else 0) + 2 * sub.val, by have := sub.isLt; rw [Nat.pow_succ]; cases f t <;> simp <;> omega⟩

private theorem packState_testBit : forall (f : Nat -> Bool) (L t j : Nat),
    j < L -> (packState f L t).val.testBit j = f (t + j)
  | _, 0, _, _, hj => by omega
  | f, L + 1, t, 0, _ => by
    dsimp only [packState]; rw [Nat.testBit_zero, Nat.add_zero]; cases f t <;> simp <;> omega
  | f, L + 1, t, j + 1, hj => by
    dsimp only [packState]; rw [Nat.testBit_succ]
    have hdiv : ((if f t then 1 else 0) + 2 * (packState f L (t + 1)).val) / 2 = (packState f L (t + 1)).val := by
      cases f t <;> simp <;> omega
    rw [hdiv, packState_testBit f L (t + 1) j (by omega), show t + 1 + j = t + (j + 1) by omega]

private theorem packState_eq_iff (f1 f2 : Nat -> Bool) : forall (L t1 t2 : Nat),
    packState f1 L t1 = packState f2 L t2 ↔ (forall j : Nat, j < L -> f1 (t1 + j) = f2 (t2 + j))
  | 0, _, _ => ⟨fun _ _ hj => by omega, fun _ => Fin.ext (by omega)⟩
  | L + 1, t1, t2 => by
    constructor
    · intro heq j hj
      have hb1 := packState_testBit f1 (L + 1) t1 j hj
      have hb2 := packState_testBit f2 (L + 1) t2 j hj
      rw [heq] at hb1; exact hb1.symm.trans hb2
    · intro hall; apply Fin.ext; dsimp only [packState]
      have h0 := hall 0 (by omega); simp only [Nat.add_zero] at h0
      have hsub := (packState_eq_iff f1 f2 L (t1 + 1) (t2 + 1)).mpr (fun j hj => by
        rw [show t1 + 1 + j = t1 + (j + 1) by omega, show t2 + 1 + j = t2 + (j + 1) by omega]
        exact hall (j + 1) (by omega))
      rw [h0, hsub]

/-- Equivalence over `F_2` between eventual LFSR generation (`GeneratesFrom`) and `EventuallyPeriodic`
(with explicit period bound `P <= 2 ^ L`), plus the exact LFSR characterization of `Problem1`. -/
theorem lfsr_generates_iff_eventuallyPeriodic_and_problem1 :
    (forall f : Nat -> Bool,
      (exists T L : Nat, exists c : Nat -> Bool, GeneratesFrom f T L c) ↔ EventuallyPeriodic f) ∧
    (forall (f : Nat -> Bool) (T L : Nat) (c : Nat -> Bool),
      GeneratesFrom f T L c -> exists T' P : Nat, 0 < P ∧ P ≤ 2 ^ L ∧ forall t : Nat, T' ≤ t -> f (t + P) = f t) ∧
    (Problem1 ↔ forall (T L : Nat) (c : Nat -> Bool), ¬ GeneratesFrom center T L c) := by
  have hbound : forall (f : Nat -> Bool) (T L : Nat) (c : Nat -> Bool),
      GeneratesFrom f T L c -> exists T' P : Nat, 0 < P ∧ P ≤ 2 ^ L ∧ forall t : Nat, T' ≤ t -> f (t + P) = f t := by
    intro f T L c hgen
    cases L with
    | zero =>
      refine ⟨T, 1, by omega, by simp, fun t ht => ?_⟩
      have h1 := hgen t (by omega); have h2 := hgen (t + 1) (by omega)
      rw [lfsrDiscrepancy_eq_split] at h1 h2; dsimp only [xorRange] at h1 h2
      rw [Bool.xor_false] at h1 h2; rw [h1, h2]
    | succ m =>
      let L := m + 1
      obtain ⟨a, b, hab, hbM, hstate⟩ := fin_pigeonhole (fun k => packState f L (T + k))
      let T' := T + a
      let P := b - a
      have hP_pos : 0 < P := by omega
      have hP_le : P ≤ 2 ^ L := by omega
      have hTb : T + b = T' + P := by omega
      rw [hTb] at hstate
      have hstep_agree : forall s : Nat, packState f L (T' + s) = packState f L (T' + P + s) := by
        intro s; induction s with
        | zero => simpa [Nat.add_zero] using hstate
        | succ r ih =>
          have hall := (packState_eq_iff f f L (T' + r) (T' + P + r)).mp ih
          refine (packState_eq_iff f f L (T' + (r + 1)) (T' + P + (r + 1))).mpr (fun j hj => ?_)
          by_cases hjm : j < m
          · rw [show T' + (r + 1) + j = T' + r + (j + 1) by omega,
                show T' + P + (r + 1) + j = T' + P + r + (j + 1) by omega]
            exact hall (j + 1) (by omega)
          · have hjeq : j = m := by omega
            rw [hjeq, show T' + (r + 1) + m = T' + r + L by omega,
                show T' + P + (r + 1) + m = T' + P + r + L by omega]
            have hd1 := hgen (T' + r + L) (by omega)
            have hd2 := hgen (T' + P + r + L) (by omega)
            rw [lfsrDiscrepancy_eq_split] at hd1 hd2
            have hsum_eq : xorRange L (fun u => c (u + 1) && f (T' + r + L - (u + 1))) =
                xorRange L (fun u => c (u + 1) && f (T' + P + r + L - (u + 1))) := by
              apply xorRange_congr; intro u hu
              rw [show T' + r + L - (u + 1) = T' + r + (L - 1 - u) by omega,
                  show T' + P + r + L - (u + 1) = T' + P + r + (L - 1 - u) by omega,
                  hall (L - 1 - u) (by omega)]
            rw [hsum_eq] at hd1
            revert hd1 hd2
            cases f (T' + r + L) <;> cases f (T' + P + r + L) <;>
              cases xorRange L (fun u => c (u + 1) && f (T' + P + r + L - (u + 1))) <;> decide
      refine ⟨T', P, hP_pos, hP_le, fun t ht => ?_⟩
      have hs := (packState_eq_iff f f L (T' + (t - T')) (T' + P + (t - T'))).mp (hstep_agree (t - T')) 0 (by omega)
      rw [show T' + (t - T') + 0 = t by omega, show T' + P + (t - T') + 0 = t + P by omega] at hs; exact hs.symm
  have hiff : forall f : Nat -> Bool,
      (exists T L : Nat, exists c : Nat -> Bool, GeneratesFrom f T L c) ↔ EventuallyPeriodic f := by
    intro f; constructor
    · rintro ⟨T, L, c, hgen⟩
      obtain ⟨T', P, hP, _, hp⟩ := hbound f T L c hgen
      exact ⟨T', P, hP, hp⟩
    · rintro ⟨T, P, hP, hp⟩
      refine ⟨T, P, fun i => decide (i = P), fun n hn => ?_⟩
      rw [lfsrDiscrepancy_eq_split]
      have hsingle : xorRange P (fun j => decide (j + 1 = P) && f (n - (j + 1))) =
          xorRange P (fun j => if j = P - 1 then f (n - P) else false) := by
        apply xorRange_congr; intro j hj
        by_cases hjp : j = P - 1
        · simp [hjp, show P - 1 + 1 = P by omega]
        · have hne : j + 1 ≠ P := by omega
          rw [decide_eq_false hne, Bool.false_and, ite_eq_right hjp]
      rw [hsingle, xorRange_single (f (n - P)) (by omega : P - 1 < P)]
      have hper := hp (n - P) (by omega)
      rw [show n - P + P = n by omega] at hper
      rw [hper, Bool.xor_self]
  refine ⟨hiff, hbound, ?_⟩
  dsimp only [Problem1]; rw [← hiff center]
  constructor
  · intro hnot T L c hgen; exact hnot ⟨T, L, c, hgen⟩
  · rintro hall ⟨T, L, c, hgen⟩; exact hall T L c hgen

/-! ### 2. Massey's 1969 Discrepancy Jump Lower Bound (`N + 1 <= L + L'`) -/

/-- Massey's 1969 Discrepancy Jump Theorem: if `(L, c)` generates `f[0 .. N)` and has discrepancy
`true` at `N` (`L <= N`), then any LFSR `(L', c')` generating `f[0 .. N + 1)` satisfies `N + 1 <= L + L'`. -/
theorem massey_discrepancy_jump_lower_bound (f : Nat -> Bool) {L L' N : Nat} {c c' : Nat -> Bool}
    (_hLN : L ≤ N) (hgen : GeneratesPrefix f L c N) (hfail : lfsrDiscrepancy f L c N = true)
    (hgen' : GeneratesPrefix f L' c' (N + 1)) : N + 1 ≤ L + L' := by
  refine Classical.byContradiction fun hlt => ?_
  have hle : L + L' ≤ N := by omega
  let S := xorRange (L + 1) (fun i => xorRange (L' + 1) (fun j =>
    tapCoeff L c i && (tapCoeff L' c' j && f (N - i - j))))
  have hS_false : S = false := by
    dsimp only [S]
    have h0 : xorRange (L + 1) (fun i => xorRange (L' + 1) (fun j => tapCoeff L c i && (tapCoeff L' c' j && f (N - i - j)))) =
        xorRange (L + 1) (fun _ => false) := by
      apply xorRange_congr; intro i hi
      rw [xorRange_and_left]
      have hd' : xorRange (L' + 1) (fun j => tapCoeff L' c' j && f (N - i - j)) = lfsrDiscrepancy f L' c' (N - i) := rfl
      rw [hd', hgen' (N - i) (by omega) (by omega), Bool.and_false]
    rw [h0, xorRange_false]
  have hS_true : S = true := by
    dsimp only [S]; rw [xorRange_swap]
    have h1 : xorRange (L' + 1) (fun j => xorRange (L + 1) (fun i => tapCoeff L c i && (tapCoeff L' c' j && f (N - i - j)))) =
        xorRange (L' + 1) (fun j => if j = 0 then true else false) := by
      apply xorRange_congr; intro j hj
      have hswap_in : xorRange (L + 1) (fun i => tapCoeff L c i && (tapCoeff L' c' j && f (N - i - j))) =
          (tapCoeff L' c' j && lfsrDiscrepancy f L c (N - j)) := by
        dsimp only [lfsrDiscrepancy]; rw [← xorRange_and_left]; apply xorRange_congr; intro i _
        rw [band_swap_left, show N - i - j = N - j - i by omega]
      rw [hswap_in]
      by_cases hj0 : j = 0
      · rw [hj0, Nat.sub_zero, hfail, ite_eq_left rfl]; rfl
      · rw [ite_eq_right hj0, hgen (N - j) (by omega) (by omega), Bool.and_false]
    rw [h1, xorRange_single true (by omega : 0 < L' + 1)]
  rw [hS_false] at hS_true; nomatch hS_true

/-! ### 3. Executable Berlekamp-Massey Synthesizer & Exact Stage Minimality -/

structure BMState where
  L : Nat
  c : Nat -> Bool
  prevL : Nat
  b : Nat -> Bool
  shift : Nat

def bmInit : BMState := { L := 0, c := fun _ => false, prevL := 0, b := fun _ => false, shift := 1 }

def bmStep (f : Nat -> Bool) (N : Nat) (s : BMState) : BMState :=
  if lfsrDiscrepancy f s.L s.c N then
    if s.L = 0 then
      { L := N + 1, c := fun _ => false, prevL := 0, b := s.c, shift := 1 }
    else
      let c' := fun i => tapCoeff s.L s.c i ^^ (if s.shift ≤ i then tapCoeff s.prevL s.b (i - s.shift) else false)
      if 2 * s.L ≤ N then
        { L := N + 1 - s.L, c := c', prevL := s.L, b := s.c, shift := 1 }
      else
        { L := s.L, c := c', prevL := s.prevL, b := s.b, shift := s.shift + 1 }
  else
    { s with shift := s.shift + 1 }

def bmRun (f : Nat -> Bool) : Nat -> BMState
  | 0 => bmInit
  | N + 1 => bmStep f N (bmRun f N)

def linComp (f : Nat -> Bool) (N : Nat) : Nat := (bmRun f N).L

def BMValid (f : Nat -> Bool) (N : Nat) (s : BMState) : Prop :=
  (s.L ≤ N ∧ GeneratesPrefix f s.L s.c N) ∧
  (forall (L' : Nat) (c' : Nat -> Bool), GeneratesPrefix f L' c' N -> s.L ≤ L') ∧
  ((s.L = 0 ∧ s.shift = N + 1) ∨
   (1 ≤ s.L ∧ 1 ≤ s.shift ∧ s.shift ≤ N ∧ s.prevL ≤ N - s.shift ∧
    s.L + s.prevL = N - s.shift + 1 ∧
    GeneratesPrefix f s.prevL s.b (N - s.shift) ∧
    lfsrDiscrepancy f s.prevL s.b (N - s.shift) = true))

private theorem tap_shifted_disc (f : Nat -> Bool) {L L_new prevL sh n : Nat} {c b : Nat -> Bool}
    (hsh1 : 1 ≤ sh) (hL_le : L ≤ L_new) (hprev_le : sh + prevL ≤ L_new) :
    let c' := fun i => tapCoeff L c i ^^ (if sh ≤ i then tapCoeff prevL b (i - sh) else false)
    lfsrDiscrepancy f L_new c' n =
      (lfsrDiscrepancy f L c n ^^ lfsrDiscrepancy f prevL b (n - sh)) := by
  intro c'
  have hcoeff : forall i : Nat, i < L_new + 1 ->
      tapCoeff L_new c' i = (tapCoeff L c i ^^ (if sh ≤ i then tapCoeff prevL b (i - sh) else false)) := by
    intro i hi; dsimp only [tapCoeff]
    by_cases hi0 : i = 0
    · rw [hi0, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by omega : ¬ sh ≤ 0), Bool.xor_false]
    · rw [ite_eq_right hi0, ite_eq_left (by omega : i ≤ L_new)]; rfl
  dsimp only [lfsrDiscrepancy]
  have h1 : xorRange (L_new + 1) (fun i => tapCoeff L_new c' i && f (n - i)) =
      xorRange (L_new + 1) (fun i => (tapCoeff L c i && f (n - i)) ^^
        ((if sh ≤ i then tapCoeff prevL b (i - sh) else false) && f (n - i))) := by
    apply xorRange_congr; intro i hi; rw [hcoeff i hi, band_bxor_right]
  rw [h1, xorRange_xor]
  have hleft : xorRange (L + 1) (fun i => tapCoeff L c i && f (n - i)) =
      xorRange (L_new + 1) (fun i => tapCoeff L c i && f (n - i)) := by
    refine xorRange_trim _ (L + 1) (L_new + 1) (by omega) (fun i hi1 _ => ?_)
    dsimp only [tapCoeff]; rw [ite_eq_right (by omega), ite_eq_right (by omega), Bool.false_and]
  have hright : xorRange (L_new + 1) (fun i => (if sh ≤ i then tapCoeff prevL b (i - sh) else false) && f (n - i)) =
      xorRange (prevL + 1) (fun j => tapCoeff prevL b j && f (n - sh - j)) := by
    let K := L_new + 1 - sh
    have hsumK : L_new + 1 = sh + K := by omega
    have h2 : xorRange (L_new + 1) (fun i => (if sh ≤ i then tapCoeff prevL b (i - sh) else false) && f (n - i)) =
        xorRange (sh + K) (fun i => if sh ≤ i then tapCoeff prevL b (i - sh) && f (n - sh - (i - sh)) else false) := by
      rw [hsumK]; apply xorRange_congr; intro i _
      by_cases hsi : sh ≤ i
      · rw [ite_eq_left hsi, ite_eq_left hsi, show n - sh - (i - sh) = n - i by omega]
      · rw [ite_eq_right hsi, ite_eq_right hsi, Bool.false_and]
    rw [h2, xorRange_shift sh (fun j => tapCoeff prevL b j && f (n - sh - j)) K]
    symm; refine xorRange_trim _ (prevL + 1) K (by omega) (fun j hj1 _ => ?_)
    dsimp only [tapCoeff]; rw [ite_eq_right (by omega), ite_eq_right (by omega), Bool.false_and]
  rw [← hleft, hright]

private theorem bmStep_valid (f : Nat -> Bool) (N : Nat) (s : BMState) (hv : BMValid f N s) :
    BMValid f (N + 1) (bmStep f N s) := by
  obtain ⟨⟨hLN, hgen⟩, hmin, haux⟩ := hv
  dsimp only [bmStep]
  by_cases hd : lfsrDiscrepancy f s.L s.c N = true
  · rw [ite_eq_left hd]
    by_cases hL0 : s.L = 0
    · rw [ite_eq_left hL0]; dsimp only [BMValid]
      refine ⟨⟨Nat.le_refl _, fun _ h1 h2 => by omega⟩, fun L' c' hg' => ?_, Or.inr ?_⟩
      · have hj := massey_discrepancy_jump_lower_bound f hLN hgen hd hg'
        omega
      · refine ⟨by omega, Nat.le_refl 1, by omega, by omega, by omega, ?_, ?_⟩
        · rw [show N + 1 - 1 = N by omega]; rwa [hL0] at hgen
        · rw [show N + 1 - 1 = N by omega]; rwa [hL0] at hd
    · rw [ite_eq_right hL0]
      rcases haux with ⟨h0, _⟩ | ⟨hL1, hsh1, hshN, hprev_le, hsumL, hgen_b, hfail_b⟩
      · exact absurd h0 hL0
      · let c' := fun i => tapCoeff s.L s.c i ^^ (if s.shift ≤ i then tapCoeff s.prevL s.b (i - s.shift) else false)
        by_cases hjump : 2 * s.L ≤ N
        · rw [ite_eq_left hjump]; dsimp only [BMValid]
          have hgen_new : GeneratesPrefix f (N + 1 - s.L) c' (N + 1) := by
            intro n hn1 hn2
            rw [tap_shifted_disc f hsh1 (by omega : s.L ≤ N + 1 - s.L) (by omega : s.shift + s.prevL ≤ N + 1 - s.L)]
            by_cases hnN : n = N
            · rw [hnN, hd, hfail_b, Bool.xor_self]
            · rw [hgen n (by omega) (by omega), hgen_b (n - s.shift) (by omega) (by omega), Bool.xor_self]
          refine ⟨⟨by omega, hgen_new⟩, fun L'' c'' hg'' => ?_, Or.inr ⟨by omega, Nat.le_refl 1, by omega, by omega, by omega, ?_, ?_⟩⟩
          · have hj := massey_discrepancy_jump_lower_bound f hLN hgen hd hg''
            omega
          · rwa [show N + 1 - 1 = N by omega]
          · rwa [show N + 1 - 1 = N by omega]
        · rw [ite_eq_right hjump]; dsimp only [BMValid]
          have hgen_new : GeneratesPrefix f s.L c' (N + 1) := by
            intro n hn1 hn2
            rw [tap_shifted_disc f hsh1 (Nat.le_refl s.L) (by omega : s.shift + s.prevL ≤ s.L)]
            by_cases hnN : n = N
            · rw [hnN, hd, hfail_b, Bool.xor_self]
            · rw [hgen n hn1 (by omega), hgen_b (n - s.shift) (by omega) (by omega), Bool.xor_self]
          refine ⟨⟨by omega, hgen_new⟩, fun L'' c'' hg'' => hmin L'' c'' (fun n h1 h2 => hg'' n h1 (by omega)), Or.inr ?_⟩
          have hsub_eq : (N + 1) - (s.shift + 1) = N - s.shift := by omega
          refine ⟨hL1, by omega, by omega, by omega, by omega, ?_, ?_⟩
          · rwa [hsub_eq]
          · rwa [hsub_eq]
  · have hdf : lfsrDiscrepancy f s.L s.c N = false := by cases hfn : lfsrDiscrepancy f s.L s.c N <;> simp [hfn] at hd ⊢
    simp only [hdf, Bool.false_eq_true, ↓reduceIte]; dsimp only [BMValid]
    have hgen_new : GeneratesPrefix f s.L s.c (N + 1) := by
      intro n hn1 hn2
      by_cases hnN : n = N
      · rwa [hnN]
      · exact hgen n hn1 (by omega)
    refine ⟨⟨by omega, hgen_new⟩, fun L'' c'' hg'' => hmin L'' c'' (fun n h1 h2 => hg'' n h1 (by omega)), ?_⟩
    rcases haux with ⟨h0, hsh0⟩ | ⟨hL1, hsh1, hshN, hprev_le, hsumL, hgen_b, hfail_b⟩
    · exact Or.inl ⟨h0, by omega⟩
    · have hsub_eq : (N + 1) - (s.shift + 1) = N - s.shift := by omega
      refine Or.inr ⟨hL1, by omega, by omega, by omega, by omega, ?_, ?_⟩
      · rwa [hsub_eq]
      · rwa [hsub_eq]

private theorem bmRun_valid (f : Nat -> Bool) : forall N : Nat, BMValid f N (bmRun f N)
  | 0 => ⟨⟨Nat.le_refl 0, fun _ _ hn => by omega⟩, fun _ _ _ => Nat.zero_le _, Or.inl ⟨rfl, rfl⟩⟩
  | N + 1 => bmStep_valid f N (bmRun f N) (bmRun_valid f N)

/-- Exact correctness and stage-length minimality of the Berlekamp-Massey synthesizer `bmRun`
at every horizon `N` on any binary sequence `f`. -/
theorem berlekamp_massey_exact_minimality (f : Nat -> Bool) (N : Nat) :
    linComp f N ≤ N ∧
    GeneratesPrefix f (linComp f N) (bmRun f N).c N ∧
    (forall (L' : Nat) (c' : Nat -> Bool), GeneratesPrefix f L' c' N -> linComp f N ≤ L') ∧
    linComp f N ≤ linComp f (N + 1) := by
  obtain ⟨⟨hle, hgen⟩, hmin, _⟩ := bmRun_valid f N
  obtain ⟨⟨_, hgen1⟩, _, _⟩ := bmRun_valid f (N + 1)
  exact ⟨hle, hgen, hmin, hmin (linComp f (N + 1)) (bmRun f (N + 1)).c (fun n h1 h2 => hgen1 n h1 (by omega))⟩

/-! ### 4. Bounded vs Unbounded Linear Complexity & `Problem1` Equivalence -/

private theorem bounded_mono_stabilizes {g : Nat -> Nat} {B : Nat}
    (hmono : forall n : Nat, g n ≤ g (n + 1)) (hbnd : forall n : Nat, g n ≤ B) :
    exists M0 : Nat, forall n : Nat, M0 ≤ n -> g n = g M0 := by
  have haux : forall (slack n0 : Nat), B - g n0 ≤ slack -> exists M0 : Nat, forall n : Nat, M0 ≤ n -> g n = g M0 := by
    intro slack; induction slack with
    | zero =>
      intro n0 hsl; refine ⟨n0, fun n hn => ?_⟩
      have hge : g n0 ≤ g n := by
        clear hsl; induction hn with
        | refl => exact Nat.le_refl _
        | step _ ih => exact Nat.le_trans ih (hmono _)
      have hle := hbnd n; omega
    | succ s ih =>
      intro n0 hsl
      by_cases hall : forall n : Nat, n0 ≤ n -> g n = g n0
      · exact ⟨n0, hall⟩
      · have hex : exists n1 : Nat, n0 ≤ n1 ∧ g n1 ≠ g n0 := by
          refine Classical.byContradiction fun hno => hall (fun n hn => Classical.byContradiction fun hne => hno ⟨n, hn, hne⟩)
        obtain ⟨n1, hn01, hne⟩ := hex
        have hge : g n0 ≤ g n1 := by
          clear hsl hne; induction hn01 with
          | refl => exact Nat.le_refl _
          | step _ ihle => exact Nat.le_trans ihle (hmono _)
        have hlt : g n0 < g n1 := by omega
        exact ih n1 (by omega)
  exact haux B 0 (by omega)

/-- Bounded linear complexity iff `EventuallyPeriodic` (in fact zero-transient LFSR generation
from `T = 0`), establishing `Problem1` iff `linComp center N` is unbounded, plus positive
linear complexity growth on every spatial column of Rule 30. -/
theorem unbounded_linear_complexity_iff_problem1 :
    (forall f : Nat -> Bool,
      (exists B : Nat, forall N : Nat, linComp f N ≤ B) ↔ EventuallyPeriodic f) ∧
    (Problem1 ↔ forall B : Nat, exists N : Nat, B < linComp center N) ∧
    (forall i : Int, exists N : Nat, 2 ≤ linComp (fun t => cell t i) N) := by
  have h_ep_iff : forall f : Nat -> Bool,
      (exists B : Nat, forall N : Nat, linComp f N ≤ B) ↔ EventuallyPeriodic f := by
    intro f; constructor
    · rintro ⟨B, hbnd⟩
      obtain ⟨N_stab, hstab⟩ := bounded_mono_stabilizes (fun n => (berlekamp_massey_exact_minimality f n).2.2.2) hbnd
      let L_star := linComp f N_stab
      let M0 := N_stab + 2 * L_star
      have hL_M0 : linComp f M0 = L_star := hstab M0 (by omega)
      let c_star := (bmRun f M0).c
      have hno_disc : forall k : Nat, (bmRun f (M0 + k)).L = L_star ∧ (bmRun f (M0 + k)).c = c_star := by
        intro k; induction k with
        | zero => exact ⟨hL_M0, rfl⟩
        | succ r ih =>
          rw [show M0 + (r + 1) = (M0 + r) + 1 by omega]
          have hL_next : linComp f ((M0 + r) + 1) = L_star := hstab ((M0 + r) + 1) (by omega)
          dsimp only [linComp] at hL_next; dsimp only [bmRun]
          by_cases hd : lfsrDiscrepancy f (bmRun f (M0 + r)).L (bmRun f (M0 + r)).c (M0 + r) = true
          · exfalso
            obtain ⟨⟨hLN, hgen⟩, _, _⟩ := bmRun_valid f (M0 + r)
            obtain ⟨⟨_, hgen1⟩, _, _⟩ := bmRun_valid f ((M0 + r) + 1)
            have hj := massey_discrepancy_jump_lower_bound f hLN hgen hd hgen1
            rw [ih.1, hL_next] at hj; omega
          · have hdf : lfsrDiscrepancy f (bmRun f (M0 + r)).L (bmRun f (M0 + r)).c (M0 + r) = false := by
              cases hfn : lfsrDiscrepancy f (bmRun f (M0 + r)).L (bmRun f (M0 + r)).c (M0 + r) <;> simp [hfn] at hd ⊢
            dsimp only [bmStep]; simp only [hdf, Bool.false_eq_true, ↓reduceIte]; exact ih
      have hgen_all : GeneratesFrom f M0 L_star c_star := by
        intro n hn
        let k := n + 1 - M0
        have hk_eq : M0 + k = n + 1 := by omega
        obtain ⟨hLk, hck⟩ := hno_disc k
        obtain ⟨⟨_, hgenk⟩, _, _⟩ := bmRun_valid f (M0 + k)
        rw [hLk, hck, hk_eq] at hgenk
        exact hgenk n (by omega) (by omega)
      exact (lfsr_generates_iff_eventuallyPeriodic_and_problem1.1 f).mp ⟨M0, L_star, c_star, hgen_all⟩
    · intro hep
      obtain ⟨T, L, c, hgen⟩ := (lfsr_generates_iff_eventuallyPeriodic_and_problem1.1 f).mpr hep
      let c0 : Nat -> Bool := fun i => if i ≤ L then c i else false
      refine ⟨T + L, fun N => ?_⟩
      have hpref : GeneratesPrefix f (T + L) c0 N := by
        intro n hn1 _
        have htrim : lfsrDiscrepancy f (T + L) c0 n = lfsrDiscrepancy f L c n := by
          dsimp only [lfsrDiscrepancy]; symm
          have hc_eq : xorRange (L + 1) (fun i => tapCoeff L c i && f (n - i)) =
              xorRange (L + 1) (fun i => tapCoeff (T + L) c0 i && f (n - i)) := by
            apply xorRange_congr; intro i hi; dsimp only [tapCoeff, c0]
            by_cases hi0 : i = 0
            · rw [ite_eq_left hi0, ite_eq_left hi0]
            · rw [ite_eq_right hi0, ite_eq_right hi0, ite_eq_left (by omega), ite_eq_left (by omega)]
          rw [hc_eq]; refine xorRange_trim _ (L + 1) (T + L + 1) (by omega) (fun i hi1 _ => ?_)
          dsimp only [tapCoeff, c0]
          rw [ite_eq_right (by omega : i ≠ 0)]
          by_cases hiTL : i ≤ T + L
          · rw [ite_eq_left hiTL, ite_eq_right (by omega : ¬ i ≤ L), Bool.false_and]
          · rw [ite_eq_right hiTL, Bool.false_and]
        rw [htrim]; exact hgen n hn1
      exact (berlekamp_massey_exact_minimality f N).2.2.1 (T + L) c0 hpref

  refine ⟨h_ep_iff, ?_, fun i => ?_⟩
  · dsimp only [Problem1]; rw [← h_ep_iff center]
    constructor
    · intro hnb B; refine Classical.byContradiction fun hle => hnb ⟨B, fun N => Classical.byContradiction fun hgt => hle ⟨N, by omega⟩⟩
    · rintro hunb ⟨B, hb⟩; obtain ⟨N, hgt⟩ := hunb B; have := hb N; omega
  · refine Classical.byContradiction fun hle1 => ?_
    have hbnd1 : forall N : Nat, linComp (fun t => cell t i) N ≤ 1 := fun N => by
      refine Classical.byContradiction fun hgt => hle1 ⟨N, by omega⟩
    obtain ⟨N_s, hstab⟩ := bounded_mono_stabilizes (fun n => (berlekamp_massey_exact_minimality (fun t => cell t i) n).2.2.2) hbnd1
    let Ls := linComp (fun t => cell t i) N_s
    let M0 := N_s + 2 * Ls
    have hL_M0 : linComp (fun t => cell t i) M0 = Ls := hstab M0 (by omega)
    have hLs_le : Ls ≤ 1 := hbnd1 N_s
    let cs := (bmRun (fun t => cell t i) M0).c
    have hno_disc : forall k : Nat, (bmRun (fun t => cell t i) (M0 + k)).L = Ls ∧ (bmRun (fun t => cell t i) (M0 + k)).c = cs := by
      intro k; induction k with
      | zero => exact ⟨hL_M0, rfl⟩
      | succ r ih =>
        rw [show M0 + (r + 1) = (M0 + r) + 1 by omega]
        have hL_next : linComp (fun t => cell t i) ((M0 + r) + 1) = Ls := hstab ((M0 + r) + 1) (by omega)
        dsimp only [linComp] at hL_next; dsimp only [bmRun]
        by_cases hd : lfsrDiscrepancy (fun t => cell t i) (bmRun (fun t => cell t i) (M0 + r)).L (bmRun (fun t => cell t i) (M0 + r)).c (M0 + r) = true
        · exfalso
          obtain ⟨⟨hLN, hgen⟩, _, _⟩ := bmRun_valid (fun t => cell t i) (M0 + r)
          obtain ⟨⟨_, hgen1⟩, _, _⟩ := bmRun_valid (fun t => cell t i) ((M0 + r) + 1)
          have hj := massey_discrepancy_jump_lower_bound (fun t => cell t i) hLN hgen hd hgen1
          rw [ih.1, hL_next] at hj; omega
        · have hdf : lfsrDiscrepancy (fun t => cell t i) (bmRun (fun t => cell t i) (M0 + r)).L (bmRun (fun t => cell t i) (M0 + r)).c (M0 + r) = false := by
            cases hfn : lfsrDiscrepancy (fun t => cell t i) (bmRun (fun t => cell t i) (M0 + r)).L (bmRun (fun t => cell t i) (M0 + r)).c (M0 + r) <;> simp [hfn] at hd ⊢
          dsimp only [bmStep]; simp only [hdf, Bool.false_eq_true, ↓reduceIte]; exact ih
    have hgen_col : GeneratesFrom (fun t => cell t i) M0 Ls cs := by
      intro n hn
      let k := n + 1 - M0
      have hk_eq : M0 + k = n + 1 := by omega
      obtain ⟨hLk, hck⟩ := hno_disc k
      obtain ⟨⟨_, hgenk⟩, _, _⟩ := bmRun_valid (fun t => cell t i) (M0 + k)
      rw [hLk, hck, hk_eq] at hgenk; exact hgenk n (by omega) (by omega)
    rcases (by omega : Ls = 0 ∨ Ls = 1) with h0 | h1
    · rw [h0] at hgen_col
      refine no_column_eventually_constant i ⟨M0, false, fun t ht => ?_⟩
      have hd := hgen_col t (by omega); rw [lfsrDiscrepancy_eq_split] at hd; dsimp only [xorRange] at hd
      rwa [Bool.xor_false] at hd
    · rw [h1] at hgen_col
      cases hc1 : cs 1
      · refine no_column_eventually_constant i ⟨M0 + 1, false, fun t ht => ?_⟩
        have hd := hgen_col t (by omega); rw [lfsrDiscrepancy_eq_split] at hd
        dsimp only [xorRange] at hd; rw [hc1] at hd; simpa using hd
      · have hconst : forall k : Nat, cell (M0 + k) i = cell M0 i := by
          intro k; induction k with
          | zero => rfl
          | succ m ihm =>
            have hd := hgen_col (M0 + m + 1) (by omega); rw [lfsrDiscrepancy_eq_split] at hd
            dsimp only [xorRange] at hd; rw [hc1, Bool.false_xor, Bool.true_and, show M0 + m + 1 - 1 = M0 + m by omega, ihm] at hd
            revert hd; cases cell (M0 + (m + 1)) i <;> cases cell M0 i <;> decide
        refine no_column_eventually_constant i ⟨M0, cell M0 i, fun t ht => ?_⟩
        have hs := hconst (t - M0); rwa [show M0 + (t - M0) = t by omega] at hs

/-! ### 5. Gustavson's Exact Step Law & Bitwise-Complement Stability (`<= 1`) -/

private theorem linComp_not_le_succ (f : Nat -> Bool) (N : Nat) :
    linComp (fun t => !f t) N ≤ linComp f N + 1 := by
  let L := linComp f N
  let c := (bmRun f N).c
  have hgen := (berlekamp_massey_exact_minimality f N).2.1
  let cDiff := fun i => tapCoeff L c i ^^ tapCoeff L c (i - 1)
  have hpref : GeneratesPrefix (fun t => !f t) (L + 1) cDiff N := by
    intro n hn1 hn2
    have hnot_disc : forall m : Nat, lfsrDiscrepancy (fun t => !f t) L c m =
        (lfsrDiscrepancy f L c m ^^ xorRange (L + 1) (tapCoeff L c)) := by
      intro m; dsimp only [lfsrDiscrepancy]; rw [← xorRange_xor]
      apply xorRange_congr; intro i _; exact band_not_right _ _
    have hdiff_disc : lfsrDiscrepancy (fun t => !f t) (L + 1) cDiff n =
        (lfsrDiscrepancy (fun t => !f t) L c n ^^ lfsrDiscrepancy (fun t => !f t) L c (n - 1)) := by
      have hsh := tap_shifted_disc (fun t => !f t) (L := L) (L_new := L + 1) (prevL := L) (sh := 1) (n := n) (c := c) (b := c)
        (Nat.le_refl 1) (by omega) (by omega)
      dsimp only at hsh
      have heq_c : lfsrDiscrepancy (fun t => !f t) (L + 1) cDiff n =
          lfsrDiscrepancy (fun t => !f t) (L + 1) (fun i => tapCoeff L c i ^^ (if 1 ≤ i then tapCoeff L c (i - 1) else false)) n := by
        dsimp only [lfsrDiscrepancy]; apply xorRange_congr; intro i hi
        by_cases hi0 : i = 0
        · rw [hi0]; rfl
        · have hc1 : tapCoeff (L + 1) cDiff i = (tapCoeff L c i ^^ tapCoeff L c (i - 1)) := by
            dsimp only [tapCoeff]; rw [ite_eq_right hi0, ite_eq_left (by omega : i ≤ L + 1)]; rfl
          have hc2 : tapCoeff (L + 1) (fun j => tapCoeff L c j ^^ (if 1 ≤ j then tapCoeff L c (j - 1) else false)) i =
              (tapCoeff L c i ^^ tapCoeff L c (i - 1)) := by
            dsimp only [tapCoeff]; rw [ite_eq_right hi0, ite_eq_left (by omega : i ≤ L + 1), ite_eq_left (by omega : 1 ≤ i)]
          rw [hc1, hc2]
      rw [heq_c, hsh]
    rw [hdiff_disc, hnot_disc n, hnot_disc (n - 1), hgen n (by omega) hn2, hgen (n - 1) (by omega) (by omega)]
    rw [bxor_four, Bool.xor_self, Bool.xor_self]; rfl
  exact (berlekamp_massey_exact_minimality (fun t => !f t) N).2.2.1 (L + 1) cDiff hpref

/-- Gustavson's exact Berlekamp-Massey step recurrence, exact jump-sum conservation
`linComp f (N + 1) + linComp f N = N + 1` at every strict jump, and universal `±1`
bitwise-complement stability `|linComp (!f) N - linComp f N| <= 1`. -/
theorem gustavson_jump_sum_and_complement_stability (f : Nat -> Bool) (N : Nat) :
    (linComp f (N + 1) =
      if lfsrDiscrepancy f (linComp f N) (bmRun f N).c N then
        max (linComp f N) (N + 1 - linComp f N)
      else linComp f N) ∧
    (linComp f (N + 1) ≠ linComp f N -> linComp f (N + 1) + linComp f N = N + 1) ∧
    (((linComp (fun t => !f t) N : Int) - (linComp f N : Int)).natAbs ≤ 1) := by
  have hstep : linComp f (N + 1) =
      if lfsrDiscrepancy f (linComp f N) (bmRun f N).c N then
        max (linComp f N) (N + 1 - linComp f N)
      else linComp f N := by
    rw [show linComp f (N + 1) = (bmStep f N (bmRun f N)).L from rfl,
        show linComp f N = (bmRun f N).L from rfl, Nat.max_def]
    dsimp only [bmStep]
    by_cases hd : lfsrDiscrepancy f (bmRun f N).L (bmRun f N).c N = true
    · rw [ite_eq_left hd, ite_eq_left hd]
      by_cases hL0 : (bmRun f N).L = 0
      · rw [ite_eq_left hL0, hL0]; simp
      · rw [ite_eq_right hL0]
        by_cases hj : 2 * (bmRun f N).L ≤ N
        · rw [ite_eq_left hj, ite_eq_left (by omega : (bmRun f N).L ≤ N + 1 - (bmRun f N).L)]
        · rw [ite_eq_right hj]; dsimp only; by_cases hle2 : (bmRun f N).L ≤ N + 1 - (bmRun f N).L <;> simp [hle2] <;> omega
    · have hdf : lfsrDiscrepancy f (bmRun f N).L (bmRun f N).c N = false := by
        cases hfn : lfsrDiscrepancy f (bmRun f N).L (bmRun f N).c N <;> simp [hfn] at hd ⊢
      simp [hdf]
  refine ⟨hstep, fun hne => ?_, ?_⟩
  · rw [hstep] at hne ⊢; simp only [Nat.max_def] at hne ⊢
    by_cases hd : lfsrDiscrepancy f (linComp f N) (bmRun f N).c N = true
    · rw [ite_eq_left hd] at hne ⊢
      by_cases hle : linComp f N ≤ N + 1 - linComp f N
      · rw [ite_eq_left hle]; omega
      · rw [ite_eq_right hle] at hne; exact absurd rfl hne
    · rw [ite_eq_right hd] at hne; exact absurd rfl hne
  · have h1 := linComp_not_le_succ f N
    have h2 := linComp_not_le_succ (fun t => !f t) N
    have hid : (fun t => !(!f t)) = f := by funext t; cases f t <;> rfl
    rw [hid] at h2; omega

end Ruliology.CellularAutomata.Rule30BerlekampMassey
