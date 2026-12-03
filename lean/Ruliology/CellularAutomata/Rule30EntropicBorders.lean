module

public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30CenterRuns
public import Ruliology.CellularAutomata.Rule30SurvivalBridge
public import Ruliology.CellularAutomata.Rule30P2Bridge

/-!
# Entropic borders of Rule 30: lightcone preimages, firewall conservation, Problem 2 duality, and cyclic Garden of Eden

This module characterizes all four spacetime borders of Rule 30 and links the eastern center-firewall
branching stream directly to `blackCount` and `Problem2`:

- `uniform_four_pow_lightcone_preimages`: constructive `T`-step left-retrodiction bijection `invConePrefix`
  proving every length-`w` word has exact preimage multiplicity `4 ^ T` inside `{0, 1}^(w + 2 * T)`.
- `westward_cone_unique_of_two_column_border`: explicit westward reconstruction of `evol x t (-d)` from
  `(col (-1), col 0)` and equivalence with agreement across the western triangle `t + d <= T + 1`.
- `eastern_firewall_fiber_and_sum_conservation`: exact `2 ^ countBlackAt` vs `0` eastern fiber dichotomy,
  `westFiber * eastFiber = 2 ^ T` partition on every center trajectory, fixed-driver `2 ^ T` sum conservation,
  and `2 * 3 ^ T` admissible pair count.
- `single_seed_eastern_fiber_and_problem2_iff`: `2 ^ blackCount T` cardinality (at least `T + 1` for `T >= 1`)
  of eastern boundary words leaving the entire nonpositive half-space `(-infty .. 0]` unchanged over `[0 .. T]`,
  and equivalence of `Problem2` with `DensityHalf eastFirewallBit`.
- `cyclic_ring_collision_and_garden_of_eden`: all-white/all-black collision and Garden-of-Eden existence
  on the `N`-cell periodic Rule 30 ring for every `N >= 1`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EntropicBorders
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30Realization
open Ruliology.CellularAutomata.Rule30CenterRuns
open Ruliology.CellularAutomata.Rule30SurvivalBridge
/-! ### 0. Finite Boolean Word Enumeration & Constructive Subset Pigeonhole -/

def allBoolWords : Nat -> List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBoolWords n).map (false :: ·) ++ (allBoolWords n).map (true :: ·)

def sumNat : List Nat -> Nat
  | [] => 0
  | x :: xs => x + sumNat xs

private def NoDup {α : Type} : List α -> Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

theorem allBoolWords_length : forall n : Nat, (allBoolWords n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [allBoolWords, List.length_append, List.length_map, allBoolWords_length n, Nat.pow_succ]
    omega

theorem mem_allBoolWords : forall (n : Nat) (w : List Bool), w ∈ allBoolWords n ↔ w.length = n
  | 0, [] => by simp [allBoolWords]
  | 0, _ :: _ => by simp [allBoolWords]
  | n + 1, [] => by simp [allBoolWords]
  | n + 1, b :: ws => by
    cases b <;> simp [allBoolWords, mem_allBoolWords n ws]

private theorem noDup_append {α : Type} : forall {xs ys : List α},
    NoDup xs -> NoDup ys -> (forall z, z ∈ xs -> z ∉ ys) -> NoDup (xs ++ ys)
  | [], _, _, hy, _ => hy
  | x :: xs, ys, ⟨hx, hxs⟩, hy, hdisj => by
    refine ⟨?_, noDup_append hxs hy (fun z hz => hdisj z (List.mem_cons_of_mem x hz))⟩
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hx h1
    · exact hdisj x List.mem_cons_self h2

private theorem noDup_map_cons (b : Bool) : forall {xs : List (List Bool)},
    NoDup xs -> NoDup (xs.map (b :: ·))
  | [], _ => trivial
  | x :: xs, ⟨hx, hxs⟩ => by
    refine ⟨?_, noDup_map_cons b hxs⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨w, hw, heq⟩
    injection heq with _ hwx
    subst hwx
    exact hx hw

private theorem noDup_allBoolWords : forall n : Nat, NoDup (allBoolWords n)
  | 0 => ⟨(by intro h; nomatch h), trivial⟩
  | n + 1 => by
    dsimp only [allBoolWords]
    refine noDup_append (noDup_map_cons false (noDup_allBoolWords n))
      (noDup_map_cons true (noDup_allBoolWords n)) ?_
    intro z hz1 hz2
    rcases List.mem_map.mp hz1 with ⟨w1, _, rfl⟩
    rcases List.mem_map.mp hz2 with ⟨w2, _, h2⟩
    nomatch h2

private theorem filter_neq_length_lt {α : Type} [DecidableEq α] :
    forall (xs : List α) (a : α), a ∈ xs ->
      (xs.filter (fun z => !(decide (z = a)))).length + 1 ≤ xs.length
  | [], _, h => nomatch h
  | x :: xs, a, h => by
    by_cases hxa : x = a
    · subst hxa
      simp only [List.filter, decide_true, Bool.not_true]
      have hle : (xs.filter (fun z => !decide (z = x))).length ≤ xs.length := List.length_filter_le _ _
      dsimp only [List.length]; omega
    · simp only [List.filter, decide_eq_false hxa, Bool.not_false]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact absurd rfl hxa
      · have ih := filter_neq_length_lt xs a hmem
        dsimp only [List.length] at ih ⊢; omega

private theorem noDup_subset_length_le {α : Type} [DecidableEq α] :
    forall (us vs : List α), NoDup us -> (forall u, u ∈ us -> u ∈ vs) -> us.length ≤ vs.length
  | [], _, _, _ => Nat.zero_le _
  | a :: us, vs, ⟨hna, hnd⟩, hsub => by
    have ha : a ∈ vs := hsub a List.mem_cons_self
    have hsub' : forall u, u ∈ us -> u ∈ vs.filter (fun z => !decide (z = a)) := by
      intro u hu
      have huv : u ∈ vs := hsub u (List.mem_cons_of_mem a hu)
      have hne : u ≠ a := fun heq => hna (heq ▸ hu)
      exact List.mem_filter.mpr ⟨huv, by simp [hne]⟩
    have ih := noDup_subset_length_le us (vs.filter (fun z => !decide (z = a))) hnd hsub'
    have hlt := filter_neq_length_lt vs a ha
    dsimp only [List.length]; omega

private theorem pigeonhole_of_collision {α : Type} [DecidableEq α]
    (dom : List α) (f : α -> α) (hnd : NoDup dom)
    {x1 x2 : α} (hx1 : x1 ∈ dom) (hx2 : x2 ∈ dom) (hne : x1 ≠ x2) (hcol : f x1 = f x2) :
    exists y, y ∈ dom ∧ forall x, x ∈ dom -> f x ≠ y := by
  refine Classical.byContradiction fun hno => ?_
  have hsurj : forall y, y ∈ dom -> exists x, x ∈ dom ∧ f x = y := by
    intro y hy
    refine Classical.byContradiction fun hny => hno ⟨y, hy, fun x hx hfx => hny ⟨x, hx, hfx⟩⟩
  let dom' := dom.filter (fun z => !decide (z = x1))
  have hsub : forall y, y ∈ dom -> y ∈ dom'.map f := by
    intro y hy
    obtain ⟨x, hx, hfx⟩ := hsurj y hy
    by_cases hxx1 : x = x1
    · subst hxx1
      refine List.mem_map.mpr ⟨x2, List.mem_filter.mpr ⟨hx2, ?_⟩, hcol.symm.trans hfx⟩
      simp [hne.symm]
    · refine List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, ?_⟩, hfx⟩
      simp [hxx1]
  have hle1 : dom.length ≤ (dom'.map f).length := noDup_subset_length_le dom (dom'.map f) hnd hsub
  rw [List.length_map] at hle1
  have hlt1 : dom'.length + 1 ≤ dom.length := filter_neq_length_lt dom x1 hx1
  omega

private theorem sumNat_append : forall xs ys : List Nat, sumNat (xs ++ ys) = sumNat xs + sumNat ys
  | [], _ => by simp [sumNat]
  | x :: xs, ys => by simp only [List.cons_append, sumNat, sumNat_append xs ys]; omega

private theorem sumNat_add_map {α : Type} (f g : α -> Nat) :
    forall xs : List α, sumNat (xs.map f) + sumNat (xs.map g) = sumNat (xs.map (fun x => f x + g x))
  | [] => rfl
  | x :: xs => by simp only [List.map, sumNat, ← sumNat_add_map f g xs]; omega

private theorem sumNat_const {α : Type} (c : Nat) :
    forall xs : List α, sumNat (xs.map (fun _ => c)) = c * xs.length
  | [] => by simp [sumNat]
  | _ :: xs => by simp only [List.map, List.length, sumNat, sumNat_const c xs, Nat.mul_succ]; omega

private theorem sumNat_mul_left {α : Type} (c : Nat) (f : α -> Nat) :
    forall xs : List α, sumNat (xs.map (fun x => c * f x)) = c * sumNat (xs.map f)
  | [] => by simp [sumNat]
  | x :: xs => by simp only [List.map, sumNat, sumNat_mul_left c f xs, Nat.mul_add]

private theorem sumNat_indicator {α : Type} (P : α -> Bool) :
    forall xs : List α, sumNat (xs.map (fun x => if P x then 1 else 0)) = (xs.filter P).length
  | [] => rfl
  | x :: xs => by
    cases hP : P x <;> simp [List.map, sumNat, List.filter, hP, sumNat_indicator P xs] <;> omega

private theorem filter_allBoolWords_split : forall (w m : Nat) (P : List Bool -> Bool),
    ((allBoolWords (w + m)).filter P).length =
      sumNat ((allBoolWords m).map (fun sfx => ((allBoolWords w).filter (fun pfx => P (pfx ++ sfx))).length))
  | 0, m, P => by
    rw [Nat.zero_add]
    have h0 : forall sfx : List Bool,
        ((allBoolWords 0).filter (fun pfx => P (pfx ++ sfx))).length = (if P sfx then 1 else 0) := by
      intro sfx; dsimp only [allBoolWords, List.filter, List.nil_append]; cases P sfx <;> rfl
    have hmap : (allBoolWords m).map (fun sfx => ((allBoolWords 0).filter (fun pfx => P (pfx ++ sfx))).length) =
        (allBoolWords m).map (fun sfx => if P sfx then 1 else 0) := List.map_congr_left (fun s _ => h0 s)
    rw [hmap, sumNat_indicator]
  | w + 1, m, P => by
    rw [Nat.succ_add]; dsimp only [allBoolWords]
    rw [List.filter_append, List.length_append, List.filter_map, List.filter_map, List.length_map, List.length_map]
    have ihF := filter_allBoolWords_split w m (fun xs => P (false :: xs))
    have ihT := filter_allBoolWords_split w m (fun xs => P (true :: xs))
    change ((allBoolWords (w + m)).filter (fun xs => P (false :: xs))).length +
      ((allBoolWords (w + m)).filter (fun xs => P (true :: xs))).length = _
    rw [ihF, ihT, sumNat_add_map]
    congr 1; apply List.map_congr_left; intro sfx _
    rw [List.filter_append, List.length_append, List.filter_map, List.filter_map, List.length_map, List.length_map]
    rfl

private theorem filter_unique_on_noDup {α : Type} [DecidableEq α] (P : α -> Bool) :
    forall {xs : List α} {a : α}, NoDup xs -> a ∈ xs -> (forall x, x ∈ xs -> (P x = true ↔ x = a)) ->
      (xs.filter P).length = 1
  | [], _, _, ha, _ => nomatch ha
  | x :: xs, a, ⟨hnx, hnd⟩, ha, hiff => by
    dsimp only [List.filter]
    rcases List.mem_cons.mp ha with heq | hmem
    · subst heq
      have hPx : P a = true := (hiff a List.mem_cons_self).mpr rfl
      rw [hPx]; dsimp only [List.length]
      have hzero : xs.filter P = [] := by
        rw [List.filter_eq_nil_iff]; intro z hz hpz
        have hza : z = a := (hiff z (List.mem_cons_of_mem a hz)).mp hpz
        exact hnx (hza ▸ hz)
      rw [hzero]; rfl
    · have hne : x ≠ a := fun heq => hnx (heq ▸ hmem)
      have hPx : P x = false := Bool.eq_false_iff.mpr fun hpt => hne ((hiff x List.mem_cons_self).mp hpt)
      rw [hPx]
      exact filter_unique_on_noDup P hnd hmem (fun z hz => hiff z (List.mem_cons_of_mem x hz))

private theorem two_pow_two_mul : forall T : Nat, 2 ^ (2 * T) = 4 ^ T
  | 0 => rfl
  | T + 1 => by
    rw [show 2 * (T + 1) = 2 * T + 2 by omega, Nat.pow_add, two_pow_two_mul T, Nat.pow_succ]
    rfl

/-! ### 1. Top-to-Bottom Lightcone Border: Left-Retrodiction Bijection & Uniform `4 ^ T` Preimages -/

def coneShrink : List Bool -> List Bool
  | a :: b :: c :: rest => rule30 a b c :: coneShrink (b :: c :: rest)
  | _ => []

def coneIter : Nat -> List Bool -> List Bool
  | 0, xs => xs
  | T + 1, xs => coneIter T (coneShrink xs)

def retrodictStep : List Bool -> Bool -> Bool -> List Bool
  | [], r0, r1 => [r0, r1]
  | y :: ys, r0, r1 =>
    match retrodictStep ys r0 r1 with
    | b :: c :: rest => (y ^^ (b || c)) :: b :: c :: rest
    | other => other

def invConePrefix : Nat -> List Bool -> List Bool -> List Bool
  | 0, _, out => out
  | T + 1, s0 :: s1 :: sRest, out =>
    let pfx' := invConePrefix T (coneShrink (s0 :: s1 :: sRest)) out
    (retrodictStep pfx' s0 s1).take out.length
  | _ + 1, _, out => out

private theorem coneShrink_length : forall xs : List Bool, (coneShrink xs).length = xs.length - 2
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest => by
    simp only [coneShrink, List.length, coneShrink_length (b :: c :: rest)]; omega

private theorem coneShrink_append_two : forall (pfx sfx : List Bool) (s0 s1 : Bool),
    coneShrink (pfx ++ s0 :: s1 :: sfx) =
      (coneShrink (pfx ++ [s0, s1])) ++ coneShrink (s0 :: s1 :: sfx)
  | [], sfx, s0, s1 => rfl
  | [a], sfx, s0, s1 => rfl
  | [a, b], sfx, s0, s1 => rfl
  | a :: b :: c :: rest, sfx, s0, s1 => by
    simpa only [List.cons_append, coneShrink] using
      congrArg (rule30 a b c :: ·) (coneShrink_append_two (b :: c :: rest) sfx s0 s1)

private theorem retrodictStep_shape : forall (ys : List Bool) (r0 r1 : Bool),
    exists pfx : List Bool, pfx.length = ys.length ∧ retrodictStep ys r0 r1 = pfx ++ [r0, r1]
  | [], r0, r1 => ⟨[], rfl, rfl⟩
  | y :: ys, r0, r1 => by
    obtain ⟨pfx, hlen, heq⟩ := retrodictStep_shape ys r0 r1
    dsimp only [retrodictStep]; rw [heq]
    cases pfx with
    | nil =>
      dsimp only [List.nil_append]
      exact ⟨[y ^^ (r0 || r1)], by simp [← hlen], rfl⟩
    | cons b pfx' =>
      cases pfx' with
      | nil =>
        dsimp only [List.cons_append, List.nil_append]
        exact ⟨[y ^^ (b || r0), b], by simp [← hlen], rfl⟩
      | cons c rest =>
        dsimp only [List.cons_append]
        exact ⟨(y ^^ (b || c)) :: b :: c :: rest, by simp [← hlen], rfl⟩

private theorem coneShrink_retrodictStep : forall (ys : List Bool) (r0 r1 : Bool),
    coneShrink (retrodictStep ys r0 r1) = ys
  | [], r0, r1 => rfl
  | y :: ys, r0, r1 => by
    obtain ⟨pfx, _, heq⟩ := retrodictStep_shape ys r0 r1
    have ih := coneShrink_retrodictStep ys r0 r1
    dsimp only [retrodictStep]; rw [heq] at ih ⊢
    cases pfx with
    | nil =>
      dsimp only [List.nil_append, coneShrink] at ih ⊢
      rw [(retrodict_left_involution y r0 r1).2, ih]
    | cons b pfx' =>
      cases pfx' with
      | nil =>
        dsimp only [List.cons_append, List.nil_append, coneShrink] at ih ⊢
        rw [(retrodict_left_involution y b r0).2, ih]
      | cons c rest =>
        dsimp only [List.cons_append, coneShrink] at ih ⊢
        rw [(retrodict_left_involution y b c).2, ih]

private theorem retrodictStep_coneShrink : forall (pfx : List Bool) (r0 r1 : Bool),
    retrodictStep (coneShrink (pfx ++ [r0, r1])) r0 r1 = pfx ++ [r0, r1]
  | [], r0, r1 => rfl
  | [a], r0, r1 => by
    dsimp only [List.cons_append, List.nil_append, coneShrink, retrodictStep]
    rw [(retrodict_left_involution a r0 r1).1]
  | [a, b], r0, r1 => by
    dsimp only [List.cons_append, List.nil_append, coneShrink, retrodictStep]
    rw [(retrodict_left_involution b r0 r1).1, (retrodict_left_involution a b r0).1]
  | a :: b :: c :: rest, r0, r1 => by
    have ih := retrodictStep_coneShrink (b :: c :: rest) r0 r1
    dsimp only [List.cons_append, coneShrink, retrodictStep] at ih ⊢
    rw [ih]; dsimp only; rw [(retrodict_left_involution a b c).1]

private theorem take_append_of_eq_len {α : Type} : forall (xs ys : List α),
    (xs ++ ys).take xs.length = xs
  | [], _ => rfl
  | x :: xs, ys => by simp [take_append_of_eq_len xs ys]

private theorem invConePrefix_spec : forall (T : Nat) (sfx out : List Bool),
    sfx.length = 2 * T ->
      (invConePrefix T sfx out).length = out.length ∧
      coneIter T (invConePrefix T sfx out ++ sfx) = out ∧
      forall pfx : List Bool, pfx.length = out.length -> coneIter T (pfx ++ sfx) = out ->
        pfx = invConePrefix T sfx out
  | 0, sfx, out, hsfx => by
    cases sfx with
    | nil =>
      refine ⟨rfl, ?_, fun pfx _ h => ?_⟩
      · simp [invConePrefix, coneIter]
      · simpa [invConePrefix, coneIter] using h
    | cons _ _ => simp at hsfx
  | T + 1, sfx, out, hsfx => by
    rcases sfx with _ | ⟨s0, _ | ⟨s1, sRest⟩⟩
    · simp at hsfx
    · simp at hsfx; omega
    · have hs' : (coneShrink (s0 :: s1 :: sRest)).length = 2 * T := by
        rw [coneShrink_length]; simp at hsfx ⊢; omega
      obtain ⟨hlen', hright', hleft'⟩ := invConePrefix_spec T (coneShrink (s0 :: s1 :: sRest)) out hs'
      let pfx' := invConePrefix T (coneShrink (s0 :: s1 :: sRest)) out
      obtain ⟨q, hqlen, hqeq⟩ := retrodictStep_shape pfx' s0 s1
      have htake_q : (retrodictStep pfx' s0 s1).take out.length = q := by
        rw [hqeq, ← hlen', ← hqlen, take_append_of_eq_len]
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [invConePrefix]; rw [htake_q, hqlen, hlen']
      · dsimp only [invConePrefix, coneIter]
        rw [htake_q, coneShrink_append_two q sRest s0 s1, ← hqeq, coneShrink_retrodictStep]
        exact hright'
      · intro pfx hpfx hc
        dsimp only [coneIter] at hc
        rw [coneShrink_append_two pfx sRest s0 s1] at hc
        have hcs_len : (coneShrink (pfx ++ [s0, s1])).length = out.length := by
          rw [coneShrink_length, List.length_append]; simp [hpfx]
        have hcs_eq : coneShrink (pfx ++ [s0, s1]) = pfx' := hleft' _ hcs_len hc
        dsimp only [invConePrefix]
        change pfx = (retrodictStep pfx' s0 s1).take out.length
        rw [← hcs_eq, retrodictStep_coneShrink, ← hpfx, take_append_of_eq_len]

/-- Constructive left-retrodiction bijection across `T` steps of Rule 30 and uniform `4 ^ T`
preimage multiplicity for every finite target word `out` of length `w` inside `{0, 1}^(w + 2 * T)`. -/
theorem uniform_four_pow_lightcone_preimages (T : Nat) (out : List Bool) :
    (forall sfx : List Bool, sfx.length = 2 * T ->
      (invConePrefix T sfx out).length = out.length ∧
      coneIter T (invConePrefix T sfx out ++ sfx) = out ∧
      forall pfx : List Bool, pfx.length = out.length ->
        (coneIter T (pfx ++ sfx) = out ↔ pfx = invConePrefix T sfx out)) ∧
    ((allBoolWords (out.length + 2 * T)).filter (fun xs => decide (coneIter T xs = out))).length = 4 ^ T := by
  refine ⟨fun sfx hsfx => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := invConePrefix_spec T sfx out hsfx
    refine ⟨h1, h2, fun pfx hpfx => ⟨h3 pfx hpfx, fun heq => heq ▸ h2⟩⟩
  · rw [filter_allBoolWords_split out.length (2 * T)]
    have hone : forall sfx : List Bool, sfx ∈ allBoolWords (2 * T) ->
        ((allBoolWords out.length).filter (fun pfx => decide (coneIter T (pfx ++ sfx) = out))).length = 1 := by
      intro sfx hsfx_mem
      have hsfx : sfx.length = 2 * T := (mem_allBoolWords (2 * T) sfx).mp hsfx_mem
      obtain ⟨h1, h2, h3⟩ := invConePrefix_spec T sfx out hsfx
      refine filter_unique_on_noDup _ (noDup_allBoolWords out.length)
        ((mem_allBoolWords out.length _).mpr h1) ?_
      intro pfx hpfx_mem
      have hpfx : pfx.length = out.length := (mem_allBoolWords out.length pfx).mp hpfx_mem
      simp only [decide_eq_true_eq]
      exact ⟨h3 pfx hpfx, fun heq => heq ▸ h2⟩
    have hmap : (allBoolWords (2 * T)).map
          (fun sfx => ((allBoolWords out.length).filter (fun pfx => decide (coneIter T (pfx ++ sfx) = out))).length) =
        (allBoolWords (2 * T)).map (fun _ => 1) := List.map_congr_left hone
    rw [hmap, sumNat_const, Nat.one_mul, allBoolWords_length, two_pow_two_mul]

/-! ### 2. Westward Half-Space Border: Exact Two-Column Reconstruction of the Western Triangle -/

def westReconstruct (colNeg1 col0 : Nat -> Bool) : Nat -> Nat -> Bool
  | 0, t => col0 t
  | 1, t => colNeg1 t
  | d + 2, t =>
    (westReconstruct colNeg1 col0 (d + 1) (t + 1)) ^^
      (westReconstruct colNeg1 col0 (d + 1) t || westReconstruct colNeg1 col0 d t)

private theorem rule_eq_rule30 (a b c : Bool) : rule a b c = rule30 a b c := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem evol_step_rule30 (x : Int -> Bool) (t : Nat) (p : Int) :
    evol x (t + 1) p = rule30 (evol x t (p - 1)) (evol x t p) (evol x t (p + 1)) := by
  change rule (evol x t (p - 1)) (evol x t p) (evol x t (p + 1)) = _
  exact rule_eq_rule30 _ _ _

private theorem evol_eq_westReconstruct (x : Int -> Bool) :
    forall (d t : Nat), evol x t (-(d : Int)) =
      westReconstruct (fun s => evol x s (-1)) (fun s => evol x s 0) d t
  | 0, t => rfl
  | 1, t => rfl
  | d + 2, t => by
    dsimp only [westReconstruct]
    rw [← evol_eq_westReconstruct x (d + 1) (t + 1),
        ← evol_eq_westReconstruct x (d + 1) t,
        ← evol_eq_westReconstruct x d t]
    have hstep := evol_step_rule30 x t (-((d + 1 : Nat) : Int))
    have hp1 : -((d + 1 : Nat) : Int) - 1 = -((d + 2 : Nat) : Int) := by omega
    have hp2 : -((d + 1 : Nat) : Int) + 1 = -(d : Int) := by omega
    rw [hp1, hp2] at hstep
    rw [hstep, (retrodict_left_involution _ _ _).1]

private theorem westReconstruct_congr {m1 c0 m1' c0' : Nat -> Bool}
    {T : Nat} (hm1 : forall t, t ≤ T -> m1 t = m1' t) (hc0 : forall t, t ≤ T + 1 -> c0 t = c0' t) :
    forall (d t : Nat), t + d ≤ T + 1 -> westReconstruct m1 c0 d t = westReconstruct m1' c0' d t
  | 0, t, htd => hc0 t (by omega)
  | 1, t, htd => hm1 t (by omega)
  | d + 2, t, htd => by
    dsimp only [westReconstruct]
    rw [westReconstruct_congr hm1 hc0 (d + 1) (t + 1) (by omega),
        westReconstruct_congr hm1 hc0 (d + 1) t (by omega),
        westReconstruct_congr hm1 hc0 d t (by omega)]

/-- Exact westward spacetime reconstruction from the two-column border `(col (-1), col 0)`: two
configurations agree on `col (-1)` up to `T` and `col 0` up to `T + 1` if and only if they agree
across the entire western spacetime triangle `t + d ≤ T + 1` (including initial cells `0 .. -(T + 1)`). -/
theorem westward_cone_unique_of_two_column_border (x y : Int -> Bool) (T : Nat) :
    (forall d t : Nat, evol x t (-(d : Int)) =
      westReconstruct (fun s => evol x s (-1)) (fun s => evol x s 0) d t) ∧
    (((forall t : Nat, t ≤ T -> evol x t (-1) = evol y t (-1)) ∧
      (forall t : Nat, t ≤ T + 1 -> evol x t 0 = evol y t 0)) ↔
     (forall d t : Nat, t + d ≤ T + 1 -> evol x t (-(d : Int)) = evol y t (-(d : Int)))) := by
  refine ⟨evol_eq_westReconstruct x, ⟨?_, ?_⟩⟩
  · rintro ⟨hm1, hc0⟩ d t htd
    rw [evol_eq_westReconstruct x d t, evol_eq_westReconstruct y d t]
    exact westReconstruct_congr hm1 hc0 d t htd
  · intro htri
    exact ⟨fun t ht => htri 1 t (by omega), fun t ht => htri 0 t (by omega)⟩

/-! ### 3. Eastward Firewall Border: Exact `2 ^ countBlack` Fiber, West-East Partition, & Sum Conservation -/

def eastCompatAt (A B : Nat -> Bool) (t0 : Nat) : List Bool -> Bool
  | [] => true
  | c :: cs => (decide (rule30 (A t0) (B t0) c = B (t0 + 1))) && eastCompatAt A B (t0 + 1) cs

def firewallConsistentAt (A B : Nat -> Bool) (t0 : Nat) : Nat -> Bool
  | 0 => true
  | T + 1 => (!(B t0) || decide (B (t0 + 1) = !(A t0))) && firewallConsistentAt A B (t0 + 1) T

def countBlackAt (B : Nat -> Bool) (t0 : Nat) : Nat -> Nat
  | 0 => 0
  | T + 1 => (if B t0 then 1 else 0) + countBlackAt B (t0 + 1) T

def countWhiteAt (B : Nat -> Bool) (t0 : Nat) : Nat -> Nat
  | 0 => 0
  | T + 1 => (if B t0 then 0 else 1) + countWhiteAt B (t0 + 1) T

def eastFiberList (A B : Nat -> Bool) (t0 T : Nat) : List (List Bool) :=
  (allBoolWords T).filter (eastCompatAt A B t0)

def westCompatAt (B : Nat -> Bool) (t0 : Nat) : List Bool -> Bool
  | [] => true
  | a :: as => (!(B t0) || decide (B (t0 + 1) = !a)) && westCompatAt B (t0 + 1) as

def westFiberList (B : Nat -> Bool) (t0 T : Nat) : List (List Bool) :=
  (allBoolWords T).filter (westCompatAt B t0)

def pathConsistent (A : Nat -> Bool) (t0 : Nat) (b0 : Bool) : List Bool -> Bool
  | [] => true
  | b1 :: bs => (!(b0) || decide (b1 = !(A t0))) && pathConsistent A (t0 + 1) b1 bs

def pathBlackCount (b0 : Bool) : List Bool -> Nat
  | [] => 0
  | b1 :: bs => (if b0 then 1 else 0) + pathBlackCount b1 bs

def pathEastWeight (A : Nat -> Bool) (t0 : Nat) (b0 : Bool) (bs : List Bool) : Nat :=
  if pathConsistent A t0 b0 bs then 2 ^ pathBlackCount b0 bs else 0

def initWhiteCount : List Bool -> Nat
  | [] => 0
  | [_] => 0
  | b :: b1 :: rest => (if b then 0 else 1) + initWhiteCount (b1 :: rest)

theorem eastFiberList_length : forall (T : Nat) (A B : Nat -> Bool) (t0 : Nat),
    (eastFiberList A B t0 T).length =
      if firewallConsistentAt A B t0 T then 2 ^ countBlackAt B t0 T else 0
  | 0, A, B, t0 => rfl
  | T + 1, A, B, t0 => by
    dsimp only [eastFiberList, allBoolWords, firewallConsistentAt, countBlackAt]
    rw [List.filter_append, List.length_append, List.filter_map, List.filter_map, List.length_map, List.length_map]
    have ih := eastFiberList_length T A B (t0 + 1)
    dsimp only [eastFiberList] at ih
    change ((allBoolWords T).filter (fun cs => decide (rule30 (A t0) (B t0) false = B (t0 + 1)) && eastCompatAt A B (t0 + 1) cs)).length +
      ((allBoolWords T).filter (fun cs => decide (rule30 (A t0) (B t0) true = B (t0 + 1)) && eastCompatAt A B (t0 + 1) cs)).length =
      if ((!B t0 || decide (B (t0 + 1) = !A t0)) && firewallConsistentAt A B (t0 + 1) T) = true then
        2 ^ ((if B t0 = true then 1 else 0) + countBlackAt B (t0 + 1) T) else 0
    generalize A t0 = a0, B t0 = b0, B (t0 + 1) = b1, firewallConsistentAt A B (t0 + 1) T = fc at ih ⊢
    cases a0 <;> cases b0 <;> cases b1 <;> cases fc
    all_goals (simp [rule30, ih, Nat.pow_add]; try omega)

theorem westFiberList_length : forall (T : Nat) (B : Nat -> Bool) (t0 : Nat),
    (westFiberList B t0 T).length = 2 ^ countWhiteAt B t0 T
  | 0, B, t0 => rfl
  | T + 1, B, t0 => by
    dsimp only [westFiberList, allBoolWords, countWhiteAt]
    rw [List.filter_append, List.length_append, List.filter_map, List.filter_map, List.length_map, List.length_map]
    have ih := westFiberList_length T B (t0 + 1)
    dsimp only [westFiberList] at ih
    change ((allBoolWords T).filter (fun as => (!B t0 || decide (B (t0 + 1) = !false)) && westCompatAt B (t0 + 1) as)).length +
      ((allBoolWords T).filter (fun as => (!B t0 || decide (B (t0 + 1) = !true)) && westCompatAt B (t0 + 1) as)).length =
      2 ^ ((if B t0 = true then 0 else 1) + countWhiteAt B (t0 + 1) T)
    generalize B t0 = b0, B (t0 + 1) = b1
    cases b0 <;> cases b1
    all_goals (simp [ih, Nat.pow_add]; try omega)

private theorem countWhite_add_countBlack : forall (T : Nat) (B : Nat -> Bool) (t0 : Nat),
    countWhiteAt B t0 T + countBlackAt B t0 T = T
  | 0, _, _ => rfl
  | T + 1, B, t0 => by
    dsimp only [countWhiteAt, countBlackAt]
    have ih := countWhite_add_countBlack T B (t0 + 1)
    cases B t0 <;> simp <;> omega

private theorem firewallConsistent_of_westCompat : forall (T : Nat) (B : Nat -> Bool) (t0 : Nat) (as : List Bool),
    as.length = T -> westCompatAt B t0 as = true ->
      firewallConsistentAt (fun t => as.getD (t - t0) false) B t0 T = true
  | 0, _, _, _, _, _ => rfl
  | T + 1, B, t0, [], hlen, _ => by simp at hlen
  | T + 1, B, t0, a :: as, hlen, hw => by
    dsimp only [westCompatAt] at hw
    rcases Bool.and_eq_true_iff.mp hw with ⟨h1, h2⟩
    dsimp only [firewallConsistentAt]
    have hg0 : (a :: as).getD (t0 - t0) false = a := by simp
    refine Bool.and_eq_true_iff.mpr ⟨by simpa only [hg0] using h1, ?_⟩
    have ih := firewallConsistent_of_westCompat T B (t0 + 1) as (by simp at hlen; exact hlen) h2
    have hcongr : forall (k : Nat) (A1 A2 : Nat -> Bool) (s0 : Nat),
        (forall s, s0 ≤ s -> A1 s = A2 s) -> firewallConsistentAt A1 B s0 k = firewallConsistentAt A2 B s0 k := by
      intro k; induction k with
      | zero => intros; rfl
      | succ k ihk =>
        intro A1 A2 s0 hag; dsimp only [firewallConsistentAt]
        rw [hag s0 (Nat.le_refl s0), ihk A1 A2 (s0 + 1) (fun s hs => hag s (by omega))]
    rw [hcongr T (fun t => (a :: as).getD (t - t0) false) (fun t => as.getD (t - (t0 + 1)) false) (t0 + 1)
        (fun s hs => by have hsub : s - t0 = (s - (t0 + 1)) + 1 := (by omega); rw [hsub]; simp)]
    exact ih

private theorem sum_pathEastWeight : forall (T : Nat) (A : Nat -> Bool) (t0 : Nat) (b0 : Bool),
    sumNat ((allBoolWords T).map (pathEastWeight A t0 b0)) = 2 ^ T
  | 0, _, _, _ => rfl
  | T + 1, A, t0, b0 => by
    dsimp only [allBoolWords]
    rw [List.map_append, sumNat_append, List.map_map, List.map_map]
    have ihF := sum_pathEastWeight T A (t0 + 1) false
    have ihT := sum_pathEastWeight T A (t0 + 1) true
    cases b0 <;> cases hA : A t0
    · have hF : (allBoolWords T).map (pathEastWeight A t0 false ∘ (false :: ·)) =
          (allBoolWords T).map (pathEastWeight A (t0 + 1) false) := by
        apply List.map_congr_left; intro bs _; simp [Function.comp, pathEastWeight, pathConsistent, pathBlackCount]
      have hT : (allBoolWords T).map (pathEastWeight A t0 false ∘ (true :: ·)) =
          (allBoolWords T).map (pathEastWeight A (t0 + 1) true) := by
        apply List.map_congr_left; intro bs _; simp [Function.comp, pathEastWeight, pathConsistent, pathBlackCount]
      rw [hF, hT, ihF, ihT, Nat.pow_succ]; omega
    · have hF : (allBoolWords T).map (pathEastWeight A t0 false ∘ (false :: ·)) =
          (allBoolWords T).map (pathEastWeight A (t0 + 1) false) := by
        apply List.map_congr_left; intro bs _; simp [Function.comp, pathEastWeight, pathConsistent, pathBlackCount]
      have hT : (allBoolWords T).map (pathEastWeight A t0 false ∘ (true :: ·)) =
          (allBoolWords T).map (pathEastWeight A (t0 + 1) true) := by
        apply List.map_congr_left; intro bs _; simp [Function.comp, pathEastWeight, pathConsistent, pathBlackCount]
      rw [hF, hT, ihF, ihT, Nat.pow_succ]; omega
    · have hF : (allBoolWords T).map (pathEastWeight A t0 true ∘ (false :: ·)) =
          (allBoolWords T).map (fun _ => 0) := by
        apply List.map_congr_left; intro bs _; simp [Function.comp, pathEastWeight, pathConsistent, hA]
      have hT : (allBoolWords T).map (pathEastWeight A t0 true ∘ (true :: ·)) =
          (allBoolWords T).map (fun bs => 2 * pathEastWeight A (t0 + 1) true bs) := by
        apply List.map_congr_left; intro bs _
        cases hc : pathConsistent A (t0 + 1) true bs <;> simp [Function.comp, pathEastWeight, pathConsistent, pathBlackCount, hA, hc, Nat.pow_add, Nat.mul_comm]
      rw [hF, hT, sumNat_const, Nat.zero_mul, Nat.zero_add, sumNat_mul_left, ihT, Nat.pow_succ]; omega
    · have hF : (allBoolWords T).map (pathEastWeight A t0 true ∘ (false :: ·)) =
          (allBoolWords T).map (fun bs => 2 * pathEastWeight A (t0 + 1) false bs) := by
        apply List.map_congr_left; intro bs _
        cases hc : pathConsistent A (t0 + 1) false bs <;> simp [Function.comp, pathEastWeight, pathConsistent, pathBlackCount, hA, hc, Nat.pow_add, Nat.mul_comm]
      have hT : (allBoolWords T).map (pathEastWeight A t0 true ∘ (true :: ·)) =
          (allBoolWords T).map (fun _ => 0) := by
        apply List.map_congr_left; intro bs _; simp [Function.comp, pathEastWeight, pathConsistent, hA]
      rw [hF, hT, sumNat_const, Nat.zero_mul, Nat.add_zero, sumNat_mul_left, ihF, Nat.pow_succ]; omega

private theorem sum_two_pow_initWhiteCount : forall T : Nat,
    sumNat ((allBoolWords (T + 1)).map (fun w => 2 ^ initWhiteCount w)) = 2 * 3 ^ T
  | 0 => rfl
  | T + 1 => by
    have ih := sum_two_pow_initWhiteCount T
    change sumNat (((allBoolWords (T + 1)).map (false :: ·) ++ (allBoolWords (T + 1)).map (true :: ·)).map
      (fun w => 2 ^ initWhiteCount w)) = 2 * 3 ^ (T + 1)
    rw [List.map_append, sumNat_append, List.map_map, List.map_map]
    have hF : (allBoolWords (T + 1)).map ((fun w => 2 ^ initWhiteCount w) ∘ (false :: ·)) =
        (allBoolWords (T + 1)).map (fun w => 2 * 2 ^ initWhiteCount w) := by
      apply List.map_congr_left; intro w hw
      have hlen : w.length = T + 1 := (mem_allBoolWords (T + 1) w).mp hw
      cases w with
      | nil => simp at hlen
      | cons b1 rest => simp [Function.comp, initWhiteCount, Nat.pow_add]
    have hT : (allBoolWords (T + 1)).map ((fun w => 2 ^ initWhiteCount w) ∘ (true :: ·)) =
        (allBoolWords (T + 1)).map (fun w => 2 ^ initWhiteCount w) := by
      apply List.map_congr_left; intro w hw
      have hlen : w.length = T + 1 := (mem_allBoolWords (T + 1) w).mp hw
      cases w with
      | nil => simp at hlen
      | cons b1 rest => simp [Function.comp, initWhiteCount]
    rw [hF, hT, sumNat_mul_left, ih, Nat.pow_succ]; omega

/-- Exact eastward firewall fiber dichotomy (`2 ^ countBlackAt` vs `0`), exact west-east
entropy partition (`westFiber * eastFiber = 2 ^ T` on every center trajectory), universal
fixed-driver conservation (`sum = 2 ^ T`), and exact `2 * 3 ^ T` admissible pair count. -/
theorem eastern_firewall_fiber_and_sum_conservation (T : Nat) (A B : Nat -> Bool) (b0 : Bool) :
    ((eastFiberList A B 0 T).length =
      if firewallConsistentAt A B 0 T then 2 ^ countBlackAt B 0 T else 0) ∧
    (forall as : List Bool, as ∈ westFiberList B 0 T ->
      (westFiberList B 0 T).length * (eastFiberList (fun t => as.getD t false) B 0 T).length = 2 ^ T) ∧
    (sumNat ((allBoolWords T).map (pathEastWeight A 0 b0)) = 2 ^ T) ∧
    (sumNat ((allBoolWords (T + 1)).map (fun w => 2 ^ initWhiteCount w)) = 2 * 3 ^ T) := by
  refine ⟨eastFiberList_length T A B 0, ?_, sum_pathEastWeight T A 0 b0, sum_two_pow_initWhiteCount T⟩
  intro as has
  rcases List.mem_filter.mp has with ⟨has_len_mem, has_wc⟩
  have has_len : as.length = T := (mem_allBoolWords T as).mp has_len_mem
  have hfc := firewallConsistent_of_westCompat T B 0 as has_len has_wc
  simp only [Nat.sub_zero] at hfc
  rw [westFiberList_length T B 0, eastFiberList_length T _ B 0, ite_eq_left hfc,
      ← Nat.pow_add, countWhite_add_countBlack T B 0]

/-! ### 4. Single-Seed Half-Space Indistinguishability & Problem 2 Entropic Duality -/

def drivenWest (x0 east : Nat -> Bool) : Nat -> Nat -> Bool
  | 0, d => x0 d
  | t + 1, 0 => rule30 (drivenWest x0 east t 1) (drivenWest x0 east t 0) (east t)
  | t + 1, d + 1 =>
    rule30 (drivenWest x0 east t (d + 2)) (drivenWest x0 east t (d + 1)) (drivenWest x0 east t d)

def singleSeedWest (d : Nat) : Bool := cell 0 (-(d : Int))

def eastFirewallBit (t : Nat) : Bool :=
  decide ((eastFiberList (fun s => cell s (-1)) center t 1).length = 2)

private theorem eastCompatAt_iff_pointwise (A B : Nat -> Bool) :
    forall (T t0 : Nat) (cs : List Bool), cs.length = T ->
      (eastCompatAt A B t0 cs = true ↔
        forall i : Nat, i < T -> rule30 (A (t0 + i)) (B (t0 + i)) (cs.getD i false) = B (t0 + i + 1))
  | 0, _, [], _ => ⟨(fun _ i hi => by nomatch hi), fun _ => rfl⟩
  | 0, _, _ :: _, hlen => by simp at hlen
  | T + 1, _, [], hlen => by simp at hlen
  | T + 1, t0, c :: cs, hlen => by
    have hcs : cs.length = T := by simp at hlen; exact hlen
    dsimp only [eastCompatAt]
    rw [Bool.and_eq_true_iff, decide_eq_true_eq, eastCompatAt_iff_pointwise A B T (t0 + 1) cs hcs]
    constructor
    · rintro ⟨h0, hrest⟩ i hi
      cases i with
      | zero => simpa [Nat.add_zero, List.getD] using h0
      | succ j =>
        have hj := hrest j (by omega)
        have he1 : t0 + 1 + j = t0 + (j + 1) := by omega
        rw [he1] at hj; exact hj
    · intro hall
      refine ⟨?_, fun j hj => ?_⟩
      · simpa [Nat.add_zero, List.getD] using hall 0 (by omega)
      · have h1 := hall (j + 1) (by omega)
        have he1 : t0 + (j + 1) = t0 + 1 + j := by omega
        rw [← he1]; exact h1

private theorem drivenWest_single_seed_iff (T : Nat) (cs : List Bool) (hlen : cs.length = T) :
    cs ∈ eastFiberList (fun s => cell s (-1)) center 0 T ↔
      forall t d : Nat, t ≤ T ->
        drivenWest singleSeedWest (fun s => cs.getD s false) t d = cell t (-(d : Int)) := by
  dsimp only [eastFiberList]
  rw [List.mem_filter, and_iff_right ((mem_allBoolWords T cs).mpr hlen),
      eastCompatAt_iff_pointwise _ _ T 0 cs hlen]
  constructor
  · intro hpt t
    induction t with
    | zero => intro d _; rfl
    | succ t ih =>
      intro d ht
      have iht : forall k : Nat, drivenWest singleSeedWest (fun s => cs.getD s false) t k = cell t (-(k : Int)) :=
        fun k => ih k (by omega)
      cases d with
      | zero =>
        dsimp only [drivenWest]
        rw [iht 1, iht 0]
        have hp := hpt t (by omega)
        simpa [Nat.zero_add, center] using hp
      | succ d' =>
        dsimp only [drivenWest]
        rw [iht (d' + 2), iht (d' + 1), iht d']
        have hc := cell_succ_eq_rule30 t (-((d' + 1 : Nat) : Int))
        have h1 : -((d' + 1 : Nat) : Int) - 1 = -((d' + 2 : Nat) : Int) := by omega
        have h2 : -((d' + 1 : Nat) : Int) + 1 = -(d' : Int) := by omega
        rw [h1, h2] at hc; exact hc.symm
  · intro hall i hi
    have h0 := hall (i + 1) 0 (by omega)
    dsimp only [drivenWest] at h0
    rw [hall i 1 (by omega), hall i 0 (by omega)] at h0
    simpa [Nat.zero_add, center] using h0

private theorem single_seed_firewallConsistent : forall (T t0 : Nat),
    firewallConsistentAt (fun s => cell s (-1)) center t0 T = true
  | 0, _ => rfl
  | T + 1, t0 => by
    dsimp only [firewallConsistentAt]
    refine Bool.and_eq_true_iff.mpr ⟨?_, single_seed_firewallConsistent T (t0 + 1)⟩
    cases hcz : center t0
    · rfl
    · have hc0 : cell t0 0 = true := hcz
      have hstep := cell_succ_eq_not_left_of_center_true t0 0 hc0
      have hm1 : (0 : Int) - 1 = -1 := rfl
      rw [hm1] at hstep
      have hc1 : center (t0 + 1) = !cell t0 (-1) := hstep
      simp [hc1]

private theorem countBlackAt_add_one : forall (k s : Nat),
    countBlackAt center s (k + 1) = countBlackAt center s k + (if center (s + k) then 1 else 0)
  | 0, s => by simp [countBlackAt]
  | k + 1, s => by
    change (if center s then 1 else 0) + countBlackAt center (s + 1) (k + 1) =
      ((if center s then 1 else 0) + countBlackAt center (s + 1) k) + (if center (s + (k + 1)) then 1 else 0)
    rw [countBlackAt_add_one k (s + 1), show s + 1 + k = s + (k + 1) by omega]; omega

private theorem countBlackAt_zero_eq_blackCount : forall T : Nat, countBlackAt center 0 T = blackCount T
  | 0 => rfl
  | T + 1 => by
    rw [countBlackAt_add_one T 0, Nat.zero_add, countBlackAt_zero_eq_blackCount T, blackCount_succ]

private theorem two_pow_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [Nat.pow_succ]; omega

private theorem eastFirewallBit_eq_center (t : Nat) : eastFirewallBit t = center t := by
  dsimp only [eastFirewallBit]
  rw [eastFiberList_length 1 (fun s => cell s (-1)) center t,
      ite_eq_left (single_seed_firewallConsistent 1 t)]
  dsimp only [countBlackAt]
  by_cases hc : center t = true <;> simp [hc]

/-- Single-seed eastern firewall fiber theorem and Problem 2 duality: the eastern boundary
traces of length `T` leaving the entire nonpositive half-space `(-∞ .. 0]` unchanged over `[0 .. T]`
have exact cardinality `2 ^ blackCount T` (at least `T + 1` for every `T ≥ 1`), and `Problem2` holds
if and only if the one-step eastern firewall branching stream `eastFirewallBit` has asymptotic density `1/2`. -/
theorem single_seed_eastern_fiber_and_problem2_iff :
    (forall (T : Nat) (cs : List Bool), cs.length = T ->
      (cs ∈ eastFiberList (fun s => cell s (-1)) center 0 T ↔
        forall t d : Nat, t ≤ T ->
          drivenWest singleSeedWest (fun s => cs.getD s false) t d = cell t (-(d : Int)))) ∧
    (forall T : Nat, (eastFiberList (fun s => cell s (-1)) center 0 T).length = 2 ^ blackCount T) ∧
    (forall T : Nat, 1 ≤ T -> T + 1 ≤ (eastFiberList (fun s => cell s (-1)) center 0 T).length) ∧
    (forall t : Nat, eastFirewallBit t = center t) ∧
    (Problem2 ↔ Rule30P2Bridge.DensityHalf eastFirewallBit) := by
  have hlen_eq : forall T : Nat, (eastFiberList (fun s => cell s (-1)) center 0 T).length = 2 ^ blackCount T := by
    intro T
    rw [eastFiberList_length T _ center 0, ite_eq_left (single_seed_firewallConsistent T 0),
        countBlackAt_zero_eq_blackCount T]
  refine ⟨drivenWest_single_seed_iff, hlen_eq, ?_, eastFirewallBit_eq_center, ?_⟩
  · intro T hT
    rw [hlen_eq T]
    have hbc : Nat.log2 T + 1 ≤ blackCount T := log_two_succ_le_blackCount T hT
    have hlt : T < 2 ^ (Nat.log2 T + 1) := by
      refine Classical.byContradiction fun hge => ?_
      have hle : 2 ^ (Nat.log2 T + 1) ≤ T := by omega
      have hlog := (Nat.le_log2 (by omega : T ≠ 0)).mpr hle
      omega
    have hpow := two_pow_mono hbc
    omega
  · have hfun : eastFirewallBit = center := funext eastFirewallBit_eq_center
    rw [hfun]; exact Rule30P2Bridge.problem2_iff_densityHalf

/-! ### 5. Closed Periodic Ring Border: Universal Collision & Garden-of-Eden Existence on `Z / N Z` -/

def ringStep (xs : List Bool) : List Bool :=
  match xs with
  | [] => []
  | _ =>
    (List.range xs.length).map fun i =>
      rule30 (xs.getD ((i + xs.length - 1) % xs.length) false)
        (xs.getD i false) (xs.getD ((i + 1) % xs.length) false)

private theorem getD_replicate (b : Bool) : forall (n i : Nat),
    i < n -> (List.replicate n b).getD i false = b
  | 0, _, hi => nomatch hi
  | n + 1, 0, _ => rfl
  | n + 1, i + 1, hi => getD_replicate b n i (by omega)

private theorem map_range_const {α : Type} (c : α) (n : Nat) :
    (List.range n).map (fun _ => c) = List.replicate n c := by
  apply List.ext_getElem (by simp)
  intro i h1 h2; simp

private theorem ringStep_replicate_false (N : Nat) (hN : 1 ≤ N) :
    ringStep (List.replicate N false) = List.replicate N false := by
  cases N with
  | zero => omega
  | succ m =>
    have hcongr : (List.range (m + 1)).map (fun i =>
        rule30 ((List.replicate (m + 1) false).getD ((i + (m + 1) - 1) % (m + 1)) false)
          ((List.replicate (m + 1) false).getD i false)
          ((List.replicate (m + 1) false).getD ((i + 1) % (m + 1)) false)) =
        (List.range (m + 1)).map (fun _ => false) := by
      apply List.map_congr_left; intro i hi
      have hi' : i < m + 1 := List.mem_range.mp hi
      rw [getD_replicate false (m + 1) _ (Nat.mod_lt _ (by omega)),
          getD_replicate false (m + 1) i hi',
          getD_replicate false (m + 1) _ (Nat.mod_lt _ (by omega))]
      rfl
    change (match false :: List.replicate m false with
      | [] => []
      | xs => (List.range xs.length).map fun i =>
          rule30 (xs.getD ((i + xs.length - 1) % xs.length) false)
            (xs.getD i false) (xs.getD ((i + 1) % xs.length) false)) = List.replicate (m + 1) false
    dsimp only
    change (List.range (List.replicate (m + 1) false).length).map (fun i =>
        rule30 ((List.replicate (m + 1) false).getD ((i + (List.replicate (m + 1) false).length - 1) % (List.replicate (m + 1) false).length) false)
          ((List.replicate (m + 1) false).getD i false)
          ((List.replicate (m + 1) false).getD ((i + 1) % (List.replicate (m + 1) false).length) false)) = List.replicate (m + 1) false
    simp only [List.length_replicate]
    rw [hcongr, map_range_const]

private theorem ringStep_replicate_true (N : Nat) (hN : 1 ≤ N) :
    ringStep (List.replicate N true) = List.replicate N false := by
  cases N with
  | zero => omega
  | succ m =>
    have hcongr : (List.range (m + 1)).map (fun i =>
        rule30 ((List.replicate (m + 1) true).getD ((i + (m + 1) - 1) % (m + 1)) false)
          ((List.replicate (m + 1) true).getD i false)
          ((List.replicate (m + 1) true).getD ((i + 1) % (m + 1)) false)) =
        (List.range (m + 1)).map (fun _ => false) := by
      apply List.map_congr_left; intro i hi
      have hi' : i < m + 1 := List.mem_range.mp hi
      rw [getD_replicate true (m + 1) _ (Nat.mod_lt _ (by omega)),
          getD_replicate true (m + 1) i hi',
          getD_replicate true (m + 1) _ (Nat.mod_lt _ (by omega))]
      rfl
    change (match true :: List.replicate m true with
      | [] => []
      | xs => (List.range xs.length).map fun i =>
          rule30 (xs.getD ((i + xs.length - 1) % xs.length) false)
            (xs.getD i false) (xs.getD ((i + 1) % xs.length) false)) = List.replicate (m + 1) false
    dsimp only
    change (List.range (List.replicate (m + 1) true).length).map (fun i =>
        rule30 ((List.replicate (m + 1) true).getD ((i + (List.replicate (m + 1) true).length - 1) % (List.replicate (m + 1) true).length) false)
          ((List.replicate (m + 1) true).getD i false)
          ((List.replicate (m + 1) true).getD ((i + 1) % (List.replicate (m + 1) true).length) false)) = List.replicate (m + 1) false
    simp only [List.length_replicate]
    rw [hcongr, map_range_const]

/-- Closing the spatial borders into the `N`-cell periodic Rule 30 ring breaks open-cone
surjectivity for every `N ≥ 1`: all-white and all-black rings collide to all-white in one step,
and every `N ≥ 1` ring possesses at least one unreachable Garden-of-Eden state of length `N`. -/
theorem cyclic_ring_collision_and_garden_of_eden (N : Nat) (hN : 1 ≤ N) :
    List.replicate N false ≠ List.replicate N true ∧
    ringStep (List.replicate N false) = List.replicate N false ∧
    ringStep (List.replicate N true) = List.replicate N false ∧
    (exists goe : List Bool, goe.length = N ∧
      forall u : List Bool, u.length = N -> ringStep u ≠ goe) := by
  have hne : List.replicate N false ≠ List.replicate N true := by
    cases N with
    | zero => omega
    | succ m => intro h; injection h with h0 _; nomatch h0
  have hF := ringStep_replicate_false N hN
  have hT := ringStep_replicate_true N hN
  refine ⟨hne, hF, hT, ?_⟩
  have hmF : List.replicate N false ∈ allBoolWords N := (mem_allBoolWords N _).mpr List.length_replicate
  have hmT : List.replicate N true ∈ allBoolWords N := (mem_allBoolWords N _).mpr List.length_replicate
  obtain ⟨goe, hgoe_mem, hgoe_avoid⟩ := pigeonhole_of_collision (allBoolWords N) ringStep
    (noDup_allBoolWords N) hmF hmT hne (hF.trans hT.symm)
  exact ⟨goe, (mem_allBoolWords N goe).mp hgoe_mem, fun u hu => hgoe_avoid u ((mem_allBoolWords N u).mpr hu)⟩

end Ruliology.CellularAutomata.Rule30EntropicBorders
