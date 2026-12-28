module

public import Ruliology.CellularAutomata.Rule30BinaryLimits
public import Ruliology.CellularAutomata.Rule30FiniteRoots
public import Ruliology.CellularAutomata.Rule30OverlappingFactors
public import Ruliology.CellularAutomata.Rule30ElementaryFactors
public import Ruliology.CellularAutomata.Rule30SharpFibers

/-!
# Uniform cylinder balance, surjectivity, and periodic fibers of Rule 30 local factors

For any width `w ≥ 1`, positive lag `k ≥ 1`, spatial shift `d : Int`, and nonconstant unit-stride
Boolean sliding-block observation `P : List Bool → Bool` satisfying the kernel condition
`Rule30OverlappingFactors.Exact 1 w k d P` (without assuming locality of the induced update on the
observed stream), this module proves three structural properties building directly on
`Rule30OverlappingFactors` (`payload_injective`, `fiber_bound`, `bases`),
`Rule30SharpFibers.binary_strict`, and `Rule30BinaryLimits.limit_prefix`:

1. `local_factor_uniform_cylinder_balance`: every finite binary word `v` of length `m ≥ 1` has
   exact fiber count `fiberCount w m P v = 2 ^ (w - 1)` among input words of length `m + w - 1`.
   In particular, no finite word is a Garden-of-Eden pattern, and at `m = 1` the rule `P` is
   balanced (`2 ^ (w - 1)` preimages for each output bit).
2. `local_factor_global_surjective`: the sliding-block observation `Rule30ElementaryFactors.observe 1 w P`
   is surjective onto all bi-infinite configurations `Int → Bool`.
3. `local_factor_periodic_fiber_periodic`: every configuration whose observed row is spatially
   `q`-periodic (`q ≥ 1`) is itself spatially periodic with period `p * q` for some
   `1 ≤ p ≤ max 1 (2 ^ (w - 1) - 1)` (so `p = 1` for `w = 1`, and `p ≤ 2 ^ (w - 1) - 1` for
   `w ≥ 2`, attained at `w = 3` by `(001)^∞`; `q = 1` covers constant fibers).

Earlier work: on full shifts, the equivalence between finite-to-one block codes, surjectivity, and
uniform `2 ^ (w - 1)` preimage counts is classical (G. A. Hedlund, *Endomorphisms and automorphisms
of the shift dynamical system*, Math. Systems Theory 3 (1969), 320–375; E. M. Coven and M. E. Paul,
*Endomorphisms of irreducible subshifts of finite type*, Math. Systems Theory 8 (1974), 167–175).
This module proves these properties directly for `Rule30OverlappingFactors.Exact` observations
together with the `p * q` periodic-fiber periodicity bound.

These results concern arbitrary bi-infinite Rule 30 configurations and make no claim about
Rule 30 Prize Problems 1, 2, or 3.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30FactorBalanceAndSurjectivity
set_option autoImplicit false

open Ruliology.CellularAutomata.Rule30Jen
  (allLists mem_allLists length_allLists nodup_map_of_inj length_le_of_subset)
open Ruliology.CellularAutomata.Rule30FiniteRoots (allLists_nodup length_of_mem_allLists)
open Ruliology.CellularAutomata.Rule30OverlappingFactors
open Ruliology.CellularAutomata.Rule30ElementaryFactors (observe pack unpack)
open Ruliology.CellularAutomata.Rule30BinaryLimits (limit_prefix)
open Ruliology.CellularAutomata.Rule30SharpFibers (Maximal binary_strict)

/-- Membership in `allLists n` holds if and only if the Boolean word has length `n`. -/
theorem mem_allLists_iff {n : Nat} {u : List Bool} : u ∈ allLists n ↔ u.length = n :=
  ⟨length_of_mem_allLists n u, fun h => h ▸ mem_allLists u⟩

/-- Length-`n` output word produced by sliding width-`w` rule `P` across input word `u`. -/
def obsWord (w n : Nat) (P : List Bool → Bool) (u : List Bool) : List Bool :=
  (List.range n).map fun (i : Nat) => P (strip (place 0 u) (i : Int) w)

private theorem obsWord_length (w n : Nat) (P : List Bool → Bool) (u : List Bool) :
    (obsWord w n P u).length = n := by
  simp [obsWord]

/-- Number of binary input words of length `m + w - 1` mapping to `v` under `obsWord w m P`. -/
def fiberCount (w m : Nat) (P : List Bool → Bool) (v : List Bool) : Nat :=
  ((allLists (m + w - 1)).filter fun u => obsWord w m P u == v).length

/-! ## Section 1: Word-slicing helpers -/

private theorem place_eq_getD (b : Nat) (u : List Bool) (i : Int) :
    place b u i = if i < b then false else (u[(i - b).toNat]?).getD false := by
  rfl

private theorem obsWord_getElem (w n : Nat) (P : List Bool → Bool) (u : List Bool)
    (i : Nat) (hi : i < n) :
    (obsWord w n P u)[i]'(by rw [obsWord_length]; exact hi) =
      P (strip (place 0 u) (i : Int) w) := by
  simp [obsWord]

private theorem obsWord_subslice (w n m r : Nat) (P : List Bool → Bool) (u : List Bool)
    (hrm : r + m ≤ n) :
    ((obsWord w n P u).drop r).take m =
      obsWord w m P ((u.drop r).take (m + w - 1)) := by
  apply List.ext_getElem
  · simp [obsWord_length]; omega
  · intro j hj1 hj2
    have hjm : j < m := by simp [obsWord_length] at hj2; exact hj2
    have hrj : r + j < n := by omega
    simp only [List.getElem_take, List.getElem_drop, obsWord_getElem w n P u (r + j) hrj,
      obsWord_getElem w m P _ j hjm]
    apply congrArg P
    have hsh := strip_shift (place 0 u) (j : Int) (r : Int) w
    rw [show (j : Int) + (r : Int) = ((r + j : Nat) : Int) by omega] at hsh
    rw [← hsh]
    apply strip_eq
    intro t ht1 ht2
    simp only [place_eq_getD]
    have h1 : ¬ (t + (r : Int) < (0 : Nat)) := by omega
    have h2 : ¬ (t < (0 : Nat)) := by omega
    simp only [h1, h2, ↓reduceIte]
    have idx1 : (t + (r : Int) - (0 : Nat)).toNat = r + t.toNat := by omega
    have idx2 : (t - (0 : Nat)).toNat = t.toNat := by omega
    rw [idx1, idx2]
    have htlt : t.toNat < m + w - 1 := by omega
    rw [List.getElem?_take_of_lt htlt, List.getElem?_drop]

/-! ## Section 2: Finite-word surjectivity and uniform cylinder balance -/

private def listProd {α : Type} (A : List (List α)) : Nat → List (List α)
  | 0 => [[]]
  | q + 1 => (A.map fun x => (listProd A q).map (x ++ ·)).flatten

private theorem listProd_length {α : Type} (A : List (List α)) (q : Nat) :
    (listProd A q).length = A.length ^ q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [listProd, List.length_flatten, List.map_map]
    have hsum : ∀ (L : List (List α)),
        (L.map (List.length ∘ fun x => (listProd A q).map (x ++ ·))).sum =
        L.length * (listProd A q).length := by
      intro L
      induction L with
      | nil => simp
      | cons a L ihL =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply, List.length_map,
          List.length_cons, ihL]
        rw [Nat.succ_mul, Nat.add_comm]
    rw [hsum A, ih, Nat.pow_succ, Nat.mul_comm]

private theorem mem_listProd_of_blocks {α : Type} {A : List (List α)} {m : Nat} :
    ∀ (q : Nat) (y : List α), y.length = q * m →
      (∀ r : Nat, r < q → (y.drop (r * m)).take m ∈ A) →
      y ∈ listProd A q := by
  intro q
  induction q with
  | zero =>
    intro y hy _
    cases y with
    | nil => simp [listProd]
    | cons _ _ => simp at hy
  | succ q ih =>
    intro y hy hblk
    have h0 : y.take m ∈ A := by simpa using hblk 0 (by omega)
    have hrest : y.drop m ∈ listProd A q := by
      apply ih (y.drop m)
      · simp [hy, Nat.succ_mul]
      · intro r hr
        have hr' := hblk (r + 1) (by omega)
        rw [List.drop_drop]
        have hmul : m + r * m = (r + 1) * m := by rw [Nat.succ_mul, Nat.add_comm]
        rw [hmul]
        exact hr'
    simp only [listProd, List.mem_flatten, List.mem_map]
    refine ⟨(listProd A q).map (y.take m ++ ·), ⟨y.take m, h0, rfl⟩, ?_⟩
    rw [List.mem_map]
    exact ⟨y.drop m, hrest, List.take_append_drop m y⟩

/-- Every finite word `v` of length `m ≥ 1` has a preimage `u` of length
`m + w - 1` under `obsWord w m P` (no Garden-of-Eden finite words). -/
private theorem local_factor_no_garden_of_eden
    (w k : Nat) (d : Int) (P : List Bool → Bool)
    (hw : 1 ≤ w) (hk : 1 ≤ k) (nc : Nonconstant w P) (hEx : Exact 1 w k d P)
    (m : Nat) (hm : 1 ≤ m) (v : List Bool) (hv : v.length = m) :
    ∃ u : List Bool, u.length = m + w - 1 ∧ obsWord w m P u = v := by
  apply Classical.byContradiction
  intro hno
  let M := 2 ^ m
  have hM : 2 ≤ M := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    simpa [M] using this
  let A := (allLists m).erase v
  have hA_len : A.length = M - 1 := by
    have hv_mem : v ∈ allLists m := mem_allLists_iff.mpr hv
    rw [List.length_erase_of_mem hv_mem, length_allLists]
  have hbound : ∀ q : Nat, M ^ q ≤ 2 ^ (w - 1) * (M - 1) ^ q := by
    intro q
    let n := q * m
    have h2n : 2 ^ n = M ^ q := by simp only [n, M, Nat.mul_comm q m, Nat.pow_mul]
    by_cases hsmall : n ≤ w - 1
    · have h1 : 2 ^ n ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by omega) hsmall
      have hpos : 1 ≤ (M - 1) ^ q := Nat.one_le_pow q (M - 1) (by omega)
      rw [← h2n]
      exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ hpos)
    · let L := n - (w - 1)
      have hLw : (w - 1) + L = n := by omega
      let enc : List Bool → List Bool := fun z =>
        obsWord w n P (List.replicate (w - 1) false ++ z ++ List.replicate (w - 1) false)
      have henc_inj : ∀ z1 ∈ allLists L, ∀ z2 ∈ allLists L, enc z1 = enc z2 → z1 = z2 := by
        intro z1 hz1 z2 hz2 heq
        have hz1_len : z1.length = L := mem_allLists_iff.mp hz1
        have hz2_len : z2.length = L := mem_allLists_iff.mp hz2
        apply payload_injective (s := 1) (w := w) (t := k) (d := d) (P := P)
          (by omega) (by omega) hEx nc n z1 z2 (by omega) (by omega)
        intro idx hidx0 hidxn
        have hi_lt : idx.toNat < n := by omega
        have hget := congrArg (fun l => l[idx.toNat]?) heq
        have h1 : (enc z1)[idx.toNat]? = some (P (strip (place 0 (List.replicate (w - 1) false ++ z1 ++ List.replicate (w - 1) false)) (idx.toNat : Int) w)) := by
          rw [List.getElem?_eq_getElem (by rw [obsWord_length]; exact hi_lt)]
          congr 1
          exact obsWord_getElem w n P _ idx.toNat hi_lt
        have h2 : (enc z2)[idx.toNat]? = some (P (strip (place 0 (List.replicate (w - 1) false ++ z2 ++ List.replicate (w - 1) false)) (idx.toNat : Int) w)) := by
          rw [List.getElem?_eq_getElem (by rw [obsWord_length]; exact hi_lt)]
          congr 1
          exact obsWord_getElem w n P _ idx.toNat hi_lt
        rw [h1, h2] at hget
        injection hget with hp
        have hagree : ∀ z : List Bool, z.length = L →
            strip (place (w - 1) z) (idx * (1 : Nat)) w =
            strip (place 0 (List.replicate (w - 1) false ++ z ++ List.replicate (w - 1) false)) (idx.toNat : Int) w := by
          intro z hz
          rw [show idx * (1 : Nat) = (idx.toNat : Int) by omega]
          apply strip_eq
          intro t ht1 ht2
          simp only [place_eq_getD]
          have h0 : ¬ (t < (0 : Nat)) := by omega
          simp only [h0, ↓reduceIte]
          have hsub0 : (t - (0 : Nat)).toNat = t.toNat := by omega
          rw [hsub0]
          by_cases hlt : t.toNat < w - 1
          · have hltI : t < ((w - 1 : Nat) : Int) := by omega
            simp only [hltI, ↓reduceIte]
            rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
                List.getElem?_replicate]
            simp [hlt]
          · have hgeI : ¬ (t < ((w - 1 : Nat) : Int)) := by omega
            simp only [hgeI, ↓reduceIte]
            have hsub : (t - ((w - 1 : Nat) : Int)).toNat = t.toNat - (w - 1) := by omega
            rw [hsub]
            rw [List.append_assoc, List.getElem?_append_right (by simp; omega)]
            simp only [List.length_replicate]
            by_cases hltL : t.toNat - (w - 1) < L
            · rw [List.getElem?_append_left (by omega)]
            · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (by omega)]
              rw [List.getElem?_replicate]
              split <;> rfl
        rw [hagree z1 hz1_len, hagree z2 hz2_len]
        exact hp
      have hsub : ∀ y ∈ (allLists L).map enc, y ∈ listProd A q := by
        intro y hy
        simp only [List.mem_map] at hy
        rcases hy with ⟨z, hz, rfl⟩
        have hz_len : z.length = L := mem_allLists_iff.mp hz
        apply mem_listProd_of_blocks q (enc z) (obsWord_length w n P _)
        intro r hr
        let blk := ((enc z).drop (r * m)).take m
        have henc_len : (enc z).length = n := obsWord_length w n P _
        have hblk_len : blk.length = m := by
          simp only [blk, List.length_take, List.length_drop, henc_len]
          have : (r + 1) * m ≤ q * m := Nat.mul_le_mul_right m (by omega)
          rw [Nat.succ_mul] at this
          omega
        have hblk_ne : blk ≠ v := by
          intro heq
          have hsub_eq := obsWord_subslice w n m (r * m) P
            (List.replicate (w - 1) false ++ z ++ List.replicate (w - 1) false)
            (by
              have : (r + 1) * m ≤ q * m := Nat.mul_le_mul_right m (by omega)
              rw [Nat.succ_mul] at this
              omega)
          let u := ((List.replicate (w - 1) false ++ z ++ List.replicate (w - 1) false).drop (r * m)).take (m + w - 1)
          have hu_len : u.length = m + w - 1 := by
            simp [u, hz_len]
            have : (r + 1) * m ≤ q * m := Nat.mul_le_mul_right m (by omega)
            rw [Nat.succ_mul] at this
            omega
          exact hno ⟨u, hu_len, by rw [← hsub_eq]; exact heq⟩
        exact (List.mem_erase_of_ne hblk_ne).mpr (mem_allLists_iff.mpr hblk_len)
      have hnd : ((allLists L).map enc).Nodup := nodup_map_of_inj enc (allLists_nodup L) henc_inj
      have hle : ((allLists L).map enc).length ≤ (listProd A q).length :=
        length_le_of_subset hnd hsub
      rw [List.length_map, length_allLists, listProd_length, hA_len] at hle
      have hmul := Nat.mul_le_mul_left (2 ^ (w - 1)) hle
      rw [← Nat.pow_add, hLw, h2n] at hmul
      exact hmul
  have hle := bases (M - 1) M (2 ^ (w - 1)) (by omega) hbound
  omega

private theorem sum_filter_eq_length {α β : Type} [BEq β] [LawfulBEq β] [DecidableEq β]
    (dom : List α) (cod : List β) (f : α → β)
    (hnd : cod.Nodup) (hmap : ∀ x ∈ dom, f x ∈ cod) :
    (cod.map fun y => (dom.filter fun x => f x == y).length).sum = dom.length := by
  induction dom with
  | nil =>
    have hzero : ∀ (L : List β), (L.map fun _ => 0).sum = 0 := by
      intro L
      induction L with
      | nil => rfl
      | cons _ _ ihL => simp [ihL]
    simpa using hzero cod
  | cons a dom ih =>
    have ha : f a ∈ cod := hmap a (List.mem_cons_self ..)
    have hrest : ∀ x ∈ dom, f x ∈ cod := fun x hx => hmap x (List.mem_cons_of_mem _ hx)
    have ih' := ih hrest
    have hstep : ∀ (L : List β), L.Nodup →
        (L.map fun y => ((a :: dom).filter fun x => f x == y).length).sum =
        (if f a ∈ L then 1 else 0) + (L.map fun y => (dom.filter fun x => f x == y).length).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons y L ihL =>
        rw [List.nodup_cons] at hL
        simp only [List.map_cons, List.sum_cons]
        rw [ihL hL.2, List.filter_cons]
        by_cases hfa : f a = y
        · have hnot : f a ∉ L := fun hmem => hL.1 (hfa ▸ hmem)
          have hbeq : (f a == y) = true := beq_iff_eq.mpr hfa
          rw [hbeq, ite_eq_right hnot]
          simp only [↓reduceIte, List.length_cons, List.mem_cons, hfa, true_or]
          omega
        · have hbeq : (f a == y) = false := beq_false_of_ne hfa
          rw [hbeq]
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, hfa, false_or]
          omega
    rw [hstep cod hnd, ite_eq_left ha, ih', List.length_cons]
    omega

private theorem exists_lt_of_ne_const {α : Type} (L : List α) (g : α → Nat) (c : Nat)
    (hsum : (L.map g).sum = L.length * c) (hbad : ∃ a ∈ L, g a ≠ c) :
    ∃ a ∈ L, g a < c := by
  apply Classical.byContradiction
  intro hno
  have hge : ∀ a ∈ L, c ≤ g a := fun a ha =>
    Classical.byContradiction fun hlt => hno ⟨a, ha, by omega⟩
  obtain ⟨a0, ha0, hne0⟩ := hbad
  have hgt0 : c < g a0 := by have := hge a0 ha0; omega
  have hstrict : ∀ (M : List α), (∀ a ∈ M, c ≤ g a) → (∃ a ∈ M, c < g a) →
      M.length * c < (M.map g).sum := by
    intro M
    induction M with
    | nil => rintro _ ⟨_, h, _⟩; cases h
    | cons x xs ihM =>
      intro hM hEx
      have hge_xs : ∀ a ∈ xs, c ≤ g a := fun a ha => hM a (List.mem_cons_of_mem _ ha)
      have hsum_ge : ∀ (N : List α), (∀ a ∈ N, c ≤ g a) → N.length * c ≤ (N.map g).sum := by
        intro N
        induction N with
        | nil => intro _; simp
        | cons y ys ihN =>
          intro hN
          simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]
          have h1 := hN y (List.mem_cons_self ..)
          have h2 := ihN (fun a ha => hN a (List.mem_cons_of_mem _ ha))
          omega
      simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]
      rcases hEx with ⟨a, ha, hgt⟩
      simp only [List.mem_cons] at ha
      rcases ha with rfl | hmem
      · have h2 := hsum_ge xs hge_xs
        omega
      · have h1 := hM x (List.mem_cons_self ..)
        have h2 := ihM hge_xs ⟨a, hmem, hgt⟩
        omega
  have := hstrict L hge ⟨a0, ha0, hgt0⟩
  omega

private def spacerWords (v : List Bool) (spacers : List (List Bool)) : Nat → List (List Bool)
  | 0 => [v]
  | r + 1 => (spacers.map fun z => (spacerWords v spacers r).map (v ++ z ++ ·)).flatten

private theorem spacerWords_length (v : List Bool) (spacers : List (List Bool)) (r : Nat) :
    (spacerWords v spacers r).length = spacers.length ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [spacerWords, List.length_flatten, List.map_map]
    have hsum : ∀ (L : List (List Bool)),
        (L.map (List.length ∘ fun z => (spacerWords v spacers r).map (v ++ z ++ ·))).sum =
        L.length * (spacerWords v spacers r).length := by
      intro L
      induction L with
      | nil => simp
      | cons a L ihL =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply, List.length_map,
          List.length_cons, ihL]
        rw [Nat.succ_mul, Nat.add_comm]
    rw [hsum spacers, ih, Nat.pow_succ, Nat.mul_comm]

private theorem spacerWords_nodup (v : List Bool) {spacers : List (List Bool)} {d : Nat}
    (hnd : spacers.Nodup) (hlen : ∀ z ∈ spacers, z.length = d) (r : Nat) :
    (spacerWords v spacers r).Nodup := by
  induction r with
  | zero => simp [spacerWords]
  | succ r ih =>
    have hdisj : ∀ (L : List (List Bool)), L.Nodup → (∀ z ∈ L, z.length = d) →
        ((L.map fun z => (spacerWords v spacers r).map (v ++ z ++ ·)).flatten).Nodup := by
      intro L hLnd hLlen
      induction L with
      | nil => simp
      | cons z zs ihL =>
        rw [List.nodup_cons] at hLnd
        simp only [List.map_cons, List.flatten_cons, List.nodup_append]
        refine ⟨?_, ihL hLnd.2 (fun z' hz' => hLlen z' (List.mem_cons_of_mem _ hz')), ?_⟩
        · exact nodup_map_of_inj (v ++ z ++ ·) ih (fun _ _ _ _ h => List.append_cancel_left h)
        · intro x hx y hy heq
          subst heq
          simp only [List.mem_map] at hx
          simp only [List.mem_flatten] at hy
          rcases hx with ⟨t1, _, rfl⟩
          rcases hy with ⟨blk, hblk, hmem⟩
          simp only [List.mem_map] at hblk
          rcases hblk with ⟨z', hz', rfl⟩
          simp only [List.mem_map] at hmem
          rcases hmem with ⟨t2, _, h2⟩
          have heq1 : z ++ t1 = z' ++ t2 := by
            have := List.append_cancel_left (as := v) (by simpa [List.append_assoc] using h2)
            exact this.symm
          have hz_eq : z = z' := by
            have h1 := hLlen z (List.mem_cons_self ..)
            have h2' := hLlen z' (List.mem_cons_of_mem _ hz')
            have htk := congrArg (List.take d) heq1
            rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega),
                ← h1, List.take_length, h1, ← h2', List.take_length] at htk
            exact htk
          exact hLnd.1 (hz_eq ▸ hz')
    exact hdisj spacers hnd hlen

private theorem spacerWords_mem_spec (v : List Bool) {spacers : List (List Bool)} {d : Nat}
    (hlen : ∀ z ∈ spacers, z.length = d) :
    ∀ (r : Nat) (y : List Bool), y ∈ spacerWords v spacers r →
      y.length = r * (v.length + d) + v.length ∧
      ∀ j : Nat, j ≤ r → (y.drop (j * (v.length + d))).take v.length = v := by
  intro r
  induction r with
  | zero =>
    intro y hy
    simp [spacerWords] at hy
    subst hy
    refine ⟨by simp, ?_⟩
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp
  | succ r ih =>
    intro y hy
    simp only [spacerWords, List.mem_flatten] at hy
    rcases hy with ⟨blk, hblk, hmem⟩
    simp only [List.mem_map] at hblk
    rcases hblk with ⟨z, hz, rfl⟩
    simp only [List.mem_map] at hmem
    rcases hmem with ⟨t, ht, rfl⟩
    obtain ⟨ht_len, ht_blk⟩ := ih t ht
    have hz_len : z.length = d := hlen z hz
    refine ⟨?_, ?_⟩
    · simp [ht_len, hz_len, Nat.succ_mul]
      omega
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.zero_mul, List.drop_zero, List.append_assoc]
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      | succ j' =>
        have hdrop : ((v ++ z ++ t).drop ((j' + 1) * (v.length + d))) =
            t.drop (j' * (v.length + d)) := by
          have hmul : (j' + 1) * (v.length + d) = (v ++ z).length + j' * (v.length + d) := by
            simp [hz_len, Nat.succ_mul]; omega
          rw [hmul, ← List.drop_drop,
              List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]
        rw [hdrop]
        exact ht_blk j' (by omega)

/-- For every width `w ≥ 1`, lag `k ≥ 1`, shift `d`, nonconstant Boolean sliding-block rule
`P` with `Exact 1 w k d P`, and every finite word `v` of length `m ≥ 1`, exactly `2 ^ (w - 1)`
input words of length `m + w - 1` map to `v` under `obsWord w m P` (in particular, every finite
word has a preimage and `m = 1` gives exact `2 ^ (w - 1)` balance on `[false]` and `[true]`). -/
theorem local_factor_uniform_cylinder_balance
    (w k : Nat) (d : Int) (P : List Bool → Bool)
    (hw : 1 ≤ w) (hk : 1 ≤ k) (nc : Nonconstant w P) (hEx : Exact 1 w k d P)
    (m : Nat) (hm : 1 ≤ m) (v : List Bool) (hv : v.length = m) :
    fiberCount w m P v = 2 ^ (w - 1) := by
  apply Classical.byContradiction
  intro hne
  have hsum : ((allLists m).map (fiberCount w m P)).sum = (allLists m).length * 2 ^ (w - 1) := by
    have hs := sum_filter_eq_length (allLists (m + w - 1)) (allLists m) (obsWord w m P)
      (allLists_nodup m) (fun u _ => mem_allLists_iff.mpr (obsWord_length w m P u))
    unfold fiberCount
    rw [hs, length_allLists, length_allLists, ← Nat.pow_add]
    congr 1; omega
  obtain ⟨vStar, hvStar_mem, hlt⟩ := exists_lt_of_ne_const (allLists m) (fiberCount w m P)
    (2 ^ (w - 1)) hsum ⟨v, mem_allLists_iff.mpr hv, hne⟩
  have hvStar_len : vStar.length = m := mem_allLists_iff.mp hvStar_mem
  by_cases hw1 : w = 1
  · subst hw1
    simp only [Nat.sub_self, Nat.pow_zero] at hlt
    have h0 : fiberCount 1 m P vStar = 0 := by omega
    obtain ⟨u, hu_len, hu_obs⟩ := local_factor_no_garden_of_eden 1 k d P (by omega) hk nc hEx m hm vStar hvStar_len
    have hmem : u ∈ (allLists (m + 1 - 1)).filter (fun u => obsWord 1 m P u == vStar) := by
      rw [List.mem_filter]
      exact ⟨mem_allLists_iff.mpr hu_len, beq_iff_eq.mpr hu_obs⟩
    have hpos : 0 < fiberCount 1 m P vStar := List.length_pos_of_mem hmem
    omega
  · let B := 2 ^ (w - 1)
    have hB : 2 ≤ B := by
      have : 2 ^ 1 ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa [B] using this
    let S := m + w - 1
    let F := (allLists S).filter fun u => obsWord w m P u == vStar
    have hF_len : F.length ≤ B - 1 := by
      have : F.length = fiberCount w m P vStar := rfl
      omega
    have hbound : ∀ q : Nat, B ^ q ≤ B * (B - 1) ^ q := by
      intro q
      cases q with
      | zero => simp; omega
      | succ q' =>
        let q := q' + 1
        let n := q' * S + m
        have hn1 : 1 ≤ n := by omega
        have hnw : n + w - 1 = q * S := by
          change q' * S + m + w - 1 = (q' + 1) * S
          rw [Nat.succ_mul]
          omega
        let Y := spacerWords vStar (allLists (w - 1)) q'
        have hY_len : Y.length = B ^ q' := by
          rw [spacerWords_length, length_allLists]
        have hY_nd : Y.Nodup :=
          spacerWords_nodup vStar (allLists_nodup (w - 1)) (fun _ hz => mem_allLists_iff.mp hz) q'
        let U := listProd F q
        have hU_len : U.length ≤ (B - 1) ^ q := by
          rw [listProd_length]
          exact Nat.pow_le_pow_left hF_len q
        have hsub : ∀ y ∈ Y, y ∈ U.map (obsWord w n P) := by
          intro y hy
          obtain ⟨hy_len, hy_blk⟩ := spacerWords_mem_spec vStar
            (fun _ hz => mem_allLists_iff.mp hz) q' y hy
          have hy_n : y.length = n := by
            rw [hy_len, hvStar_len]
            have : m + (w - 1) = S := by omega
            rw [this]
          obtain ⟨u, hu_len, hu_obs⟩ := local_factor_no_garden_of_eden w k d P hw hk nc hEx n hn1 y hy_n
          rw [List.mem_map]
          refine ⟨u, ?_, hu_obs⟩
          apply mem_listProd_of_blocks (m := S) q u (by omega)
          intro r hr
          let ur := (u.drop (r * S)).take S
          have hur_len : ur.length = S := by
            simp [ur, hu_len, hnw]
            have : (r + 1) * S ≤ q * S := Nat.mul_le_mul_right S (by omega)
            rw [Nat.succ_mul] at this
            omega
          have hur_obs : obsWord w m P ur = vStar := by
            have hrm : r * S + m ≤ n := by
              have : r * S ≤ q' * S := Nat.mul_le_mul_right S (by omega)
              omega
            have hsub_eq := obsWord_subslice w n m (r * S) P u hrm
            rw [hu_obs] at hsub_eq
            have hblk := hy_blk r (by omega)
            rw [hvStar_len, show m + (w - 1) = S by omega] at hblk
            rw [← hsub_eq, hblk]
          rw [List.mem_filter]
          exact ⟨mem_allLists_iff.mpr hur_len, beq_iff_eq.mpr hur_obs⟩
        have hle : Y.length ≤ (U.map (obsWord w n P)).length :=
          length_le_of_subset hY_nd hsub
        rw [List.length_map, hY_len] at hle
        have hle2 : B ^ q' ≤ (B - 1) ^ q := Nat.le_trans hle hU_len
        have hBq : B * B ^ q' = B ^ q := by
          change B * B ^ q' = B ^ (q' + 1)
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [← hBq]
        exact Nat.mul_le_mul_left B hle2
    have hle := bases (B - 1) B B (by omega) hbound
    omega

/-! ## Section 3: Global surjectivity and periodic-fiber periodicity -/

private theorem unpack_pack (j : Int) : unpack (pack j) = j := by
  unfold pack
  split <;> unfold unpack <;> split <;> omega

/-- Every nonconstant unit-stride Boolean sliding-block rule `P` satisfying `Exact 1 w k d P`
(`w ≥ 1`, `k ≥ 1`) is surjective onto all bi-infinite binary configurations `Int → Bool`. -/
theorem local_factor_global_surjective
    (w k : Nat) (d : Int) (P : List Bool → Bool)
    (hw : 1 ≤ w) (hk : 1 ≤ k) (nc : Nonconstant w P) (hEx : Exact 1 w k d P)
    (y : Row) : ∃ x : Row, ∀ i : Int, observe 1 w P x i = y i := by
  have hex : ∀ N : Nat, ∃ u : List Bool,
      u.length = (2 * N + 1) + w - 1 ∧
      obsWord w (2 * N + 1) P u = strip y (-(N : Int)) (2 * N + 1) := by
    intro N
    exact local_factor_no_garden_of_eden w k d P hw hk nc hEx (2 * N + 1) (by omega)
      (strip y (-(N : Int)) (2 * N + 1)) (length_strip y (-(N : Int)) (2 * N + 1))
  let xN : Nat → Row := fun N i =>
    let u := (hex N).choose
    place 0 u (i + (N : Int))
  have hxN_ok : ∀ (N : Nat) (i : Int), -(N : Int) ≤ i → i ≤ (N : Int) →
      observe 1 w P (xN N) i = y i := by
    intro N i hi1 hi2
    let u := (hex N).choose
    have hu_obs : obsWord w (2 * N + 1) P u = strip y (-(N : Int)) (2 * N + 1) :=
      (hex N).choose_spec.2
    let idx : Nat := (i + (N : Int)).toNat
    have hidx_lt : idx < 2 * N + 1 := by omega
    have hget := congrArg (fun l => l[idx]?) hu_obs
    have h1 : (obsWord w (2 * N + 1) P u)[idx]? =
        some (P (strip (place 0 u) (idx : Int) w)) := by
      rw [List.getElem?_eq_getElem (by rw [obsWord_length]; exact hidx_lt)]
      congr 1
      exact obsWord_getElem w (2 * N + 1) P u idx hidx_lt
    have h2 : (strip y (-(N : Int)) (2 * N + 1))[idx]? = some (y (-(N : Int) + (idx : Int))) := by
      rw [List.getElem?_eq_getElem (by rw [length_strip]; exact hidx_lt), get_strip]
    rw [h1, h2] at hget
    injection hget with hp
    simp only [observe, xN, show i * (1 : Nat) = i by omega]
    rw [strip_shift (place 0 u) i (N : Int) w]
    have hidx_eq : i + (N : Int) = (idx : Int) := by omega
    have hright_eq : -(N : Int) + (idx : Int) = i := by omega
    rw [hidx_eq, hp, hright_eq]
  let bits : Nat → Nat → Bool := fun N j => xN N (unpack j)
  obtain ⟨xlim, hlim⟩ := limit_prefix bits
  refine ⟨fun i => xlim (pack i), ?_⟩
  intro i
  let B := (List.range w).foldl (fun acc (t : Nat) => max acc (pack (i + (t : Int)) + 1)) 0
  have hB_ge : ∀ t : Nat, t < w → pack (i + (t : Int)) < B := by
    have hfold : ∀ (l : List Nat) (acc : Nat),
        acc ≤ l.foldl (fun a (t : Nat) => max a (pack (i + (t : Int)) + 1)) acc ∧
        ∀ t ∈ l, pack (i + (t : Int)) < l.foldl (fun a (t : Nat) => max a (pack (i + (t : Int)) + 1)) acc := by
      intro l
      induction l with
      | nil => intro acc; exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
      | cons a l ihl =>
        intro acc
        have hrec := ihl (max acc (pack (i + (a : Int)) + 1))
        refine ⟨Nat.le_trans (Nat.le_max_left ..) hrec.1, ?_⟩
        intro t ht
        simp only [List.mem_cons] at ht
        rcases ht with rfl | hmem
        · simp only [List.foldl_cons]
          have := Nat.le_trans (Nat.le_max_right acc (pack (i + (t : Int)) + 1)) hrec.1
          omega
        · simp only [List.foldl_cons]
          exact hrec.2 t hmem
    intro t ht
    exact (hfold (List.range w) 0).2 t (List.mem_range.mpr ht)
  obtain ⟨N, hN_ge, hagree⟩ := hlim B i.natAbs
  have hstrip_eq : strip (fun j => xlim (pack j)) (i * (1 : Nat)) w =
      strip (xN N) (i * (1 : Nat)) w := by
    rw [show i * (1 : Nat) = i by omega]
    apply strip_eq
    intro t ht1 ht2
    have hlt := hB_ge (t - i).toNat (by omega)
    have hti : i + ((t - i).toNat : Int) = t := by omega
    rw [hti] at hlt
    have h1 := hagree (pack t) hlt
    simp only [bits, unpack_pack] at h1
    exact h1.symm
  have hobs_eq : observe 1 w P (fun j => xlim (pack j)) i = observe 1 w P (xN N) i :=
    congrArg P hstrip_eq
  rw [hobs_eq]
  exact hxN_ok N i (by omega) (by omega)

/-- Every configuration `y` whose observed row `observe 1 w P y` is spatially `q`-periodic
(`q ≥ 1`) under a nonconstant `Exact 1 w k d P` rule (`k ≥ 1`) is itself spatially periodic with
period `p * q` for some `1 ≤ p ≤ max 1 (2 ^ (w - 1) - 1)` (so `p = 1` for `w = 1`, and
`p ≤ 2 ^ (w - 1) - 1` for `w ≥ 2`, attained at `w = 3` by `(001)^∞`; `q = 1` covers constant
fibers). -/
theorem local_factor_periodic_fiber_periodic
    (w k : Nat) (d : Int) (P : List Bool → Bool) (q : Nat) (_hq : 1 ≤ q) (y : Row)
    (hk : 1 ≤ k) (nc : Nonconstant w P) (hEx : Exact 1 w k d P)
    (hPer : ∀ i : Int, observe 1 w P y (i + (q : Int)) = observe 1 w P y i) :
    ∃ p : Nat, 1 ≤ p ∧ p ≤ max 1 (2 ^ (w - 1) - 1) ∧
      ∀ i : Int, y (i + ((p * q : Nat) : Int)) = y i := by
  have hPerN : ∀ (n : Nat) (i : Int), observe 1 w P y (i + ((n * q : Nat) : Int)) = observe 1 w P y i := by
    intro n
    induction n with
    | zero => intro i; simp
    | succ n ih =>
      intro i
      have h1 : i + (((n + 1) * q : Nat) : Int) = (i + ((n * q : Nat) : Int)) + (q : Int) := by
        rw [Nat.succ_mul]
        omega
      rw [h1, hPer, ih]
  let X : Nat → Row := fun n i => y (i + ((n * q : Nat) : Int))
  have hSame0 : ∀ n : Nat, Same 1 w P y (X n) := by
    intro n m
    simp only [X, show m * (1 : Nat) = m by omega, strip_shift]
    have h1 := hPerN n m
    simp only [observe, show m * (1 : Nat) = m by omega,
      show (m + ((n * q : Nat) : Int)) * (1 : Nat) = m + ((n * q : Nat) : Int) by omega] at h1
    exact h1.symm
  have hfinish : ∀ i j : Nat, i < j → X i = X j →
      ∀ a : Int, y (a + (((j - i) * q : Nat) : Int)) = y a := by
    intro i j hij heq a
    have h := congrFun heq (a - ((i * q : Nat) : Int))
    simp only [X] at h
    have h1 : a - ((i * q : Nat) : Int) + ((i * q : Nat) : Int) = a := by omega
    have hmul : (j - i) * q + i * q = j * q := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hij)]
    have h2 : a - ((i * q : Nat) : Int) + ((j * q : Nat) : Int) = a + (((j - i) * q : Nat) : Int) := by
      omega
    rw [h1, h2] at h
    exact h.symm
  cases w with
  | zero =>
    obtain ⟨u, v, hu, hv, hne⟩ := nc
    cases u <;> cases v <;> simp_all
  | succ r =>
    cases r with
    | zero =>
      have hSame : ∀ i j, i < j → j ≤ 2 ^ (1 - 1) → Same 1 1 P (X i) (X j) := fun i j _ _ m =>
        (hSame0 i m).symm.trans (hSame0 j m)
      obtain ⟨i, j, hij, hj, heq⟩ := fiber_bound (by omega) hk hEx nc X hSame
      exact ⟨j - i, by omega, by simp at hj ⊢; omega, hfinish i j hij heq⟩
    | succ r' =>
      let r := r' + 1
      have hcol : ∃ i j : Nat, i < j ∧ j < 2 ^ r ∧ X i = X j := by
        apply Classical.byContradiction
        intro hno
        have hmx : Maximal P r y := ⟨X, hSame0, fun i j hij hj heq => hno ⟨i, j, hij, hj, heq⟩⟩
        exact binary_strict (by omega) hk hEx nc y hmx
      obtain ⟨i, j, hij, hj, heq⟩ := hcol
      refine ⟨j - i, by omega, ?_, hfinish i j hij heq⟩
      have hsub : (r + 1) - 1 = r := Nat.add_sub_cancel r 1
      rw [hsub]
      exact Nat.le_trans (by omega) (Nat.le_max_right 1 (2 ^ r - 1))

end Ruliology.CellularAutomata.Rule30FactorBalanceAndSurjectivity
