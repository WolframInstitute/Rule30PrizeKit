module

public import Ruliology.CellularAutomata.Rule30EvasivenessCertificate

/-!
# Certificates of evasiveness are complete, and the edge cells of the center cell reduce exactly

`Rule30EvasivenessCertificate` shows that a certificate (`Cert`) on a subcube forces every decision tree computing
the function there to read every summed cell (`cert_depth`). This module proves the converse, and removes the three
edge cells of the center cell's cone exactly. It evaluates nothing at a particular `n`.

`cert_iff_evasive`: for any Boolean function and any nonempty list of summed cells, a certificate exists exactly
when every decision tree computing the function on the subcube has depth at least the number of summed cells
(`Evasive`). A cell the function does not read gives a shorter tree that reads the others (`buildTreeOn`), and
shorter trees on both faces of a cell join into a shorter tree for the whole. This recursion is the standard
adversary characterization of deterministic decision-tree depth (H. Buhrman and R. de Wolf, "Complexity measures and
decision tree complexity: a survey", Theor. Comput. Sci. 288 (2002) 21–43,
https://doi.org/10.1016/S0304-3975(01)00144-X).

`orpair_evasive_iff`: if a function reads two cells only through their `or`, a subcube holding both is evasive
exactly when its face with the first of them white is. The black face does not read the other cell, and the two
white faces are the same function up to the names of the two cells.

`left_evasive_iff` (every `n`) and `edge_evasive_iff` (every `n ≥ 1`), on any subcube whose duplicate-free list
holds the cells named, around any base: the center cell `evol · n 0` is evasive exactly when its face with `x (-n)`
white is (the left corner enters by XOR; the converse of `corner_lift`), and exactly when its face with `x (-n)` and
`x (n - 1)` white is (the right pair enters by `or`, from `evol_east_or_collapse`). So on the full cone, evasiveness
on `2 n + 1` cells is evasiveness on `2 n - 1`, and any certificate on those `2 n - 1` cells gives depth `2 n + 1`
(`evasive_of_cert_reduced`).

`rescue_evasive` is a conditional criterion in signed-sum form on those `2 n - 1` cells, for the `n` where the
kit's signed-sum test fails (`rule30Delta n = 0`). Whether the center cell is evasive at every `n` is not decided
here.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EvasivenessRescue
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Realization
open Ruliology.CellularAutomata.Rule30LinearComplexity
open Ruliology.CellularAutomata.Rule30AlgebraicDegree
open Ruliology.CellularAutomata.Rule30EvasivenessCertificate

/-! ### 1. The order of the summed cells -/

private theorem distinct_nodup {l : List Int} (h : DistinctList l) : l.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | cons hx _ ih => exact List.nodup_cons.mpr ⟨hx, ih⟩


/-- The signed sum does not depend on the order of the summed cells. -/
private theorem signedSubcubeSum_perm (f : (Int → Bool) → Bool) {l l' : List Int} (p : l.Perm l') :
    ∀ base : Int → Bool, signedSubcubeSum base l f = signedSubcubeSum base l' f := by
  induction p with
  | nil => intro _; rfl
  | cons x _ ih => intro b; simp only [signedSubcubeSum, ih]
  | swap x y l =>
    intro b
    by_cases hxy : x = y
    · subst hxy; rfl
    · simp only [signedSubcubeSum]
      rw [setCell_comm' b false false (Ne.symm hxy), setCell_comm' b false true (Ne.symm hxy),
        setCell_comm' b true false (Ne.symm hxy), setCell_comm' b true true (Ne.symm hxy)]
      omega
  | trans _ _ ih1 ih2 => intro b; rw [ih1, ih2]

private theorem perm_of_mem {l l' : List Int} (h1 : DistinctList l) (h2 : DistinctList l')
    (h : ∀ q, q ∈ l ↔ q ∈ l') : l.Perm l' :=
  (List.perm_ext_iff_of_nodup (distinct_nodup h1) (distinct_nodup h2)).mpr h

private theorem cert_short (f : (Int → Bool) → Bool) {b : Int → Bool} {L : List Int}
    (hc : Cert f b L) (h : L.length < 2) : signedSubcubeSum b L f ≠ 0 := by
  cases hc with
  | sum _ hs => exact hs
  | split _ _ hlen _ => omega

/-! ### 2. Certificates are complete -/

/-- Every decision tree that computes `f` on the subcube `(base, vars)` has depth at least the number
of summed cells. -/
def Evasive (f : (Int → Bool) → Bool) (base : Int → Bool) (vars : List Int) : Prop :=
  ∀ T : DTree, (∀ x, (∀ q, q ∉ vars → x q = base q) → T.eval x = f x) → vars.length ≤ T.depth

/-- A subcube whose function does not read the summed cell `u` is not evasive. -/
private theorem not_evasive_of_indep (f : (Int → Bool) → Bool) {base : Int → Bool} {vars : List Int}
    (hd : DistinctList vars) {u : Int} (hu : u ∈ vars)
    (hind : ∀ x, (∀ q, q ∉ vars → x q = base q) → f (setCell x u (base u)) = f x) :
    ¬ Evasive f base vars := by
  intro hE
  have hT := hE (buildTreeOn (vars.erase u) base f) (by
    intro x hx
    rw [buildTreeOn_eval, ← hind x hx]
    congr 1; funext q
    by_cases hq : q = u
    · subst hq; simp [setCell, not_mem_erase_self hd q]
    · by_cases hm : q ∈ vars
      · simp [setCell, hq, (List.mem_erase_of_ne hq).mpr hm]
      · have : q ∉ vars.erase u := fun h => hm (List.mem_of_mem_erase h)
        simp [setCell, hq, this, hx q hm])
  rw [buildTreeOn_depth, List.length_erase_of_mem hu] at hT
  have : 0 < vars.length := List.length_pos_of_mem hu
  omega

private theorem in_face {base x : Int → Bool} {vars : List Int} {v : Int} {b : Bool}
    (hx : ∀ q, q ∉ vars → x q = base q) (hb : x v = b) :
    ∀ q, q ∉ vars.erase v → x q = setCell base v b q := by
  intro q hq
  by_cases hqv : q = v
  · subst hqv; simp [setCell, hb]
  · simp only [setCell, hqv, ite_false]
    exact hx q (fun hm => hq ((List.mem_erase_of_ne hqv).mpr hm))

private theorem shorter {f : (Int → Bool) → Bool} {base : Int → Bool} {vars : List Int}
    (h : ¬ Evasive f base vars) :
    ∃ T : DTree, (∀ x, (∀ q, q ∉ vars → x q = base q) → T.eval x = f x) ∧ T.depth < vars.length := by
  apply Classical.byContradiction
  intro hno
  apply h
  intro T hT
  apply Nat.le_of_not_lt
  intro hlt
  exact hno ⟨T, hT, hlt⟩

/-- Some face of every cell is evasive. If the subcube is evasive, then for every summed cell `v`
one of the two faces of `v` is evasive. -/
private theorem evasive_face (f : (Int → Bool) → Bool) {base : Int → Bool} {vars : List Int}
    (hE : Evasive f base vars) {v : Int} (hv : v ∈ vars) :
    Evasive f (setCell base v true) (vars.erase v) ∨ Evasive f (setCell base v false) (vars.erase v) := by
  by_cases h1 : Evasive f (setCell base v true) (vars.erase v)
  · exact Or.inl h1
  by_cases h0 : Evasive f (setCell base v false) (vars.erase v)
  · exact Or.inr h0
  exfalso
  obtain ⟨T1, hT1, d1⟩ := shorter h1
  obtain ⟨T0, hT0, d0⟩ := shorter h0
  have hT := hE (.branch v T0 T1) (by
    intro x hx
    cases hb : x v
    · have := hT0 x (in_face hx hb)
      simp [DTree.eval, hb, this]
    · have := hT1 x (in_face hx hb)
      simp [DTree.eval, hb, this])
  rw [List.length_erase_of_mem hv] at d0 d1
  simp only [DTree.depth] at hT
  have : 0 < vars.length := List.length_pos_of_mem hv
  omega

/-- One split step: if every summed cell has an evasive face, and evasive faces have certificates, the
subcube has a certificate. -/
private theorem cert_of_faces (f : (Int → Bool) → Bool) {B : Int → Bool} {V : List Int} {m : Nat}
    (hd : DistinctList V) (hl : V.length = m + 2)
    (rec : ∀ (B' : Int → Bool) (V' : List Int), V'.length = m + 1 → DistinctList V' →
      Evasive f B' V' → Cert f B' V')
    (h : ∀ v, v ∈ V → ∃ b : Bool, Evasive f (setCell B v b) (V.erase v)) : Cert f B V := by
  classical
  refine .split (fun v => decide (Evasive f (setCell B v true) (V.erase v))) hd (by omega) (fun v hv => ?_)
  have hlE : (V.erase v).length = m + 1 := by rw [List.length_erase_of_mem hv]; omega
  apply rec _ _ hlE (distinct_erase hd v)
  by_cases h1 : Evasive f (setCell B v true) (V.erase v)
  · simp only [h1, decide_true]
  · simp only [h1, decide_false]
    obtain ⟨b, hb⟩ := h v hv
    cases b
    · exact hb
    · exact absurd hb h1

private theorem cert_of_evasive (f : (Int → Bool) → Bool) :
    ∀ (m : Nat) (base : Int → Bool) (vars : List Int), vars.length = m + 1 →
      DistinctList vars → Evasive f base vars → Cert f base vars
  | 0, base, vars, hl, hd, hE => by
    match vars, hl with
    | [v], _ =>
      refine .sum hd ?_
      intro hs
      have hc : f (setCell base v false) = f (setCell base v true) := by
        simp only [signedSubcubeSum] at hs
        cases h0 : f (setCell base v false) <;> cases h1 : f (setCell base v true) <;> simp_all
      have hT := hE (.leaf (f (setCell base v false))) (by
        intro x hx
        have ex : x = setCell base v (x v) := by
          funext q
          by_cases hq : q = v
          · subst hq; simp [setCell]
          · simp only [setCell, hq, ite_false]; exact hx q (by simp [hq])
        show f (setCell base v false) = f x
        rw [ex]
        cases x v
        · rfl
        · exact hc)
      simp [DTree.depth] at hT
  | m + 1, base, vars, hl, hd, hE =>
    cert_of_faces f hd (by omega) (cert_of_evasive f m)
      (fun v hv => (evasive_face f hE hv).elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩))

private theorem nodup_distinct : ∀ {l : List Int}, l.Nodup → DistinctList l
  | [], _ => .nil
  | _ :: _, h => .cons (List.nodup_cons.mp h).1 (nodup_distinct (List.nodup_cons.mp h).2)

private theorem dup_witness : ∀ {l : List Int}, ¬ l.Nodup → ∃ u, u ∈ l.erase u
  | [], h => absurd List.nodup_nil h
  | a :: t, h => by
    by_cases ha : a ∈ t
    · exact ⟨a, by simpa using ha⟩
    · have ht : ¬ t.Nodup := fun ht => h (List.nodup_cons.mpr ⟨ha, ht⟩)
      obtain ⟨u, hu⟩ := dup_witness ht
      refine ⟨u, ?_⟩
      by_cases hau : a = u
      · subst hau; simpa using List.mem_of_mem_erase hu
      · rw [List.erase_cons_tail (by simpa using hau)]; exact List.mem_cons_of_mem _ hu

/-- An evasive list of summed cells has no repeated cell: a repeated cell is read once and summed twice. -/
private theorem distinct_of_evasive {f : (Int → Bool) → Bool} {base : Int → Bool} {vars : List Int}
    (hE : Evasive f base vars) : DistinctList vars := by
  apply nodup_distinct
  apply Classical.byContradiction
  intro hnd
  obtain ⟨u, hu⟩ := dup_witness hnd
  have hm : ∀ q, q ∈ vars.erase u ↔ q ∈ vars := fun q => by
    by_cases hq : q = u
    · subst hq; exact ⟨List.mem_of_mem_erase, fun _ => hu⟩
    · exact List.mem_erase_of_ne hq
  have hT := hE (buildTreeOn (vars.erase u) base f) (by
    intro x hx
    rw [buildTreeOn_eval]; congr 1; funext q
    by_cases hq : q ∈ vars
    · simp [(hm q).mpr hq]
    · have : q ∉ vars.erase u := fun h => hq ((hm q).mp h)
      simp [this, hx q hq])
  rw [buildTreeOn_depth, List.length_erase_of_mem (List.mem_of_mem_erase hu)] at hT
  have : 0 < vars.length := List.length_pos_of_mem (List.mem_of_mem_erase hu)
  omega

/-- Certificates are complete. On any nonempty list of summed cells, a certificate exists exactly when
every decision tree computing `f` on the subcube reads all of them on some input. The list must be nonempty:
on the empty list every function is evasive, but a certificate needs `f base` true. -/
theorem cert_iff_evasive (f : (Int → Bool) → Bool) {base : Int → Bool} {vars : List Int}
    (hne : vars ≠ []) : Cert f base vars ↔ Evasive f base vars := by
  refine ⟨fun hc T hT => cert_depth f hc T hT, fun hE => ?_⟩
  cases vars with
  | nil => exact absurd rfl hne
  | cons v vs => exact cert_of_evasive f vs.length base (v :: vs) rfl (distinct_of_evasive hE) hE

/-! ### 3. The left corner: any certificate survives fixing `x (-n)` -/

private theorem xor_neg (n : Nat) (b : Int → Bool) (L : List Int) (hn : -(n : Int) ∉ L)
    (hL : L ≠ []) :
    signedSubcubeSum (setCell b (-(n : Int)) true) L (fun x => evol x n 0) =
      - signedSubcubeSum (setCell b (-(n : Int)) false) L (fun x => evol x n 0) := by
  have h := corner_halving n b L hn hL
  rw [sss_cons] at h
  omega

private theorem xor_ne (n : Nat) (b : Int → Bool) (L : List Int) (hn : -(n : Int) ∉ L)
    (hL : L ≠ []) {c : Bool}
    (h : signedSubcubeSum (setCell b (-(n : Int)) c) L (fun x => evol x n 0) ≠ 0)
    (a : Bool) : signedSubcubeSum (setCell b (-(n : Int)) a) L (fun x => evol x n 0) ≠ 0 := by
  have e := xor_neg n b L hn hL
  cases a <;> cases c <;> omega

/-- Left-corner transfer. A certificate on a list that holds the left corner `-n` gives a
certificate on the list without it, for either color of `x (-n)`, as long as another cell is left. -/
private theorem cert_corner (n : Nat) {b : Int → Bool} {L : List Int}
    (hc : Cert (fun x => evol x n 0) b L) :
    -(n : Int) ∈ L → L.erase (-(n : Int)) ≠ [] → ∀ a : Bool,
      Cert (fun x => evol x n 0) (setCell b (-(n : Int)) a) (L.erase (-(n : Int))) := by
  induction hc with
  | @sum base vars hd hs =>
    intro hm hne a
    have hdE := distinct_erase hd (-(n : Int))
    have hnE := not_mem_erase_self hd (-(n : Int))
    rw [signedSubcubeSum_perm _ (List.perm_cons_erase hm), corner_halving n base _ hnE hne] at hs
    refine .sum hdE (xor_ne n base _ hnE hne (c := false) ?_ a)
    intro h; apply hs; rw [h]; rfl
  | @split base vars choose hd hlen ch ih =>
    intro hm hne a
    have hdE := distinct_erase hd (-(n : Int))
    have hnE := not_mem_erase_self hd (-(n : Int))
    have l0 := List.length_erase_of_mem hm
    by_cases h2 : 2 ≤ (vars.erase (-(n : Int))).length
    · refine .split choose hdE h2 (fun v hv => ?_)
      have hv' := (List.Nodup.mem_erase_iff (distinct_nodup hd)).mp hv
      have hmv : -(n : Int) ∈ vars.erase v :=
        (List.Nodup.mem_erase_iff (distinct_nodup hd)).mpr ⟨Ne.symm hv'.1, hm⟩
      have hne' : (vars.erase v).erase (-(n : Int)) ≠ [] := by
        intro he
        have l1 := List.length_erase_of_mem hv'.2
        have l2 := List.length_erase_of_mem hmv
        rw [he] at l2; simp at l2; omega
      have := ih v hv'.2 hmv hne' a
      rw [setCell_comm' base _ _ hv'.1, List.erase_comm] at this
      exact this
    · have hs := cert_short _ (ch (-(n : Int)) hm) (by omega)
      exact .sum hdE (xor_ne n base _ hnE hne hs a)


private theorem mem_cone (n : Nat) (q : Int) :
    q ∈ coneVarsDesc (n : Int) (2 * n + 1) ↔ -(n : Int) ≤ q ∧ q ≤ n := by
  rw [mem_coneVarsDesc']; omega

/-! ### 4. Exact reductions -/

private theorem evasive_of_faces (f : (Int → Bool) → Bool) {B : Int → Bool} {V : List Int}
    (hd : DistinctList V) (hl : 2 ≤ V.length)
    (h : ∀ v, v ∈ V → ∃ b : Bool, Evasive f (setCell B v b) (V.erase v)) : Evasive f B V := by
  have hc := cert_of_faces f hd (m := V.length - 2) (by omega) (cert_of_evasive f _) h
  exact fun T hT => cert_depth f hc T hT

private theorem ev_cert {f : (Int → Bool) → Bool} {B : Int → Bool} {V : List Int}
    (hne : V ≠ []) (h : Evasive f B V) : Cert f B V :=
  (cert_iff_evasive f hne).mpr h

private theorem cert_ev {f : (Int → Bool) → Bool} {B : Int → Bool} {V : List Int}
    (h : Cert f B V) : Evasive f B V := fun T hT => cert_depth f h T hT

/-- The signed sum only depends on the values of `f` on the subcube. -/
private theorem sss_congr_base (f : (Int → Bool) → Bool) : ∀ (V : List Int) (B B' : Int → Bool),
    DistinctList V →
    (∀ x, (∀ q, q ∉ V → x q = B q) → f x = f (fun q => if q ∈ V then x q else B' q)) →
    signedSubcubeSum B V f = signedSubcubeSum B' V f
  | [], B, B', _, h => by
    have := h B (fun _ _ => rfl)
    simp only [List.not_mem_nil, ite_false] at this
    simp only [signedSubcubeSum, this]
  | v :: vs, B, B', hd, h => by
    cases hd with
    | cons hv hvs =>
    have step : ∀ c : Bool, signedSubcubeSum (setCell B v c) vs f =
        signedSubcubeSum (setCell B' v c) vs f := by
      intro c
      apply sss_congr_base f vs _ _ hvs
      intro x hx
      have hxv : x v = c := by rw [hx v hv]; simp [setCell]
      have h1 := h x (by
        intro q hq
        have hqv : q ≠ v := fun e => hq (e ▸ List.mem_cons_self)
        have hqs : q ∉ vs := fun m => hq (List.mem_cons_of_mem _ m)
        rw [hx q hqs]; simp [setCell, hqv])
      rw [h1]; congr 1; funext q
      by_cases hq : q ∈ vs
      · simp [hq]
      · by_cases hqv : q = v
        · subst hqv; simp [hq, setCell, hxv]
        · simp [hq, hqv, setCell]
    simp only [signedSubcubeSum, step]

/-- A certificate only depends on the values of `f` on the subcube. -/
private theorem cert_congr_base (f : (Int → Bool) → Bool) {B : Int → Bool} {V : List Int}
    (hc : Cert f B V) : ∀ B' : Int → Bool,
      (∀ x, (∀ q, q ∉ V → x q = B q) → f x = f (fun q => if q ∈ V then x q else B' q)) →
      Cert f B' V := by
  induction hc with
  | @sum base vars hd hs =>
    intro B' h
    exact .sum hd (by rw [← sss_congr_base f vars base B' hd h]; exact hs)
  | @split base vars choose hd hlen _ ih =>
    intro B' h
    refine .split choose hd hlen (fun v hv => ih v hv _ ?_)
    intro x hx
    have hve := not_mem_erase_self hd v
    have hxv : x v = choose v := by rw [hx v hve]; simp [setCell]
    have h1 := h x (by
      intro q hq
      have hqv : q ≠ v := fun e => hq (e ▸ hv)
      have hqe : q ∉ vars.erase v := fun m => hq (List.mem_of_mem_erase m)
      rw [hx q hqe]; simp [setCell, hqv])
    rw [h1]; congr 1; funext q
    by_cases hqv : q = v
    · subst hqv; simp [hv, hve, setCell, hxv]
    · by_cases hq : q ∈ vars
      · have : q ∈ vars.erase v := (List.mem_erase_of_ne hqv).mpr hq
        simp [hq, this]
      · have : q ∉ vars.erase v := fun m => hq (List.mem_of_mem_erase m)
        simp [hq, this, setCell, hqv]

section OrPair
variable (f : (Int → Bool) → Bool) (u w : Int)

/-- `f` reads the cells `u` and `w` only through `x u || x w`. -/
def OrPair : Prop := u ≠ w ∧ ∀ x, f x = f (setCell (setCell x u false) w (x u || x w))

variable {f u w}

private theorem orpair_congr (h : OrPair f u w) {x y : Int → Bool}
    (hxy : ∀ q, q ≠ u → q ≠ w → x q = y q) (ho : (x u || x w) = (y u || y w)) : f x = f y := by
  rw [h.2 x, h.2 y]; congr 1; funext q
  by_cases hw : q = w
  · subst hw; simp [setCell, ho]
  · by_cases hu : q = u
    · subst hu; simp [setCell, hw]
    · simp [setCell, hw, hu, hxy q hu hw]

private theorem evasive_single {B : Int → Bool} {v : Int} :
    Evasive f B [v] ↔ f (setCell B v false) ≠ f (setCell B v true) := by
  rw [← cert_iff_evasive f (by simp)]
  constructor
  · intro hc heq
    have hs := cert_short f hc (by simp)
    simp only [signedSubcubeSum, heq] at hs
    exact hs (by simp)
  · intro hne
    refine .sum (.cons (by simp) .nil) ?_
    simp only [signedSubcubeSum]
    cases h0 : f (setCell B v false) <;> cases h1 : f (setCell B v true) <;> simp_all

private theorem erase_two {V : List Int} (hl : V.length = 2)
    (hu : u ∈ V) (hw : w ∈ V) (huw : u ≠ w) : V.erase u = [w] := by
  match V, hl with
  | [a, c], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hw
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
    · exact absurd rfl huw
    · simp
    · simp [Ne.symm huw]
    · exact absurd rfl huw

private theorem three_le {V : List Int} {a b c : Int}
    (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ V.length := by
  have hb' : b ∈ V.erase a := (List.mem_erase_of_ne (Ne.symm hab)).mpr hb
  have hc' : c ∈ V.erase a := (List.mem_erase_of_ne (Ne.symm hac)).mpr hc
  have hc'' : c ∈ (V.erase a).erase b := (List.mem_erase_of_ne (Ne.symm hbc)).mpr hc'
  have l1 := List.length_erase_of_mem ha
  have l2 := List.length_erase_of_mem hb'
  have l3 := List.length_pos_of_mem hc''
  omega

private theorem evasive_iff_faces {B : Int → Bool} {V : List Int} (hd : DistinctList V)
    (hl : 2 ≤ V.length) :
    Evasive f B V ↔ ∀ v, v ∈ V → ∃ b : Bool, Evasive f (setCell B v b) (V.erase v) := by
  constructor
  · intro hE v hv
    rcases evasive_face f hE hv with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  · exact evasive_of_faces f hd hl

/-- The black face of `u` does not read `w`, so the white face of `u` carries evasiveness. -/
private theorem orpair_white_of_evasive (h : OrPair f u w) {B : Int → Bool} {V : List Int}
    (hd : DistinctList V) (hu : u ∈ V) (hw : w ∈ V) (hE : Evasive f B V) :
    Evasive f (setCell B u false) (V.erase u) := by
  have hwE : w ∈ V.erase u := (List.mem_erase_of_ne (Ne.symm h.1)).mpr hw
  have hblack : ¬ Evasive f (setCell B u true) (V.erase u) := by
    apply not_evasive_of_indep f (distinct_erase hd u) hwE
    intro x hx
    have hxu : x u = true := by rw [hx u (not_mem_erase_self hd u)]; simp [setCell]
    apply orpair_congr h
    · intro q _ hqw; simp [setCell, hqw]
    · simp [setCell, h.1, Ne.symm h.1, hxu]
  exact (evasive_face f hE hu).resolve_left hblack

/-- The two white faces of an `or` pair are equally evasive. -/
private theorem orpair_swap (h : OrPair f u w) : ∀ (m : Nat) (B : Int → Bool) (V : List Int),
    V.length = m + 2 → DistinctList V → u ∈ V → w ∈ V →
    (Evasive f (setCell B u false) (V.erase u) ↔ Evasive f (setCell B w false) (V.erase w))
  | 0, B, V, hl, hd, hu, hw => by
    rw [erase_two hl hu hw h.1, erase_two hl hw hu (Ne.symm h.1), evasive_single, evasive_single]
    have e1 : f (setCell (setCell B u false) w false) = f (setCell (setCell B w false) u false) := by
      rw [setCell_comm' B false false h.1]
    have e2 : f (setCell (setCell B u false) w true) = f (setCell (setCell B w false) u true) := by
      apply orpair_congr h
      · intro q hqu hqw; simp [setCell, hqu, hqw]
      · simp [setCell, h.1, Ne.symm h.1]
    rw [e1, e2]
  | m + 1, B, V, hl, hd, hu, hw => by
    have huw := h.1
    have hwU : w ∈ V.erase u := (List.mem_erase_of_ne (Ne.symm huw)).mpr hw
    have huW : u ∈ V.erase w := (List.mem_erase_of_ne huw).mpr hu
    have lu := List.length_erase_of_mem hu
    have lw := List.length_erase_of_mem hw
    rw [evasive_iff_faces (distinct_erase hd u) (by omega),
      evasive_iff_faces (distinct_erase hd w) (by omega)]
    -- the faces of an other cell `v` correspond by the induction hypothesis
    have other : ∀ v, v ∈ V → v ≠ u → v ≠ w → ∀ b : Bool,
        (Evasive f (setCell (setCell B u false) v b) ((V.erase u).erase v) ↔
          Evasive f (setCell (setCell B w false) v b) ((V.erase w).erase v)) := by
      intro v hv hvu hvw b
      have ih := orpair_swap h m (setCell B v b) (V.erase v)
        (by rw [List.length_erase_of_mem hv]; omega) (distinct_erase hd v)
        ((List.mem_erase_of_ne (Ne.symm hvu)).mpr hu) ((List.mem_erase_of_ne (Ne.symm hvw)).mpr hw)
      rw [setCell_comm' B b false hvu, setCell_comm' B b false hvw, List.erase_comm (l := V) v u,
        List.erase_comm (l := V) v w] at ih
      exact ih
    -- the face `w = b` of the left matches the face `u = b` of the right
    have cross : ∀ b : Bool,
        (Evasive f (setCell (setCell B u false) w b) ((V.erase u).erase w) ↔
          Evasive f (setCell (setCell B w false) u b) ((V.erase w).erase u)) := by
      intro b
      have hdW := distinct_erase (distinct_erase hd u) w
      have hne : (V.erase u).erase w ≠ [] := by
        intro he; have := List.length_erase_of_mem hwU; rw [he] at this; simp at this; omega
      have hdW' := distinct_erase (distinct_erase hd w) u
      have hne' : (V.erase w).erase u ≠ [] := by rwa [List.erase_comm]
      have huN : u ∉ (V.erase u).erase w := fun m =>
        not_mem_erase_self hd u (List.mem_of_mem_erase m)
      have hwN : w ∉ (V.erase u).erase w := not_mem_erase_self (distinct_erase hd u) w
      constructor
      · intro hE
        have c := cert_congr_base f (ev_cert hne hE) (setCell (setCell B w false) u b) (by
          intro x hx
          apply orpair_congr h
          · intro q hqu hqw
            by_cases hq : q ∈ (V.erase u).erase w
            · simp [hq]
            · rw [hx q hq]; simp [hq, setCell, hqu, hqw]
          · rw [hx u huN, hx w hwN]; simp [huN, hwN, setCell, huw, Ne.symm huw])
        rw [List.erase_comm] at c; exact cert_ev c
      · intro hE
        rw [List.erase_comm] at hE
        have c := cert_congr_base f (ev_cert hne hE) (setCell (setCell B u false) w b) (by
          intro x hx
          apply orpair_congr h
          · intro q hqu hqw
            by_cases hq : q ∈ (V.erase u).erase w
            · simp [hq]
            · rw [hx q hq]; simp [hq, setCell, hqu, hqw]
          · rw [hx u huN, hx w hwN]; simp [huN, hwN, setCell, huw, Ne.symm huw])
        exact cert_ev c
    constructor
    · intro hL v hv
      have hvw : v ≠ w := fun e => not_mem_erase_self hd w (e ▸ hv)
      have hvV : v ∈ V := List.mem_of_mem_erase hv
      by_cases hvu : v = u
      · subst hvu
        obtain ⟨b, hb⟩ := hL w hwU
        exact ⟨b, (cross b).mp hb⟩
      · obtain ⟨b, hb⟩ := hL v ((List.mem_erase_of_ne hvu).mpr hvV)
        exact ⟨b, (other v hvV hvu hvw b).mp hb⟩
    · intro hR v hv
      have hvu : v ≠ u := fun e => not_mem_erase_self hd u (e ▸ hv)
      have hvV : v ∈ V := List.mem_of_mem_erase hv
      by_cases hvw : v = w
      · subst hvw
        obtain ⟨b, hb⟩ := hR u huW
        exact ⟨b, (cross b).mpr hb⟩
      · obtain ⟨b, hb⟩ := hR v ((List.mem_erase_of_ne hvw).mpr hvV)
        exact ⟨b, (other v hvV hvu hvw b).mpr hb⟩

/-- Exact `or`-pair reduction. If `f` reads `u` and `w` only through `x u || x w`, a subcube holding
both is evasive exactly when its white face of `u` is. -/
theorem orpair_evasive_iff (h : OrPair f u w) {B : Int → Bool} {V : List Int}
    (hd : DistinctList V) (hu : u ∈ V) (hw : w ∈ V) :
    Evasive f B V ↔ Evasive f (setCell B u false) (V.erase u) := by
  refine ⟨orpair_white_of_evasive h hd hu hw, ?_⟩
  have key : ∀ (m : Nat) (B : Int → Bool) (V : List Int), V.length = m + 2 → DistinctList V →
      u ∈ V → w ∈ V → Evasive f (setCell B u false) (V.erase u) → Evasive f B V := by
    intro m
    induction m with
    | zero =>
      intro B V hl hd hu hw hE
      refine evasive_of_faces f hd (by omega) (fun v hv => ?_)
      by_cases hvu : v = u
      · subst hvu; exact ⟨false, hE⟩
      by_cases hvw : v = w
      · subst hvw; exact ⟨false, (orpair_swap h 0 B V hl hd hu hw).mp hE⟩
      have := three_le hv hu hw hvu hvw h.1; omega
    | succ m ih =>
      intro B V hl hd hu hw hE
      refine evasive_of_faces f hd (by omega) (fun v hv => ?_)
      by_cases hvu : v = u
      · subst hvu; exact ⟨false, hE⟩
      by_cases hvw : v = w
      · subst hvw; exact ⟨false, (orpair_swap h (m + 1) B V hl hd hu hw).mp hE⟩
      have hvU : v ∈ V.erase u := (List.mem_erase_of_ne hvu).mpr hv
      have lu := List.length_erase_of_mem hu
      obtain ⟨b, hb⟩ := (evasive_iff_faces (distinct_erase hd u) (by omega)).mp hE v hvU
      refine ⟨b, ih (setCell B v b) (V.erase v) (by rw [List.length_erase_of_mem hv]; omega)
        (distinct_erase hd v) ((List.mem_erase_of_ne (Ne.symm hvu)).mpr hu)
        ((List.mem_erase_of_ne (Ne.symm hvw)).mpr hw) ?_⟩
      rw [setCell_comm' B b false hvu, List.erase_comm]
      exact hb
  intro hE
  have hwU : w ∈ V.erase u := (List.mem_erase_of_ne (Ne.symm h.1)).mpr hw
  have l1 := List.length_erase_of_mem hu
  have l2 := List.length_pos_of_mem hwU
  exact key (V.length - 2) B V (by omega) hd hu hw hE

end OrPair

/-- For `1 ≤ n` the center cell reads `x (n - 1)` and `x n` only through their `or`: `evol_east_or_collapse` at
`c = 0`, stated as an `OrPair`. -/
private theorem orpair_evol (n : Nat) (hn : 1 ≤ n) :
    OrPair (fun x => evol x n 0) ((n : Int) - 1) (n : Int) := by
  refine ⟨by omega, fun x => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := evol_east_or_collapse m x 0
  have e1 : (0 : Int) + m = ((m + 1 : Nat) : Int) - 1 := by omega
  have e2 : ((m + 1 : Nat) : Int) - 1 + 1 = ((m + 1 : Nat) : Int) := by omega
  rw [e1, e2] at h
  exact h

private theorem mem_erase_d {l : List Int} (hd : DistinctList l) {a q : Int} :
    q ∈ l.erase a ↔ q ≠ a ∧ q ∈ l :=
  List.Nodup.mem_erase_iff (distinct_nodup hd)

/-- Evasiveness only depends on the cells of a duplicate-free list, not on their order. -/
private theorem evasive_mem {f : (Int → Bool) → Bool} {B : Int → Bool} {V V' : List Int}
    (hd : DistinctList V) (hd' : DistinctList V') (h : ∀ q, q ∈ V ↔ q ∈ V')
    (hE : Evasive f B V) : Evasive f B V' := by
  intro T hT
  have := hE T (fun x hx => hT x (fun q hq => hx q (fun m => hq ((h q).mp m))))
  rwa [(perm_of_mem hd hd' h).length_eq] at this

private theorem left_evasive_iff_ne (n : Nat) {B : Int → Bool} {V : List Int} (hd : DistinctList V)
    (h0 : -(n : Int) ∈ V) (hne : V.erase (-(n : Int)) ≠ []) :
    Evasive (fun x => evol x n 0) B V ↔
      Evasive (fun x => evol x n 0) (setCell B (-(n : Int)) false) (V.erase (-(n : Int))) := by
  have hdE := distinct_erase hd (-(n : Int))
  have hnE := not_mem_erase_self hd (-(n : Int))
  constructor
  · intro hE
    exact cert_ev (cert_corner n (ev_cert (List.ne_nil_of_mem h0) hE) h0 hne false)
  · intro hE
    have c := corner_lift n (ev_cert hne hE) (by simp [setCell]) hnE hne
    have c2 := cert_base _ c B (fun q hq => by
      have : q ≠ -(n : Int) := fun e => hq (e ▸ List.mem_cons_self)
      simp [setCell, this])
    refine evasive_mem (.cons hnE hdE) hd (fun q => ?_) (cert_ev c2)
    rw [List.mem_cons, mem_erase_d hd]
    by_cases hq : q = -(n : Int)
    · subst hq; simp [h0]
    · simp [hq]

/-- The left corner, exactly: on any subcube whose duplicate-free list holds `x (-n)`, evasiveness is that of the
face with `x (-n)` white. The converse of `corner_lift`. -/
theorem left_evasive_iff (n : Nat) {B : Int → Bool} {V : List Int} (hd : DistinctList V)
    (h0 : -(n : Int) ∈ V) :
    Evasive (fun x => evol x n 0) B V ↔
      Evasive (fun x => evol x n 0) (setCell B (-(n : Int)) false) (V.erase (-(n : Int))) := by
  by_cases hne : V.erase (-(n : Int)) = []
  · have hV : V = [-(n : Int)] := by
      have l := List.length_erase_of_mem h0
      rw [hne] at l
      match V, h0 with
      | [a], h => simp at h; simp [h]
      | [], h => simp at h
      | _ :: _ :: _, _ => simp at l
    subst hV
    rw [hne]
    constructor
    · intro _ T _; simp
    · intro _ T hT
      simp only [List.length_cons, List.length_nil]
      cases T with
      | branch v l r => simp [DTree.depth]
      | leaf c =>
        have e0 := hT (setCell B (-(n : Int)) false) (by intro q hq; simp at hq; simp [setCell, hq])
        have e1 := hT (setCell B (-(n : Int)) true) (by intro q hq; simp at hq; simp [setCell, hq])
        have fl := (corner_flip n (setCell B (-(n : Int)) false) n 0).2 (by omega)
        have s1 : setCell (setCell B (-(n : Int)) false) (-(n : Int)) true = setCell B (-(n : Int)) true := by
          funext q; by_cases hq : q = -(n:Int) <;> simp [setCell, hq]
        have s0 : setCell (setCell B (-(n : Int)) false) (-(n : Int)) false = setCell B (-(n : Int)) false := by
          funext q; by_cases hq : q = -(n:Int) <;> simp [setCell, hq]
        rw [s1, s0] at fl
        simp only [DTree.eval] at e0 e1
        rw [← e0, ← e1] at fl
        cases c <;> simp at fl
  · exact left_evasive_iff_ne n hd h0 hne

/-- The three edge cells, exactly. Let `1 ≤ n`. On any subcube, around any base, whose duplicate-free list
holds `-n`, `n - 1` and `n`, the center cell is evasive exactly when it is evasive on the face with
`x (-n)` and `x (n - 1)` white. -/
theorem edge_evasive_iff (n : Nat) (hn : 1 ≤ n) {B : Int → Bool} {V : List Int} (hd : DistinctList V)
    (h0 : -(n : Int) ∈ V) (h1 : (n : Int) - 1 ∈ V) (h2 : (n : Int) ∈ V) :
    Evasive (fun x => evol x n 0) B V ↔
      Evasive (fun x => evol x n 0) (setCell (setCell B ((n : Int) - 1) false) (-(n : Int)) false)
        ((V.erase ((n : Int) - 1)).erase (-(n : Int))) := by
  have hd1 := distinct_erase hd ((n : Int) - 1)
  rw [orpair_evasive_iff (orpair_evol n hn) hd h1 h2]
  exact left_evasive_iff n hd1 ((mem_erase_d hd).mpr ⟨by omega, h0⟩)

/-- The full cone. For `1 ≤ n` the center cell is evasive on its `2 n + 1` cells exactly when it is evasive on
the `2 n - 1` cells left after setting `x (-n)` and `x (n - 1)` white. -/
private theorem cone_evasive_iff_reduced (n : Nat) (hn : 1 ≤ n) :
    Evasive (fun x => evol x n 0) (fun _ => false) (coneVarsDesc (n : Int) (2 * n + 1)) ↔
      Evasive (fun x => evol x n 0) (fun _ => false)
        (((coneVarsDesc (n : Int) (2 * n + 1)).erase ((n : Int) - 1)).erase (-(n : Int))) := by
  have e : setCell (setCell (fun _ : Int => false) ((n : Int) - 1) false) (-(n : Int)) false =
      fun _ => false := by funext q; simp [setCell]
  have := edge_evasive_iff n hn (B := fun _ => false) (distinct_coneVarsDesc (n : Int) (2 * n + 1))
    ((mem_cone n _).mpr (by omega)) ((mem_cone n _).mpr (by omega)) ((mem_cone n _).mpr (by omega))
  rwa [e] at this

/-- For `1 ≤ n`, a certificate on the `2 n - 1` cells of the cone other than `x (-n)` and `x (n - 1)`, with those two
white, shows that every decision tree computing `evol · n 0` has depth at least `2 n + 1`. -/
theorem evasive_of_cert_reduced (n : Nat) (hn : 1 ≤ n)
    (h : Cert (fun x => evol x n 0) (fun _ => false)
      (((coneVarsDesc (n : Int) (2 * n + 1)).erase ((n : Int) - 1)).erase (-(n : Int)))) :
    ∀ T : DTree, (∀ x, T.eval x = evol x n 0) → 2 * n + 1 ≤ T.depth := by
  intro T hT
  have := (cone_evasive_iff_reduced n hn).mpr (cert_ev h) T (fun x _ => hT x)
  rwa [coneVarsDesc_length'] at this

/-- Conditional criterion in signed-sum form, the form that can be evaluated at a given `n` (`fastSigned`).
Let `2 ≤ n`, and let `R` be the `2 n - 1` cells of the cone other than `x (-n)` and `x (n - 1)`. If every cell `v`
of `R` has a color for which the signed sum over the other `2 n - 2` cells of `R`, with `x (-n)` and `x (n - 1)`
white, is not zero, then every decision tree computing `evol · n 0` has depth at least `2 n + 1`. Where
`rule30Delta n ≠ 0` the kit's signed-sum test already gives this; the criterion is for the `n` where
`rule30Delta n = 0` (by computation, not proved here, `n = 14` is such an `n`). -/
theorem rescue_evasive (n : Nat) (hn : 2 ≤ n)
    (h : ∀ v, v ∈ ((coneVarsDesc (n : Int) (2 * n + 1)).erase ((n : Int) - 1)).erase (-(n : Int)) →
      ∃ a : Bool, signedSubcubeSum (setCell (fun _ => false) v a)
        ((((coneVarsDesc (n : Int) (2 * n + 1)).erase ((n : Int) - 1)).erase (-(n : Int))).erase v)
        (fun x => evol x n 0) ≠ 0) :
    ∀ T : DTree, (∀ x, T.eval x = evol x n 0) → 2 * n + 1 ≤ T.depth := by
  classical
  have hC := distinct_coneVarsDesc (n : Int) (2 * n + 1)
  have hd := distinct_erase (distinct_erase hC ((n : Int) - 1)) (-(n : Int))
  have l1 := List.length_erase_of_mem ((mem_cone n ((n : Int) - 1)).mpr (by omega))
  have l2 := List.length_erase_of_mem (l := (coneVarsDesc (n : Int) (2 * n + 1)).erase ((n : Int) - 1))
    (a := -(n : Int)) ((mem_erase_d hC).mpr ⟨by omega, (mem_cone n _).mpr (by omega)⟩)
  rw [coneVarsDesc_length'] at l1
  refine evasive_of_cert_reduced n (by omega)
    (.split (fun v => decide (signedSubcubeSum (setCell (fun _ => false) v true)
      ((((coneVarsDesc (n : Int) (2 * n + 1)).erase ((n : Int) - 1)).erase (-(n : Int))).erase v)
        (fun x => evol x n 0) ≠ 0)) hd (by omega) (fun v hv => ?_))
  refine .sum (distinct_erase hd v) ?_
  obtain ⟨a, ha⟩ := h v hv
  by_cases ht : signedSubcubeSum (setCell (fun _ => false) v true)
      ((((coneVarsDesc (n : Int) (2 * n + 1)).erase ((n : Int) - 1)).erase (-(n : Int))).erase v)
        (fun x => evol x n 0) ≠ 0
  · simp [ht]
  · cases a
    · simpa [ht] using ha
    · exact absurd ha ht

end Ruliology.CellularAutomata.Rule30EvasivenessRescue
