module

public import Ruliology.CellularAutomata.Rule30HorizontalDiversity
public import Ruliology.CellularAutomata.Rule30LeftUnbounded
public import Ruliology.CellularAutomata.Rule30Window
public import Ruliology.CellularAutomata.Rule30Diagonals
public import Ruliology.CellularAutomata.Rule30CenterRuns
public import Ruliology.CellularAutomata.Rule30MaskedJen
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Stronger horizontal vocabulary bounds for the Rule 30 singleton

For the single black cell, let `H(w)` count the distinct words on sites
`0,-1,...,-w` over all ages. This module improves the catalog bound
`H(w) ≥ w + ⌊w/39⌋ + 1` of `Rule30HorizontalDiversityBounds` to
`H(w) ≥ w + ⌊6w/59⌋ + 1`, with an explicit finite-age sample of that size
by age `w + 8⌊6w/59⌋`. It also records a cofinal coefficient `117/100` on
proportional width bands and an unbounded fresh-initial-segment property.

Method: at a first repeat, ordinary and lagged disagreement fronts date earlier
copies; a short-lag repair at the first ordinary-front failure samples up to four
disjoint age intervals. The bands use rigidity of black-slab collision ages.
Fresh ages invert Rule 30 westward from settled white and black diagonals.

Original submission: [R30-20261128-f03004](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261128-f03004).
Prior art for the weaker linear bound: Dusty Galindo with OpenAI Codex
(GPT-6.2 Astra), [R30-20261125-70fb8c](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261125-70fb8c).
Mathematics and Lean proofs by Mateo Molina with OpenAI Codex (GPT-6.2 Astra);
chartered with ChatGPT (GPT-6.2 Sol); reviewed and assembled by Claude Code
(Claude Opus 5.5). Catalog integration by Grok (Cursor).
-/
@[expose] public section

/-!
# First returns and the spatial vocabulary of the Rule 30 singleton

The row, language, moving fronts and the front first-visit theorem are from the
Rule 30 Prize Kit. We keep the entire initial run of fresh words before the
first return. With a return at offset b, only k-b more increments are needed.
-/

namespace Ruliology.CellularAutomata.Rule30HorizontalVocabulary

open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals
open Rule30HorizontalDiversity Rule30HorizontalDiversity.Lower

def Fresh (w t : Nat) : Prop := ∀ s < t, row w s ≠ row w t

theorem least {P : Nat → Prop} (ex : ∃ n, P n) :
    ∃ n, P n ∧ ∀ i < n, ¬P i := by
  obtain ⟨n, hn⟩ := ex
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ i < n, P i
    · obtain ⟨i, hi, hp⟩ := h
      exact ih i hi hp
    · exact ⟨n, hn, fun i hi hp => h ⟨i, hi, hp⟩⟩

theorem readRow {w a b : Nat} (eq : row w a = row w b)
    (i : Int) (lo : -(w : Int) ≤ i) (hi : i ≤ 0) : cell a i = cell b i := by
  have bits : ∀ j, j < w+1 → cell a (-(j : Int)) = cell b (-(j : Int)) := by
    simpa [row, List.map_inj_left] using eq
  simpa only [show -(((-i).toNat : Nat) : Int) = i by omega] using
    bits (-i).toNat (by omega)

end Ruliology.CellularAutomata.Rule30HorizontalVocabulary

/-! Count spatial splits after discarding the center-side causal boundary.
All hypotheses on the paired snapshots are at their starting ages. -/
namespace Ruliology.CellularAutomata.Rule30HorizontalVocabulary

open Ruliology.CellularAutomata Rule30Jen Rule30HorizontalDiversity

def bit (t j : Nat) : Bool := cell t (-(j : Int))
def Agree (a d t u : Nat) : Prop := ∀ j, a ≤ j → j < d → bit t j = bit u j
end Ruliology.CellularAutomata.Rule30HorizontalVocabulary

/-! Spatial vocabulary which survives the deletion of every finite initial
segment. The counting input is Morse–Hedlund on a temporal column, applied
to whichever of two adjacent interior sites is aperiodic by Jen's theorem. -/
namespace Ruliology.CellularAutomata.Rule30HorizontalVocabulary

open Ruliology.CellularAutomata Rule30Jen Rule30HorizontalDiversity
def Recurrent (w : Nat) (word : List Bool) : Prop :=
  ∀ T, ∃ t, T ≤ t ∧ row w t = word

noncomputable def recurrentWords (w : Nat) : List (List Bool) := by
  classical exact (language w).filter (fun v => decide (Recurrent w v))

theorem mem_recurrent {w v} : v ∈ recurrentWords w ↔ Recurrent w v := by
  classical
  simp only [recurrentWords, List.mem_filter, decide_eq_true_eq]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨t, _, eq⟩ := h 0
  exact mem_language.mpr ⟨t, eq⟩

theorem recurrent_cutoff (w : Nat) : ∃ T, ∀ t ≥ T, Recurrent w (row w t) := by
  have cutoff (L : List (List Bool)) : ∃ T, ∀ t ≥ T, row w t ∈ L → Recurrent w (row w t) := by
    induction L with
    | nil => exact ⟨0, by simp⟩
    | cons v vs ih =>
      obtain ⟨T, tail⟩ := ih
      by_cases rec : Recurrent w v
      · exact ⟨T, fun t ht h => (List.mem_cons.mp h).elim (fun e => e ▸ rec) (tail t ht)⟩
      · obtain ⟨B, gone⟩ := Classical.not_forall.mp rec
        refine ⟨max T B, fun t ht h => ?_⟩
        rcases List.mem_cons.mp h with eq | mem
        · exact False.elim (gone ⟨t, by omega, eq⟩)
        · exact tail t (by omega) mem
  obtain ⟨T, bound⟩ := cutoff (language w)
  exact ⟨T, fun t ht => bound t ht (mem_language.mpr ⟨t, rfl⟩)⟩

end Ruliology.CellularAutomata.Rule30HorizontalVocabulary

/-! The prefix tree for all-age or cofinally recurrent centered spatial words.
No closure under spatial translation is used. Width w includes w+1 cells. -/
namespace Ruliology.CellularAutomata.Rule30HorizontalVocabulary.Tree
open Ruliology.CellularAutomata Rule30Jen Rule30HorizontalDiversity

abbrev Word := List Bool

noncomputable def words (recur : Bool) (w : Nat) : List Word :=
  if recur then recurrentWords w else language w

private theorem binary_unique (n : Nat) : (binaryWords n).Nodup := by
  induction n with
  | zero => simp [binaryWords]
  | succ n ih =>
    simp only [binaryWords, List.nodup_append]
    exact ⟨List.pairwise_map.mpr (ih.imp (fun ne eq => ne (List.cons.inj eq).2)),
      List.pairwise_map.mpr (ih.imp (fun ne eq => ne (List.cons.inj eq).2)),
      by rintro a ha b hb eq; obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
         obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb; cases eq⟩

theorem words_unique (rec : Bool) (w : Nat) : (words rec w).Nodup := by
  have nd : (language w).Nodup := List.Pairwise.filter _ (binary_unique _)
  cases rec with
  | false => exact nd
  | true => exact List.Pairwise.filter _ nd

end Ruliology.CellularAutomata.Rule30HorizontalVocabulary.Tree

/-! Uniform unbounded additive improvement of the previous first-visit
bound. The local front and sampling arguments below refine the documented
SpatialVocabulary proof. A permanently black edge diagonal is the second
ingredient and constrains the lag when the first return is near the edge. -/
namespace Ruliology.CellularAutomata.Rule30HorizontalVocabulary.FirstSurplus
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals
open Rule30HorizontalDiversity Rule30HorizontalDiversity.Lower

private theorem freshToEdge_CampaignFirstSurplus (w t : Nat) (ht : t ≤ w) : Fresh w t := by
  intro s hs eq
  have hit := readRow eq (-(t : Int)) (by omega) (by omega)
  rw [cell_eq_false_of_lt s _ (by omega), cell_left_edge] at hit
  contradiction

/-- Locate the first marked depth outside a blank window, using the singleton's edge. -/
theorem markedDepth {lag t w b r}
    (edge : probe lag t (-((w+b : Nat) : Int)) = true)
    (blank : ∀ i, -(w : Int) ≤ i → i ≤ r → probe lag t i = false)
    (room : -(w : Int) ≤ r) :
    ∃ j : Nat, 0 < j ∧ j ≤ b ∧ Front lag t (-(w : Int) - j) r := by
  let marked := fun j : Nat => probe lag t (-(w : Int) - j) = true
  have last : marked b := by
    simpa only [marked, show -(w : Int) - (b : Int) = -((w+b : Nat) : Int) by omega] using edge
  obtain ⟨j, hj, minimal⟩ := least (P := marked) ⟨b, last⟩
  have positive : j ≠ 0 := by
    rintro rfl
    have zero := blank (-(w : Int)) (by omega) room
    simp [marked, zero] at hj
  refine ⟨j, by omega, Nat.le_of_not_gt (fun h => minimal b h last), hj, ?_⟩
  intro i lo hi
  by_cases inside : -(w : Int) ≤ i
  · exact blank i inside hi
  · let d := (-(w : Int) - i).toNat
    have hd : d < j := by dsimp [d]; omega
    have pos : -(w : Int) - (d : Int) = i := by dsimp [d]; omega
    exact Bool.eq_false_iff.mpr (fun h => minimal d hd (by simpa [marked, pos] using h))

theorem repair_with_slack {w k b s : Nat} (_base : 4*k ≤ w)
    (slack : w+b-s ≤ 4*k → 4*(w+b-s)+4*k ≤ w+b) (hb : b ≤ k)
    (hs : s < w+b) (same : row w s = row w (w+b)) :
    ∃ j, 0 < j ∧ j ≤ b ∧ ∀ x, b+x ≤ k → Fresh w (w+b+j+x) := by
  let p := w+b-s
  have back : s+p = w+b := by dsimp [p]; omega
  by_cases small : p ≤ 4*k
  · have budget := slack small
    have edge : probe (some p) s (-((w+b : Nat) : Int)) = true := by
      simp only [probe, back, cell_left_edge, cell_eq_false_of_lt s _ (by omega : -((w+b : Nat) : Int) < -(s : Int))]
      decide
    have clear (i : Int) (lo : -(w : Int) ≤ i) (hi : i ≤ 0) : probe (some p) s i = false := by
      simp [probe, back, readRow same i lo hi]
    obtain ⟨j, pos, jb, front⟩ := markedDepth edge clear (by omega)
    refine ⟨j, pos, jb, ?_⟩
    intro x hx
    have step := first_visit (w := w) front (j+p+x) (by omega) (by simp [radius]; omega)
      (by simp [radius]; omega) (by simp [radius]; omega) (by omega)
    simpa only [Fresh, show s+(j+p+x) = w+b+j+x by omega] using step
  · have edge : probe none (w+b) (-((w+b : Nat) : Int)) = true := cell_left_edge _
    have clear (i : Int) (lo : -(w : Int) ≤ i) (hi : i ≤ -(s : Int)-1) :
        probe none (w+b) i = false := by
      rw [probe, ←readRow same i lo (by omega)]
      exact cell_eq_false_of_lt s _ (by omega)
    obtain ⟨j, pos, jb, front⟩ := markedDepth edge clear (by dsimp [p] at small; omega)
    refine ⟨j, pos, jb, ?_⟩
    intro x hx
    have step := first_visit (w := w) front (j+x) (by omega) (by simp [radius]; omega)
      (by simp [radius]; omega) (by simp [radius]; omega) (by omega)
    simpa only [Fresh, Nat.add_assoc] using step

theorem runs_of_repair (w k : Nat) (repair : ∀ b ≤ k, ∀ s < w+b, row w s=row w (w+b) →
      ∃ j, 0<j ∧ j≤b ∧ ∀ x, b+x≤k → Fresh w (w+b+j+x)) :
    ∃ b ≤ k, ∃ j ≤ b, (∀ t < w+b, Fresh w t) ∧
      ∀ x, b+x ≤ k → Fresh w (w+b+j+x) := by
  let repeats := fun b => ∃ s < w+b, row w s = row w (w+b)
  by_cases ex : ∃ b, b ≤ k ∧ repeats b
  · obtain ⟨b, ⟨hb, s, hs, eq⟩, minimal⟩ := least ex
    obtain ⟨j, _, jb, late⟩ := repair b hb s hs eq
    refine ⟨b, hb, j, jb, ?_, late⟩
    intro t ht
    by_cases he : t ≤ w
    · exact freshToEdge_CampaignFirstSurplus w t he
    · intro s hs eq
      have clock : w+(t-w) = t := by omega
      exact minimal (t-w) (by omega) ⟨by omega, by simpa [repeats, clock] using (show ∃ s < t, row w s = row w t from ⟨s, hs, eq⟩)⟩
  · refine ⟨0, by omega, 0, by omega, fun t ht => freshToEdge_CampaignFirstSurplus w t (by omega), ?_⟩
    intro x hx s hs eq
    exact ex ⟨x, by omega, s, by simpa using hs, by simpa using eq⟩

/-- At least w+k+1 different singleton words occur by age w+2k inclusive. -/
theorem sample_of_repair (w k : Nat) (repair : ∀ b ≤ k, ∀ s < w+b, row w s=row w (w+b) →
      ∃ j, 0<j ∧ j≤b ∧ ∀ x, b+x≤k → Fresh w (w+b+j+x)) :
    ∃ ages : List Nat, ages.length = w+k+1 ∧ (∀ t ∈ ages, t ≤ w+2*k) ∧
      (ages.map (row w)).Nodup := by
  obtain ⟨b, hb, j, hj, early, late⟩ := runs_of_repair w k repair
  let age (i : Nat) := if i < w+b then i else i+j
  have fresh {i : Nat} (hi : i < w+k+1) : Fresh w (age i) := by
    by_cases h : i < w+b
    · simpa [age, h] using early i h
    · simpa only [age, ite_eq_right h, show w+b+j+(i-(w+b)) = i+j by omega] using
        late (i-(w+b)) (by omega)
  have inc {i l : Nat} (lt : i < l) : age i < age l := by
    dsimp [age]; split <;> split <;> omega
  refine ⟨(List.range (w+k+1)).map age, by simp, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    have bound := List.mem_range.mp hi
    dsimp [age]; split <;> omega
  · rw [List.map_map]
    apply Rule30Jen.nodup_map_of_inj _ List.nodup_range
    intro i hi l hl eq
    by_cases h : i < l
    · exact False.elim (fresh (List.mem_range.mp hl) _ (inc h) eq)
    by_cases h' : l < i
    · exact False.elim (fresh (List.mem_range.mp hi) _ (inc h') eq.symm)
    omega

end Ruliology.CellularAutomata.Rule30HorizontalVocabulary.FirstSurplus

/-! The ordinary and lagged fronts created by one long return are
simultaneously visible. The first locates the age of a potential copy.
The second rules out every copy in that age range. -/
namespace Ruliology.CellularAutomata.Rule30HorizontalVocabulary.TwinRepair
open Ruliology.CellularAutomata Rule30Jen Rule30HorizontalDiversity Rule30HorizontalDiversity.Lower

theorem cone {w a b : Nat} (same : row w a=row w b) (d : Nat) {i : Int}
    (lo : -(w:Int)+d≤ i) (hi : i≤ -(d:Int)) : cell (a+d) i=cell (b+d) i := by
  induction d generalizing i with
  | zero => exact readRow same _ (by omega) (by omega)
  | succ d ih =>
    change rule (cell (a+d) (i-1)) (cell (a+d) i) (cell (a+d) (i+1))=_
    rw [ih (i:=i-1) (by omega) (by omega),ih (i:=i) (by omega) (by omega),
      ih (i:=i+1) (by omega) (by omega)]
    rfl

theorem twin_fronts {w b s : Nat} (early : s<w) (same : row w s=row w (w+b)) :
    ∃ j, 0<j ∧ j≤b ∧ Front none (w+b) (-(w:Int)-j) (-(s:Int)-1) ∧
      Front (some (w+b-s)) s (-(w:Int)-j) 0 := by
  let p := w+b-s
  have back : s+p=w+b := by dsimp [p]; omega
  have edge : probe none (w+b) (-((w+b : Nat) : Int))=true := cell_left_edge _
  have clear (i : Int) (lo : -(w:Int)≤ i) (hi : i≤ -(s:Int)-1) :
      probe none (w+b) i=false := by
    rw [probe,←readRow same i lo (by omega)]
    exact cell_eq_false_of_lt s _ (by omega)
  obtain ⟨j,pos,jb,raw⟩ := FirstSurplus.markedDepth edge clear (by omega)
  refine ⟨j,pos,jb,raw,?_,?_⟩
  · change xor (cell s _) (cell (s+p) _)=true
    rw [back,cell_eq_false_of_lt s _ (by omega)]
    simpa [probe] using raw.1
  · intro i lo hi
    change xor (cell s i) (cell (s+p) i)=false
    rw [back]
    by_cases inside : -(w:Int)≤ i
    · rw [readRow same i inside hi]; simp
    · have off := raw.2 i lo (by omega)
      change cell (w+b) i=false at off
      rw [off,cell_eq_false_of_lt s _ (by omega)]
      rfl

/-- Only the short propagation inequality remains when an ordinary front
forbids the candidate age to precede the lagged front's point of origin. -/
theorem twin_fresh {w b s j x : Nat} (early : s<w) (pos : 0<j)
    (raw : Front none (w+b) (-(w:Int)-j) (-(s:Int)-1))
    (lag : Front (some (w+b-s)) s (-(w:Int)-j) 0)
    (rawSpace : b+j+2*x<w+b-s) (lagSpace : j+2*(w+b-s)+2*x≤w) :
    Fresh w (w+b+j+x) := by
  let p := w+b-s
  let u := w+b+j+x
  let f : Int := -(w:Int)+p+x
  have back : s+p=w+b := by dsimp [p]; omega
  have now : s+(j+p+x)=u := by dsimp [u]; omega
  have rc := (propagate raw (j+x) (by omega)).1
  have black : cell u (-(w:Int)+x)=true := by
    simpa only [probe,u,show (w+b)+(j+x)=w+b+j+x by omega,
      show -(w:Int)-j+((j+x:Nat):Int)= -(w:Int)+x by omega] using rc
  have mark := (propagate lag (j+p+x) (by dsimp [p]; omega)).1
  have obs : probe (some p) u f=true := by
    simpa only [now,f,show -(w:Int)-j+((j+p+x:Nat):Int)= -(w:Int)+p+x by omega] using mark
  intro z zu eq
  change row w z=row w u at eq
  change z<u at zu
  have physical := (readRow eq (-(w:Int)+x) (by omega) (by omega)).trans black
  have zs : s≤z := by
    have h := Classical.byContradiction fun h : ¬s≤z => by
      rw [cell_eq_false_of_lt z _ (by omega)] at physical
      exact Bool.noConfusion physical
    exact h
  have sameProbe : probe (some p) z f=probe (some p) u f := by
    simp only [probe,readRow eq f (by dsimp [f]; omega) (by dsimp [f,p]; omega),
      cone eq p (i:=f) (by dsimp [f]; omega) (by dsimp [f,p]; omega)]
  have prior := propagate lag (z-s) (by dsimp [u,p] at *; omega)
  rw [Nat.add_sub_of_le zs] at prior
  have missing := prior.2 f (by dsimp [f,p,u] at *; omega) (by dsimp [f,p,u] at *; omega)
  exact Bool.noConfusion ((sameProbe.trans obs).symm.trans missing)

/-- One skipped interval of length at most k suffices for all widths with
12k≤w. The sample is realized by age w+2k. -/
theorem twin_repair {w k : Nat} (space : 12*k≤w) : ∀ b≤k, ∀ s<w+b, row w s=row w (w+b) →
    ∃ j, 0<j ∧ j≤b ∧ ∀ x, b+x≤k → Fresh w (w+b+j+x) := by
  intro b bk s hs same
  by_cases short : w+b-s≤2*k
  · exact FirstSurplus.repair_with_slack (by omega) (fun _ => by omega) bk hs same
  by_cases long : 4*k<w+b-s
  · exact FirstSurplus.repair_with_slack (by omega) (fun h => by omega) bk hs same
  have early : s<w := by omega
  obtain ⟨j,pos,jb,raw,lag⟩ := twin_fronts early same
  exact ⟨j,pos,jb,fun x hx => twin_fresh early pos raw lag (by omega) (by omega)⟩

theorem twin_sample {w k : Nat} (space : 12*k≤w) :
    ∃ ages : List Nat, ages.length=w+k+1 ∧ (∀ t∈ages,t≤w+2*k) ∧ (ages.map (row w)).Nodup := by
  apply FirstSurplus.sample_of_repair
  exact twin_repair space

end Ruliology.CellularAutomata.Rule30HorizontalVocabulary.TwinRepair

/-! A failed fresh age at an ordinary moving black front has a shorter
return than the first collision. A second repair at that age preserves
all previously counted ages on both sides of the first gap. -/
namespace Ruliology.CellularAutomata.Rule30HorizontalVocabulary.SecondRepair
open Ruliology.CellularAutomata Rule30Jen Rule30HorizontalDiversity Rule30HorizontalDiversity.Lower

private def skip (cut gap i : Nat) := if i<cut then i else i+gap

private theorem skip_mono {i l : Nat} (il : i<l) (cut gap : Nat) : skip cut gap i<skip cut gap l := by
  dsimp [skip]; split <;> split <;> omega

theorem fresh_edge {w t : Nat} (within : t≤w) : Fresh w t := by
  intro s hs eq
  have h := readRow eq (-(t:Int)) (by omega) (by omega)
  rw [cell_eq_false_of_lt s _ (by omega),cell_left_edge] at h
  contradiction

theorem raw_front {w b s k : Nat} (bk : b≤k) (far : 2*k<w+b-s)
    (same : row w s=row w (w+b)) :
    ∃ j, 0<j ∧ j≤b ∧ ∀ x, b+x≤k →
      cell (w+b+j+x) (-(w:Int)+x)=true := by
  have edge : probe none (w+b) (-((w+b : Nat) : Int))=true := cell_left_edge _
  have clear (i : Int) (lo : -(w:Int)≤ i) (hi : i≤ -(s:Int)-1) :
      probe none (w+b) i=false := by
    rw [probe,←readRow same i lo (by omega)]
    exact cell_eq_false_of_lt s _ (by omega)
  obtain ⟨j,pos,jb,front⟩ := FirstSurplus.markedDepth edge clear (by omega)
  refine ⟨j,pos,jb,fun x xk => ?_⟩
  have mark := (propagate front (j+x) (by omega)).1
  simpa only [probe,Nat.add_assoc,show -(w:Int)-j+((j+x:Nat):Int)= -(w:Int)+x by omega] using mark

theorem sample_map {w k bound : Nat} (age : Nat → Nat)
    (inc : ∀ i l, i<l → age i<age l)
    (fresh : ∀ i, i≤w+k → Fresh w (age i)) (times : ∀ i, i≤w+k → age i≤bound) :
    ∃ ages : List Nat, ages.length=w+k+1 ∧ (∀ t∈ages,t≤bound) ∧ (ages.map (row w)).Nodup := by
  refine ⟨(List.range (w+k+1)).map age,by simp,?_,?_⟩
  · intro t ht
    obtain ⟨i,ir,rfl⟩ := List.mem_map.mp ht
    have hi := List.mem_range.mp ir
    exact times i (by omega)
  · rw [List.map_map]
    apply Rule30Jen.nodup_map_of_inj _ List.nodup_range
    intro i hi l hl eq
    have hi' := List.mem_range.mp hi
    have hl' := List.mem_range.mp hl
    rcases Nat.lt_trichotomy i l with lt|e|gt
    · exact False.elim (fresh l (by omega) _ (inc i l lt) eq)
    · exact e
    · exact False.elim (fresh i (by omega) _ (inc l i gt) eq.symm)

theorem single {w k b j : Nat} (jb : j≤b) (bk : b≤k)
    (early : ∀ i<w+b, Fresh w i) (late : ∀ x, b+x≤k → Fresh w (w+b+j+x)) :
    ∃ ages : List Nat, ages.length=w+k+1 ∧ (∀ t∈ages,t≤w+4*k) ∧ (ages.map (row w)).Nodup := by
  apply sample_map (skip (w+b) j) (fun i l h => skip_mono h _ _)
  · intro i ik
    by_cases low : i<w+b
    · simpa [skip,low] using early i low
    · simpa only [skip,ite_eq_right low,show w+b+j+(i-(w+b))=i+j by omega] using late (i-(w+b)) (by omega)
  · intro i ik; dsimp [skip]; split <;> omega

end Ruliology.CellularAutomata.Rule30HorizontalVocabulary.SecondRepair

/-! A candidate copy of a lagged marker either lies before the source
with a new lag exceeding half the width, or contradicts the same marker
at a known earlier phase. At a second repair the long lag supplies an
ordinary marker, while the first lagged marker continues to advance. -/
namespace Ruliology.CellularAutomata.Rule30HorizontalVocabulary.PersistentRepair
open Ruliology.CellularAutomata Rule30Jen Rule30HorizontalDiversity Rule30HorizontalDiversity.Lower

/-- Any collision at a visible lagged front must have an earlier source
than the original collision and more than half the width in time lag. -/
theorem lag_escape {w b s j x z : Nat} (hs : s<w+b)
    (lag : Front (some (w+b-s)) s (-(w:Int)-j) 0)
    (space : j+2*(w+b-s)+2*x≤w) (lt : z<w+b+j+x)
    (same : row w z=row w (w+b+j+x)) : z<s ∧ w+j<2*(w+b+j+x-z) := by
  let p := w+b-s
  let u := w+b+j+x
  let f : Int := -(w:Int)+p+x
  have back : s+p=w+b := by dsimp [p]; omega
  have now : s+(j+p+x)=u := by dsimp [u]; omega
  change row w z=row w u at same
  change z<u at lt
  have obs (d : Nat) (room : j+2*p+2*x+2*d≤w) : probe (some p) (u+d) (f+d)=true := by
    have hit := (propagate lag (j+p+x+d) (by omega)).1
    simpa only [f,show s+(j+p+x+d)=u+d by omega,
      show -(w:Int)-j+((j+p+x+d:Nat):Int)= -(w:Int)+p+x+d by omega] using hit
  have copied (d : Nat) (room : j+2*p+2*x+2*d≤w) :
      probe (some p) (z+d) (f+d)=true := by
    have same0 := TwinRepair.cone same d (i:=f+d) (by dsimp [f]; omega) (by dsimp [f]; omega)
    have sameP := TwinRepair.cone same (d+p) (i:=f+d) (by dsimp [f]; omega) (by dsimp [f]; omega)
    have h := obs d room
    simpa only [probe,←same0,Nat.add_assoc,←sameP] using h
  have before : z<s := by
    apply Nat.lt_of_not_ge
    intro after
    have hit := copied 0 (by dsimp [p]; omega)
    simp only [Nat.add_zero,Int.natCast_zero,Int.add_zero] at hit
    have prev := propagate lag (z-s) (by dsimp [u,p] at *; omega)
    rw [Nat.add_sub_of_le after] at prev
    have clear := prev.2 f (by dsimp [f,u,p] at *; omega) (by dsimp [f,u,p] at *; omega)
    exact Bool.noConfusion (hit.symm.trans clear)
  refine ⟨before,Nat.lt_of_not_ge ?_⟩
  intro small
  have hit := copied (s-z) (by dsimp [p,u] at *; omega)
  rw [show z+(s-z)=s by omega] at hit
  have clear := lag.2 (f+(s-z:Nat)) (by dsimp [f,p]; omega) (by dsimp [f,p,u] at *; omega)
  exact Bool.noConfusion (hit.symm.trans clear)

end Ruliology.CellularAutomata.Rule30HorizontalVocabulary.PersistentRepair

/-! The short-lag argument can be used with an already counted prefix
of arbitrary length. Applying it at the first failure of an ordinary
front gives four disjoint increasing intervals of sampled first visits. -/
namespace Ruliology.CellularAutomata.Rule30HorizontalVocabulary.FourthRepair
open Ruliology.CellularAutomata Rule30Jen Rule30HorizontalDiversity Rule30HorizontalDiversity.Lower

def Tail (w K B : Nat) := ∃ v : Nat → Nat,
  (∀ i l, i<l → v i<v l) ∧ (∀ i, w+B≤v i) ∧
  ∀ y, B+y≤K → v y≤w+4*K ∧ Fresh w (v y)

private theorem one_tail {w K B j : Nat} (jB : j≤B) (_BK : B≤K)
    (good : ∀ y, B+y≤K → Fresh w (w+B+j+y)) : Tail w K B :=
  ⟨fun y => w+B+j+y,fun i l h => by dsimp; omega,fun i => by dsimp; omega,
    fun y hy => ⟨by dsimp; omega,good y hy⟩⟩

/-- A short lag furnishes a fresh tail independent of how many earlier
intervals have been saved. The precise budget retains the time offset B. -/
theorem short_tail {w K B s : Nat} (BK : B≤K) (hs : s<w+B) (same : row w s=row w (w+B))
    (cost : 8*K≤w) (short : w+B-s≤2*K) (reserve : 2*(w+B-s)+4*K+B≤w) : Tail w K B := by
  classical
  by_cases tiny : w+B-s≤K
  · obtain ⟨j,_,jb,late⟩ := FirstSurplus.repair_with_slack (by omega : 4*K≤w) (fun _ => by omega) BK hs same
    exact one_tail jb BK late
  obtain ⟨j,_,jb,_,lag⟩ := TwinRepair.twin_fronts (by omega : s<w) same
  by_cases next : ∃ x, B+x≤K ∧ ∃ z<w+B+j+x, row w z=row w (w+B+j+x)
  · obtain ⟨x,⟨xk,z,zl,eq⟩,mini⟩ := least next
    obtain ⟨_,long⟩ := PersistentRepair.lag_escape hs lag (by omega) zl eq
    have atTime : w+(B+j+x)=w+B+j+x := by omega
    obtain ⟨d,_,db,mark⟩ := SecondRepair.raw_front (k:=K+j) (b:=B+j+x) (w:=w) (s:=z)
      (by omega) (by omega) (by simpa only [atTime] using eq)
    let v := fun y : Nat => if y<x then w+B+j+y else w+B+j+y+d
    refine ⟨v,?_,?_,?_⟩
    · intro i l h; dsimp [v]; split <;> split <;> omega
    · intro i; dsimp [v]; split <;> omega
    · intro y yk
      constructor
      · dsimp [v]; split <;> omega
      by_cases before : y<x
      · simp only [v,ite_eq_left before]
        exact fun a az eq => mini y before ⟨yk,a,az,eq⟩
      simp only [v,ite_eq_right before]
      intro a al eq
      let h := y-x
      have time : w+(B+j+x)+d+h=w+B+j+y+d := by dsimp [h]; omega
      have black := mark h (by dsimp [h]; omega)
      rw [time] at black
      have witness := (readRow eq (-(w:Int)+h) (by omega) (by dsimp [h]; omega)).trans black
      have late : s≤a := by
        apply Nat.le_of_not_gt
        intro pre
        rw [cell_eq_false_of_lt a _ (by dsimp [h]; omega)] at witness
        contradiction
      have clock : w+B+j+(y+d)=w+B+j+y+d := by omega
      have gone := PersistentRepair.lag_escape hs lag (x:=y+d) (z:=a) (by omega) (by omega)
        (by simpa only [clock] using eq)
      omega
  · exact one_tail jb BK (fun y hy a az eq => next ⟨y,hy,a,az,eq⟩)

private theorem join {w k b j x K : Nat} (jb : j≤b) (xk : b+x≤k) (kk : k+j≤K) (bound : K≤2*k)
    (early : ∀ i<w+b, Fresh w i) (mid : ∀ y<x, Fresh w (w+b+j+y)) (tail : Tail w K (b+j+x)) :
    ∃ ages : List Nat, ages.length=w+k+1 ∧ (∀ t∈ages,t≤w+8*k) ∧ (ages.map (row w)).Nodup := by
  obtain ⟨v,inc,lower,covered⟩ := tail
  let age := fun i : Nat => if i<w+b then i else if i<w+b+x then i+j else v (i-(w+b+x))
  apply SecondRepair.sample_map age
  · intro i l il
    have lo := lower (l-(w+b+x))
    dsimp [age]
    by_cases hi : i < w+b+x
    · by_cases hl : l < w+b+x
      · by_cases hi0 : i < w+b <;> by_cases hl0 : l < w+b <;>
          simp [hi, hl, hi0, hl0] <;> omega
      · have hl0 : ¬ l < w+b := fun h => hl (Nat.lt_of_lt_of_le h (by omega))
        by_cases hi0 : i < w+b
        · simp [hl, hi0, hl0]; exact Nat.lt_of_lt_of_le (by omega) lo
        · simp [hi, hl, hi0, hl0]
          exact Nat.lt_of_lt_of_le (by omega : i + j < w + (b + j + x)) lo
    · have hi0 : ¬ i < w+b := fun h => hi (Nat.lt_of_lt_of_le h (by omega))
      by_cases hl : l < w+b+x
      · simp [hi, hl, hi0]; omega
      · have hl0 : ¬ l < w+b := fun h => hl (Nat.lt_of_lt_of_le h (by omega))
        simp [hi, hl, hi0, hl0]
        exact inc (i - (w + b + x)) (l - (w + b + x)) (by omega)
  · intro i ik
    by_cases lo : i<w+b
    · simpa [age,lo] using early i lo
    by_cases mi : i<w+b+x
    · simpa only [age,ite_eq_right lo,ite_eq_left mi,show w+b+j+(i-(w+b))=i+j by omega] using mid (i-(w+b)) (by omega)
    · simpa only [age,ite_eq_right lo,ite_eq_right mi] using (covered (i-(w+b+x)) (by omega)).2
  · intro i ik
    have late := fun h => (covered (i-(w+b+x)) h).1
    dsimp [age]
    by_cases h1 : i < w+b <;> by_cases h2 : i < w+b+x <;> simp [h1, h2] <;> omega

/-- The ordinary front extends the identical row pair j−1 sites west
at the same age. Those sites are blank on both sides. -/
theorem expanded_return {w b s j : Nat} (sw : s<w) (pos : 0<j)
    (same : row w s=row w (w+b)) (raw : Front none (w+b) (-(w:Int)-j) (-(s:Int)-1)) :
    row (w+j-1) s=row (w+j-1) (w+b) := by
  apply List.map_congr_left
  intro i hi
  have ix := List.mem_range.mp hi
  by_cases inside : i≤w
  · exact readRow same (-(i:Int)) (by omega) (by omega)
  · have blank := raw.2 (-(i:Int)) (by omega) (by omega)
    exact (cell_eq_false_of_lt s _ (by omega)).trans blank.symm

/-- A lag exclusion for the first J offsets at enlarged widths supplies
12J units of slack in the four-interval construction. -/
theorem four_sample_slack {w k J : Nat} (stable : 49*k≤5*w) (room : 59*k≤6*w+12*J)
    (nearEdge : ∀ v≥w, ∀ B≤J, ∀ s<v+B, row v s=row v (v+B) → v+B-s≤2*k) :
    ∃ ages : List Nat, ages.length=w+k+1 ∧ (∀ t∈ages,t≤w+8*k) ∧ (ages.map (row w)).Nodup := by
  classical
  by_cases first : ∃ b, b≤k ∧ ∃ s<w+b, row w s=row w (w+b)
  · obtain ⟨b,⟨bk,s,hs,same⟩,minimal⟩ := least first
    have early (i : Nat) (ib : i<w+b) : Fresh w i := by
      by_cases edge : i≤w
      · exact SecondRepair.fresh_edge edge
      · intro v vi eq
        exact minimal (i-w) (by omega) ⟨by omega,v,by omega,by simpa only [show w+(i-w)=i by omega] using eq⟩
    have single (j : Nat) (jb : j≤b) (late : ∀ x, b+x≤k → Fresh w (w+b+j+x)) :
        ∃ ages : List Nat, ages.length=w+k+1 ∧ (∀ t∈ages,t≤w+8*k) ∧ (ages.map (row w)).Nodup := by
      obtain ⟨ages,n,t,nd⟩ := SecondRepair.single jb bk early late
      exact ⟨ages,n,fun a ha => Nat.le_trans (t a ha) (by omega),nd⟩
    by_cases low : w+b-s≤2*k
    · have tail := short_tail bk hs same (by omega) low (by omega)
      apply join (j:=0) (x:=0) (K:=k) (by omega) (by omega) (by omega) (by omega) early (by omega)
      simpa using tail
    by_cases huge : 4*k<w+b-s
    · obtain ⟨j,_,jb,late⟩ := FirstSurplus.repair_with_slack (by omega : 4*k≤w) (fun h => by omega) bk hs same
      exact single j jb late
    have sw : s<w := by omega
    obtain ⟨j,pos,jb,raw,lag⟩ := TwinRepair.twin_fronts sw same
    have spread : J≤b-j := by
      apply Nat.le_of_not_gt
      intro tight
      have he := expanded_return sw pos same raw
      have clock : w+j-1+(b-j+1)=w+b := by omega
      have close := nearEdge (w+j-1) (by omega) (b-j+1) (by omega) s (by omega)
        (by simpa only [clock] using he)
      omega
    by_cases fit : j+2*(w+b-s)+2*(k-b)≤w
    · exact single j jb (fun x hx => TwinRepair.twin_fresh sw pos raw lag (by omega) (by omega))
    by_cases next : ∃ x, b+x≤k ∧ ∃ z<w+b+j+x, row w z=row w (w+b+j+x)
    · obtain ⟨x,⟨xk,z,zl,eq⟩,mini⟩ := least next
      have physically := (propagate raw (j+x) (by omega)).1
      have pointEq : -(w:Int)-j+((j+x:Nat):Int)= -(w:Int)+x := by omega
      have black : cell (w+b+j+x) (-(w:Int)+x)=true := by simpa only [probe,pointEq,Nat.add_assoc] using physically
      have witness := (readRow eq (-(w:Int)+x) (by omega) (by omega)).trans black
      have near : w≤z+x := by
        apply Nat.le_of_not_gt
        intro pre
        rw [cell_eq_false_of_lt z _ (by omega)] at witness
        contradiction
      have clock : w+(b+j+x)=w+b+j+x := by omega
      have tail := short_tail (w:=w) (K:=k+j) (B:=b+j+x) (s:=z) (by omega) (by omega)
        (by simpa only [clock] using eq) (by omega) (by omega) (by omega)
      apply join jb xk (by omega : k+j≤k+j) (by omega) early _ tail
      exact fun y yx a az eq => mini y yx ⟨by omega,a,az,eq⟩
    · exact single j jb (fun x hx z zt eq => next ⟨x,hx,z,zt,eq⟩)
  · apply SecondRepair.sample_map id (fun i l h => h) _ (fun i hi => by simp; omega)
    intro i ik
    by_cases edge : i≤w
    · exact SecondRepair.fresh_edge edge
    · change Fresh w i
      intro s si eq
      exact first ⟨i-w,by omega,s,by omega,by simpa only [show w+(i-w)=i by omega] using eq⟩

/-- Four sampled intervals suffice whenever 59k≤6w. -/
theorem four_sample {w k : Nat} (room : 59*k≤6*w) :
    ∃ ages : List Nat, ages.length=w+k+1 ∧ (∀ t∈ages,t≤w+8*k) ∧ (ages.map (row w)).Nodup := by
  apply four_sample_slack (J:=0) (by omega) (by omega)
  intro v hv B zero s hs eq
  have bb : B=0 := by omega
  subst B
  exact False.elim (SecondRepair.fresh_edge (by omega : v+0≤v) s hs eq)

theorem four_lower (w : Nat) : w+(6*w)/59+1≤H w := by
  obtain ⟨ages,len,_,nd⟩ := four_sample (w:=w) (k:=6*w/59) (by omega)
  have count := nd.length_le_of_subset (l₂:=language w) (by
    intro v hv; obtain ⟨t,_,rfl⟩ := List.mem_map.mp hv; exact mem_language.mpr ⟨t,rfl⟩)
  change _ ≤ (language w).length
  simpa only [List.length_map,len] using count

end Ruliology.CellularAutomata.Rule30HorizontalVocabulary.FourthRepair

/-! Nonuniform fork counts in the singleton. A counted object is a split of a
cropped word, specified by its depth and parent. Different depths need no
extra guard. At a common depth the parents must genuinely be distinct. -/
namespace Ruliology.CellularAutomata.Rule30HorizontalVocabulary

open Ruliology.CellularAutomata Rule30Jen Rule30HorizontalDiversity

end Ruliology.CellularAutomata.Rule30HorizontalVocabulary

/-! Early singletons intersect the recurrent language in canonically indexed
words. Their first west mismatch supplies an actual terminal fork. The
moving support edge separates suitable families without any agreement east
of their distinguishing cell. -/
namespace Ruliology.CellularAutomata.Rule30HorizontalVocabulary

open Ruliology.CellularAutomata Rule30Jen Rule30HorizontalDiversity

private theorem edge_apart {a d t u : Nat} (visible : a ≤ max t u) (td : t < d)
    (ud : u < d) (ne : t ≠ u) : ¬Agree a d t u := by
  intro eq
  by_cases lt : t < u
  · have h := eq u (by omega) ud
    unfold bit at h
    rw [cell_eq_false_of_lt t _ (by omega),cell_left_edge] at h
    contradiction
  · have h := eq t (by omega) td
    unfold bit at h
    rw [cell_eq_false_of_lt u _ (by omega),cell_left_edge] at h
    contradiction

private theorem edge_distinct {w t u} (tw : t ≤ w) (uw : u ≤ w)
    (eq : row w t = row w u) : t = u := by
  apply Classical.byContradiction
  intro ne
  exact edge_apart (a := 0) (d := w+1) (by omega) (by omega) (by omega) ne
    (fun j _ hj => readRow eq (-(j : Int)) (by omega) (by omega))

noncomputable def recurrentEdgeAges (w : Nat) : List Nat := by
  classical exact (List.range (w+1)).filter (fun t => decide (Recurrent w (row w t)))

theorem mem_recurrentEdgeAges {w t} :
    t ∈ recurrentEdgeAges w ↔ t ≤ w ∧ Recurrent w (row w t) := by
  classical simp [recurrentEdgeAges,Nat.lt_succ_iff]

/-- The overlap cost is exactly the number of recurrent early ages, since
the singleton edge distinguishes all w+1 original representatives. -/
theorem edge_recurrence_union (w : Nat) :
    w+1+(recurrentWords w).length ≤ H w+(recurrentEdgeAges w).length := by
  classical
  let transient := (List.range (w+1)).filter (fun t => decide (¬decide (Recurrent w (row w t)) = true))
  have lengths : transient.length + (recurrentEdgeAges w).length = w+1 := by
    simp only [transient, recurrentEdgeAges, ←List.countP_eq_length_filter]
    have h := List.length_eq_countP_add_countP (fun t => decide (Recurrent w (row w t)))
      (l := List.range (w+1))
    simp only [List.length_range] at h
    omega
  have td : (transient.map (row w)).Nodup := by
    apply nodup_map_of_inj _ (List.nodup_range.filter _)
    intro a ha b hb eq
    exact edge_distinct (Nat.le_of_lt_succ (List.mem_range.mp (List.mem_filter.mp ha).1))
      (Nat.le_of_lt_succ (List.mem_range.mp (List.mem_filter.mp hb).1)) eq
  have nd : (transient.map (row w) ++ recurrentWords w).Nodup := by
    rw [List.nodup_append]
    refine ⟨td, ?_, ?_⟩
    · exact Tree.words_unique true w
    · intro v hv u hu eq
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
      have no := (List.mem_filter.mp ht).2
      have yes : Recurrent w (row w t) := mem_recurrent.mp (eq ▸ hu)
      exact (of_decide_eq_true no) (decide_eq_true yes)
  have cap := length_le_of_subset (l₂ := language w) nd (fun v hv => by
    rcases List.mem_append.mp hv with h | h
    · obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
      exact mem_language.mpr ⟨t,rfl⟩
    · obtain ⟨t,_,ht⟩ := mem_recurrent.mp h 0
      exact mem_language.mpr ⟨t,ht⟩)
  simp only [List.length_append,List.length_map] at cap
  change w+1+_ ≤ (language w).length + _
  omega

end Ruliology.CellularAutomata.Rule30HorizontalVocabulary

/-! Finite inverse certificates preceding a repeated early singleton row. -/
namespace Ruliology.CellularAutomata.Rule30HorizontalVocabulary.FiniteCarpet

open Ruliology.CellularAutomata Rule30Jen Rule30HorizontalDiversity

def Visible (t : Nat) (L e : Int) : Prop :=
  cell t e=true ∧ ∀ j : Int, L ≤ j → j < e → cell t j=false

def Solid (t : Nat) (L r : Int) : Prop := ∀ j : Int, L ≤ j → j ≤ r → cell t j=true

/-- A finite strip of white output followed by a black cell pulls back
to a wider copy of that edge or to a solid black strip. -/
theorem inverse {t : Nat} {L e : Int} (nonempty : L < e) (edge : Visible (t+1) L e) :
    Visible t (L-1) (e+1) ∨ Solid t (L-1) (e-2) := by
  obtain ⟨mark,blank⟩ := edge
  let x := cell t
  have gates (j : Int) (lo : L ≤ j) (hi : j < e) : rule (x (j-1)) (x j) (x (j+1))=false :=
    blank j lo hi
  have trans (a b c d : Bool) (a0 : rule a b c=false) (b0 : rule b c d=false) : a=b := by
    revert a b c d; decide
  have adj (j : Int) (lo : L ≤ j) (hi : j ≤ e-2) : x (j-1)=x j :=
    trans _ _ _ _ (gates j lo (by omega)) (by simpa using gates (j+1) (by omega) (by omega))
  have all (n : Nat) (lo : L-1 ≤ e-2-n) : x (e-2-n)=x (e-2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simpa only [Int.natCast_succ,←Int.sub_sub] using
        (adj (e-2-n) (by omega) (by omega)).trans (ih (by omega))
  have constant (j : Int) (lo : L-1 ≤ j) (hi : j ≤ e-2) : x j=x (e-2) := by
    simpa only [show e-2-((e-2-j).toNat:Int)=j by omega] using all (e-2-j).toNat (by omega)
  cases bit : x (e-2) with
  | true => exact Or.inr (fun j lo hi => (constant j lo hi).trans bit)
  | false =>
    have last := gates (e-1) (by omega) (by omega)
    rw [show e-1-1=e-2 by omega,show e-1+1=e by omega,bit] at last
    have zeros (b c : Bool) (out : rule false b c=false) : b=false ∧ c=false := by
      revert b c; decide
    obtain ⟨pre,tip⟩ := zeros _ _ last
    change rule (x (e-1)) (x e) (x (e+1))=true at mark
    rw [pre,tip] at mark
    have top : x (e+1)=true := by cases val : x (e+1) <;> simp_all [rule]
    refine Or.inl ⟨top,fun j lo hi => ?_⟩
    by_cases a : j=e
    · exact a ▸ tip
    by_cases b : j=e-1
    · exact b ▸ pre
    exact (constant j lo (by omega)).trans bit

theorem backwards {t : Nat} {L e : Int} (nonempty : L < e) (edge : Visible t L e)
    (d : Nat) (old : d ≤ t) :
    Visible (t-d) (L-d) (e+d) ∨
      ∃ k : Nat, 0 < k ∧ k ≤ d ∧ Solid (t-k) (L-k) (e+k-3) := by
  induction d with
  | zero => exact Or.inl (by simpa using edge)
  | succ d ih =>
    rcases ih (by omega) with prev|⟨k,pos,small,hit⟩
    · have past := inverse (by omega : L-(d:Int)<e+d)
        (show Visible (t-(d+1)+1) (L-d) (e+d) from (show t-(d+1)+1=t-d by omega).symm ▸ prev)
      rcases past with yes|yes
      · exact Or.inl (by simpa only [Int.natCast_succ,←Int.sub_sub,Int.add_assoc] using yes)
      · refine Or.inr ⟨d+1,by omega,by omega,?_⟩
        simpa only [Int.natCast_succ,←Int.sub_sub,show e+((d:Int)+1)-3=e+d-2 by omega] using yes
    · exact Or.inr ⟨k,pos,by omega,hit⟩

/-- If a late row copies the early edge at age a and had a center
black d>a ticks earlier, an actual solid black interval of at least
w−a cells occurs during the preceding d generations. -/
theorem return_certificate {w a t d : Nat} (fits : a < w) (ago : a < d) (old : d ≤ t)
    (matchRow : row w t=row w a) (black : cell (t-d) 0=true) :
    ∃ k : Nat, 0 < k ∧ k ≤ d ∧ Solid (t-k) (-(w:Int)-k) (-(a:Int)+k-3) := by
  have edge : Visible t (-(w:Int)) (-(a:Int)) := by
    refine ⟨(readRow matchRow _ (by omega) (by omega)).trans (cell_left_edge _),fun j lo hi => ?_⟩
    exact (readRow matchRow _ lo (by omega)).trans (cell_eq_false_of_lt _ _ hi)
  rcases backwards (by omega) edge d old with stop|found
  · have bad := stop.2 0 (by omega) (by omega)
    rw [black] at bad; contradiction
  · exact found

/-- The actual seed itself supplies a previous center black. The left
endpoint of the forced interval must be inside the true support at
age t−k, giving w+2k≤t and ensuring that the witness age escapes. -/
theorem singleton_certificate {w a t : Nat} (fits : a < w) (previous : a < t)
    (same : row w t=row w a) :
    ∃ k : Nat, 0 < k ∧ w+2*k ≤ t ∧ Solid (t-k) (-(w:Int)-k) (-(a:Int)+k-3) := by
  obtain ⟨k,pos,old,solid⟩ := return_certificate fits previous (Nat.le_refl t) same (by simp [cell])
  refine ⟨k,pos,?_,solid⟩
  have hit := solid (-(w:Int)-k) (by omega) (by omega)
  refine Classical.byContradiction fun no => ?_
  rw [cell_eq_false_of_lt (t-k) _ (by omega)] at hit
  exact Bool.noConfusion hit

/-- Every such strip contains the same interval of w−a consecutive
physical sites, independently of when the inverse branch first turns
black. This conclusion uses neither a center clock nor bounded gaps. -/
theorem fixed_black_interval {w a : Nat} (fits : a < w) (recur : Recurrent w (row w a)) :
    ∀ T : Nat, ∃ t ≥ T, Solid t (-(w:Int)-1) (-(a:Int)-2) := by
  intro T
  obtain ⟨t,late,same⟩ := recur (2*T+w+1)
  obtain ⟨k,pos,age,all⟩ := singleton_certificate fits (by omega) same
  exact ⟨t-k,by omega,fun j lo hi => all j (by omega) (by omega)⟩

/-- At every fixed width, a small difference between total and recurrent
vocabulary forces a particular recurring black interval. Its endpoints
are determined in advance, with no spatial shift or subsequence choice. -/
theorem vocabulary_or_black {w j : Nat} (fits : j < w) :
    (recurrentWords w).length+j+1 ≤ H w ∨
      ∀ T : Nat, ∃ t ≥ T, Solid t (-(w:Int)-1) (-(j:Int)-2) := by
  classical
  by_cases yes : ∀ T : Nat, ∃ t ≥ T, Solid t (-(w:Int)-1) (-(j:Int)-2)
  · exact Or.inr yes
  · left
    have beyond (a : Nat) (h : a ∈ recurrentEdgeAges w) : j < a := by
      refine Classical.byContradiction fun small => ?_
      apply yes
      intro T
      obtain ⟨t,late,all⟩ := fixed_black_interval (by omega : a < w) (mem_recurrentEdgeAges.mp h).2 T
      exact ⟨t,late,fun p lo hi => all p lo (by omega)⟩
    have distinct : (recurrentEdgeAges w).Nodup := by
      unfold recurrentEdgeAges
      exact List.nodup_range.filter _
    have nd : ((recurrentEdgeAges w).map (fun a => w-a)).Nodup := by
      apply nodup_map_of_inj _ distinct
      intro a am b bm eq
      have ah := (mem_recurrentEdgeAges.mp am).1
      have bh := (mem_recurrentEdgeAges.mp bm).1
      change w-a=w-b at eq
      omega
    have cap := length_le_of_subset (l₂:=List.range (w-j)) nd (fun z hz => by
      obtain ⟨a,am,rfl⟩ := List.mem_map.mp hz
      have small := beyond a am
      exact List.mem_range.mpr (by omega))
    simp only [List.length_map,List.length_range] at cap
    have union := edge_recurrence_union w
    omega

end Ruliology.CellularAutomata.Rule30HorizontalVocabulary.FiniteCarpet

/-! Rule 30 in its right-moving light frame. A marker difference survives
exactly when the guards deliver the same sequence of OR readings. -/
namespace Ruliology.CellularAutomata.Rule30HorizontalVocabulary.Ray
open Ruliology.CellularAutomata Rule30Jen

end Ruliology.CellularAutomata.Rule30HorizontalVocabulary.Ray

namespace Ruliology.CellularAutomata.Rule30HorizontalVocabulary.Ray
open Ruliology.CellularAutomata Rule30HorizontalDiversity

end Ruliology.CellularAutomata.Rule30HorizontalVocabulary.Ray

namespace Ruliology.CellularAutomata.Rule30HorizontalVocabulary.Boundary
open Ruliology.CellularAutomata Rule30Jen Rule30HorizontalDiversity

def exterior (t A : Nat) := cell t (-(A:Int)+1)

theorem tick (t j : Nat) : bit (t+1) j = xor (bit t (j+1)) (bit t j || exterior t j) := by
  unfold bit exterior; rw [cell]; unfold rule
  rw [show -((j+1:Nat):Int) = -(j:Int)-1 by omega]

theorem cone (r t u : Nat) (x : Int) (same : ∀ y, x-r≤y → y≤x+r → cell t y=cell u y) :
    cell (t+r) x = cell (u+r) x := by
  induction r generalizing x with
  | zero => simpa using same x (by omega) (by omega)
  | succ r ih =>
    change rule (cell (t+r) (x-1)) (cell (t+r) x) (cell (t+r) (x+1)) = _
    rw [ih (x-1) (fun _ lo hi => same _ (by omega) (by omega)),
      ih x (fun _ lo hi => same _ (by omega) (by omega)),
      ih (x+1) (fun _ lo hi => same _ (by omega) (by omega))]
    rfl

end Ruliology.CellularAutomata.Rule30HorizontalVocabulary.Boundary

/-! A width-w centered word can support at most H(w) linearly independent
Boolean-valued observables of age. The same estimate applies to the
recurrent language when independence survives deletion of every finite
initial segment. -/
namespace Ruliology.CellularAutomata.Rule30HorizontalVocabulary.TemporalRank
open Ruliology.CellularAutomata Rule30Jen Rule30HorizontalDiversity Rule30LeftUnbounded

abbrev Trace := Nat → Bool

def carried (w : Nat) (f : Trace) : Prop := ∀ a b, row w a=row w b → f a=f b

/-- The coefficient of observable i is bit i of the binary mask. -/
def parity (F : Nat → Trace) (mask : Nat) : Nat → Trace
  | 0 => fun _ => false
  | n+1 => fun t => xor (parity F mask n t) (mask.testBit n && F n t)

/-- Injectivity of the coefficient map over F₂ on the chosen temporal
tail. A zero column or a repeated column fails this definition. -/
def IndependentFrom (T n : Nat) (F : Nat → Trace) : Prop :=
  ∀ a<2^n, ∀ b<2^n, a≠b → ∃ t≥T, parity F a n t ≠ parity F b n t

def TailIndependent (n : Nat) (F : Nat → Trace) : Prop := ∀ T, IndependentFrom T n F

private theorem parity_read {T : Nat} (obs : Nat → List Bool) (F : Nat → Trace) (mask n : Nat)
    (visible : ∀ i<n, ∀ x≥T, ∀ y≥T, obs x=obs y → F i x=F i y) :
    ∀ x≥T, ∀ y≥T, obs x=obs y → parity F mask n x=parity F mask n y := by
  induction n with
  | zero => intro _ _ _ _ _; rfl
  | succ n ih =>
    intro x hx y hy agree
    simp only [parity,ih (fun i hi => visible i (by omega)) x hx y hy agree,visible n (by omega) x hx y hy agree]

theorem rank_le_observed_cover {n T : Nat} (obs : Nat → List Bool) (F : Nat → Trace)
    (visible : ∀ i<n, ∀ x≥T, ∀ y≥T, obs x=obs y → F i x=F i y)
    (ind : IndependentFrom T n F) (words : List (List Bool)) (cover : ∀ t≥T, obs t∈words) :
    n≤words.length := by
  classical
  let rep (v : List Bool) := if h : ∃ t≥T, obs t=v then Classical.choose h else T
  have chosen (a : Nat) (ha : T≤a) : T≤rep (obs a) ∧ obs (rep (obs a))=obs a := by
    have ex : ∃ t≥T, obs t=obs a := ⟨a,ha,rfl⟩
    simpa only [rep,dite_eq_left ex] using Classical.choose_spec ex
  let digest (mask : Nat) := code (fun j => parity F mask n (rep (words.getD j []))) words.length
  have size := Rule30LeftUnbounded.pigeonhole (2^words.length) (2^n) digest (fun _ _ => code_lt ..) (by
    intro a b ha hb eq
    apply Classical.byContradiction
    intro ne
    obtain ⟨t,ht,diff⟩ := ind a ha b hb ne
    obtain ⟨j,hj,entry⟩ := List.mem_iff_getElem.mp (cover t ht)
    have same := code_inj _ _ _ eq j hj
    have read : words.getD j []=obs t := by simpa [List.getD_eq_getElem?_getD,hj] using entry
    change parity F a n (rep (words.getD j []))=parity F b n (rep (words.getD j [])) at same
    rw [read] at same
    obtain ⟨late,hit⟩ := chosen t ht
    exact diff ((parity_read obs F a n visible _ late _ ht hit).symm.trans
      (same.trans (parity_read obs F b n visible _ late _ ht hit))))
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp size

theorem rank_le_cover {n T w : Nat} (F : Nat → Trace) (visible : ∀ i<n, carried w (F i))
    (ind : IndependentFrom T n F) (words : List (List Bool)) (cover : ∀ t≥T, row w t∈words) :
    n≤words.length :=
  rank_le_observed_cover (row w) F (fun i hi x _ y _ eq => visible i hi x y eq) ind words cover

theorem recurrent_rank_lower {n w : Nat} (F : Nat → Trace) (visible : ∀ i<n, carried w (F i))
    (ind : TailIndependent n F) : n≤(recurrentWords w).length := by
  obtain ⟨T,late⟩ := recurrent_cutoff w
  exact rank_le_cover F visible (ind T) _ (fun t ht => mem_recurrent.mpr (late t ht))

end Ruliology.CellularAutomata.Rule30HorizontalVocabulary.TemporalRank

/-! One aperiodic Boolean temporal column has arbitrarily many independent
shifts, including on every tail. The proof derives a deterministic finite
window recurrence from any equality of distinct binary polynomial masks. -/
namespace Ruliology.CellularAutomata.Rule30HorizontalVocabulary.TemporalRank
open Ruliology.CellularAutomata Rule30Jen

end Ruliology.CellularAutomata.Rule30HorizontalVocabulary.TemporalRank

/-! Two deterministic spatial boundary readings close a finite vertical
strip. Jen excludes this in the singleton. The resulting recurrence
and rank obstructions use only tail behavior of actual centered rows. -/
namespace Ruliology.CellularAutomata.Rule30HorizontalVocabulary.TemporalRank
open Ruliology.CellularAutomata Rule30Jen Rule30HorizontalDiversity

def Determines (T site a cap : Nat) : Prop :=
  ∀ x≥T, ∀ y≥T, Agree a cap x y → bit x site=bit y site

/-- If both exterior bits are functions of the same finite interior on
a tail, its subsequent state is deterministic. Both boundary columns
would eventually repeat, contrary to Jen. Empty interiors are included. -/
theorem no_closed_strip {a b T : Nat} (ab : a<b)
    (east : Determines T a (a+1) b) (west : Determines T b (a+1) b) : False := by
  let word (x : Nat) := (List.range (b-(a+1))).map (fun i => bit (T+x) (a+1+i))
  obtain ⟨x,y,lt,_,eq⟩ := Rule30Jen.pigeonhole (b-(a+1)) word (by intro _; simp [word])
  have start : Agree (a+1) b (T+x) (T+y) := by
    intro d lo hi
    have e : ∀ i∈List.range (b-(a+1)), bit (T+x) (a+1+i)=bit (T+y) (a+1+i) := by
      simpa only [word,List.map_inj_left] using eq
    simpa only [show a+1+(d-(a+1))=d by omega] using e (d-(a+1)) (List.mem_range.mpr (by omega))
  have full {p q : Nat} (hp : T≤p) (hq : T≤q) (inside : Agree (a+1) b p q) :
      ∀ j, a≤j → j≤b → bit p j=bit q j := by
    intro j lo hi
    by_cases first : j=a
    · exact first ▸ east p hp q hq inside
    by_cases last : j=b
    · exact last ▸ west p hp q hq inside
    exact inside j (by omega) (by omega)
  have evolve (r : Nat) : Agree (a+1) b (T+x+r) (T+y+r) := by
    induction r with
    | zero => exact start
    | succ r ih =>
      have prev := full (by omega : T≤T+x+r) (by omega : T≤T+y+r) ih
      intro j lo hi
      have ext (z : Nat) : Boundary.exterior z j=bit z (j-1) := by
        unfold Boundary.exterior bit
        congr 1
        omega
      change bit ((T+x+r)+1) j=bit ((T+y+r)+1) j
      rw [Boundary.tick,Boundary.tick,ext,ext,prev (j+1) (by omega) (by omega),
        prev j (by omega) (by omega),prev (j-1) (by omega) (by omega)]
  have per (j : Nat) (lo : a≤j) (hi : j≤b) : EventuallyPeriodic (fun t => bit t j) := by
    refine ⟨T+x,y-x,by omega,fun t ht => ?_⟩
    have e := full (p:=T+x+(t-(T+x))) (q:=T+y+(t-(T+x))) (by omega) (by omega)
      (evolve (t-(T+x))) j lo hi
    simpa only [show T+x+(t-(T+x))=t by omega,show T+y+(t-(T+x))=t+(y-x) by omega] using e.symm
  exact jen (-(a:Int)) (-(b:Int)) (by omega) ⟨per a (by omega) (by omega),per b (by omega) (by omega)⟩

def static (lo i : Nat) : Trace := fun t => bit t (lo+i)

theorem xor_parity (F : Nat → Trace) (a b n t : Nat) :
    parity F (a ^^^ b) n t=xor (parity F a n t) (parity F b n t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [parity,Nat.testBit_xor,ih]
    have alg (p q u v f : Bool) :
        xor (xor p q) (xor u v && f)=xor (xor p (u && f)) (xor q (v && f)) := by
      cases p <;> cases q <;> cases u <;> cases v <;> cases f <;> rfl
    exact alg _ _ _ _ _

private theorem parity_same {F : Nat → Trace} (mask n x y : Nat)
    (same : ∀ i<n, mask.testBit i=true → F i x=F i y) :
    parity F mask n x=parity F mask n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [parity,ih (fun i hi => same i (by omega))]
    cases e : mask.testBit n with
    | false => simp
    | true => rw [same n (by omega) e]

theorem parity_recovers {F : Nat → Trace} (mask n x y i : Nat)
    (hi : i<n) (bitOn : mask.testBit i=true)
    (same : ∀ k<n, mask.testBit k=true → k≠i → F k x=F k y)
    (eq : parity F mask n x=parity F mask n y) : F i x=F i y := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases last : i=n
    · subst i
      have pre := parity_same (F:=F) mask n x y (fun k hk on => same k (by omega) on (by omega))
      simp only [parity,bitOn,Bool.true_and,pre] at eq
      cases h : parity F mask n y <;> simpa [h] using eq
    · have lastEq : (mask.testBit n && F n x)=(mask.testBit n && F n y) := by
        cases e : mask.testBit n with
        | false => rfl
        | true => simp only [Bool.true_and,same n (by omega) e (by omega)]
      have old : parity F mask n x=parity F mask n y := by
        simp only [parity,lastEq] at eq
        cases h : (mask.testBit n && F n y) <;> simpa [h] using eq
      exact ih (by omega) (fun k hk => same k (by omega)) old

private theorem relation_of_dependent {lo n : Nat} (bad : ¬TailIndependent n (static lo)) :
    ∃ T mask, (∃ i<n, mask.testBit i=true) ∧ ∀ t≥T, parity (static lo) mask n t=false := by
  classical
  obtain ⟨T,notInd⟩ := Classical.not_forall.mp bad
  have ex : ∃ a<2^n, ∃ b<2^n, a≠b ∧ ¬∃ t≥T, parity (static lo) a n t≠parity (static lo) b n t := by
    apply Classical.byContradiction
    intro no
    apply notInd
    exact fun a ha b hb ne => Classical.byContradiction (fun none => no ⟨a,ha,b,hb,ne,none⟩)
  obtain ⟨a,an,b,bn,neq,same⟩ := ex
  have some : ∃ i<n, a.testBit i≠b.testBit i := by
    apply Classical.byContradiction
    intro no
    apply neq
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases low : i<n
    · exact Classical.byContradiction (fun ne => no ⟨i,low,ne⟩)
    · have bound := Nat.pow_le_pow_right (by decide : 0<2) (by omega : n ≤ i)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le an bound),Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bn bound)]
  obtain ⟨i,hi,di⟩ := some
  have one (x y : Bool) (ne : x≠y) : xor x y=true := by cases x <;> cases y <;> simp_all
  refine ⟨T,a^^^b,⟨i,hi,by rw [Nat.testBit_xor]; exact one _ _ di⟩,?_⟩
  intro t ht
  rw [xor_parity]
  have eq : parity (static lo) a n t=parity (static lo) b n t :=
    Classical.byContradiction (fun ne => same ⟨t,ht,ne⟩)
  simp [eq]

private theorem controls_both {lo n : Nat} (bad : ¬TailIndependent n (static lo)) :
    ∃ T l r, lo≤l ∧ l<lo+n ∧ lo≤r ∧ r<lo+n ∧
      Determines T l (l+1) (lo+n) ∧ Determines T r lo r := by
  obtain ⟨T,mask,one,zeros⟩ := relation_of_dependent bad
  obtain ⟨i,⟨hi,on⟩,first⟩ := least (P:=fun i => i<n ∧ mask.testBit i=true) one
  have lastExists : ∃ j, j<n ∧ mask.testBit (n-1-j)=true := ⟨n-1-i,by omega,by simpa only [show n-1-(n-1-i)=i by omega] using on⟩
  obtain ⟨v,⟨vn,von⟩,last⟩ := least lastExists
  let j := n-1-v
  refine ⟨T,lo+i,lo+j,by omega,by omega,by omega,by dsimp [j]; omega,?_,?_⟩
  · intro x hx y hy eq
    apply parity_recovers (F:=static lo) mask n x y i hi on _ ((zeros x hx).trans (zeros y hy).symm)
    intro k hk one ne
    have le : i≤k := Nat.le_of_not_gt (fun lt => first k lt ⟨hk,one⟩)
    exact eq (lo+k) (by omega) (by omega)
  · intro x hx y hy eq
    apply parity_recovers (F:=static lo) mask n x y j (by dsimp [j]; omega) von _ ((zeros x hx).trans (zeros y hy).symm)
    intro k hk one ne
    have le : k≤j := by
      apply Nat.le_of_not_gt
      intro lt
      exact last (n-1-k) (by dsimp [j] at lt; omega) ⟨by omega,by simpa only [show n-1-(n-1-k)=k by omega] using one⟩
    exact eq (lo+k) (by omega) (by omega)

/-- Beyond one finite spatial cutoff, every contiguous block of stationary
scalar columns is linearly independent over F₂ on every temporal tail. -/
theorem cofinite_static_independence : ∃ D, ∀ lo≥D, ∀ n, TailIndependent n (static lo) := by
  classical
  by_cases any : ∃ a n, ¬TailIndependent n (static a)
  · obtain ⟨a,n,bad⟩ := any
    obtain ⟨T,l,_,_,left,_,_,east,_⟩ := controls_both bad
    refine ⟨a+n,fun lo hlo m => ?_⟩
    apply Classical.byContradiction
    intro other
    obtain ⟨U,_,r,_,_,right,_,_,west⟩ := controls_both other
    apply no_closed_strip (a:=l) (b:=r) (T:=max T U) (by omega)
    · intro x hx y hy same
      apply east x (by omega) y (by omega)
      exact fun i hi hj => same i hi (by omega)
    · intro x hx y hy same
      apply west x (by omega) y (by omega)
      exact fun i hi hj => same i (by omega) hj
  · exact ⟨0,fun lo _ n => Classical.byContradiction (fun h => any ⟨lo,n,h⟩)⟩

theorem recurrent_almost_full_linear : ∃ D, ∀ w≥D, w-D+1≤(recurrentWords w).length := by
  obtain ⟨D,all⟩ := cofinite_static_independence
  refine ⟨D,fun w hw => ?_⟩
  apply recurrent_rank_lower (static D) _ (all D (by omega) (w-D+1))
  intro i hi x y eq
  exact readRow eq (-(D+i:Nat)) (by omega) (by omega)

end Ruliology.CellularAutomata.Rule30HorizontalVocabulary.TemporalRank

/-! A long recurrent overlap with the original edge forces a black interval.
Two nearby widths cannot both identify its predecessors with early rows. -/
namespace Ruliology.CellularAutomata.Rule30HorizontalVocabulary.BlackSpacing

open Ruliology.CellularAutomata Rule30Jen Rule30HorizontalDiversity
open FiniteCarpet

theorem white_after {T : Nat} {L R : Int} (black : Solid T L R) (n : Nat) :
    ∀ j, L+(n+1:Nat) ≤ j → j ≤ R-(n+1:Nat) → cell (T+(n+1)) j=false := by
  induction n with
  | zero =>
    intro j lo hi
    change rule (cell T (j-1)) (cell T j) (cell T (j+1))=false
    rw [black _ (by omega) (by omega),black _ (by omega) (by omega),black _ (by omega) (by omega)]
    rfl
  | succ n ih =>
    intro j lo hi
    change rule (cell (T+(n+1)) (j-1)) (cell (T+(n+1)) j) (cell (T+(n+1)) (j+1))=false
    rw [ih _ (by omega) (by omega),ih _ (by omega) (by omega),ih _ (by omega) (by omega)]
    rfl

end Ruliology.CellularAutomata.Rule30HorizontalVocabulary.BlackSpacing

/-! A first-return gap offers two different finite age budgets. Two
widths cannot both spend their budgets on a collision with a long
black interval and its immediate predecessors. -/
namespace Ruliology.CellularAutomata.Rule30HorizontalVocabulary.FlexibleSpacing

open Ruliology.CellularAutomata Rule30Jen Rule30HorizontalDiversity
open Rule30HorizontalDiversity.Lower FiniteCarpet

def Catalogue (w k h : Nat) : Prop := ∃ L : List Nat, w+k ≤ L.length ∧
  (∀ t ∈ L, t ≤ w+h) ∧ (L.map (row w)).Nodup

def Avoids (w h T n : Nat) := ∀ j ≤ n, ∀ t ≤ w+h, row w t≠row w (T-j)

private theorem distinct {W w c T n : Nat} (black : Solid T (-(W:Int)-1) (-(c:Int)-2))
    (past : n ≤ T) (fit : c+2+2*n ≤ w) (cap : w ≤ W)
    {i j : Nat} (less : i < j) (small : j ≤ n) : row w (T-i)≠row w (T-j) := by
  intro eq
  let p := -(c:Int)-2-n
  have cone := Boundary.cone j (T-i) (T-j) p (fun a lo hi => readRow eq a
    (by dsimp [p] at *; omega) (by dsimp [p] at *; omega))
  have off := BlackSpacing.white_after black (j-i-1) p (by dsimp [p]; omega) (by dsimp [p]; omega)
  have on := black p (by dsimp [p]; omega) (by dsimp [p]; omega)
  rw [show T-i+j=T+(j-i-1+1) by omega,show T-j+j=T by omega,off,on] at cone
  contradiction

private theorem count {W w c k h T n : Nat} (black : Solid T (-(W:Int)-1) (-(c:Int)-2))
    (past : n ≤ T) (fit : c+2+2*n ≤ w) (cap : w ≤ W) (cat : Catalogue w k h)
    (clear : Avoids w h T n) : w+k+n+1 ≤ H w := by
  obtain ⟨L,len,age,nd⟩ := cat
  let A := (List.range (n+1)).map (fun i => row w (T-i))
  have diff : A.Nodup := by
    apply nodup_map_of_inj _ List.nodup_range
    intro i hi j hj eq
    have il := List.mem_range.mp hi
    have jl := List.mem_range.mp hj
    exact Nat.le_antisymm (Nat.le_of_not_lt (fun lt => distinct black past fit cap lt (by omega) eq.symm))
      (Nat.le_of_not_lt (fun lt => distinct black past fit cap lt (by omega) eq))
  have all : (L.map (row w)++A).Nodup := by
    refine List.nodup_append.mpr ⟨nd,diff,?_⟩
    intro v hv z hz eq
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
    exact clear j (by have := List.mem_range.mp hj; omega) t (age t ht) eq
  have bound := all.length_le_of_subset (l₂:=language w) (fun v hv => by
    rcases List.mem_append.mp hv with seen|seen
    · obtain ⟨t,_,rfl⟩ := List.mem_map.mp seen; exact mem_language.mpr ⟨t,rfl⟩
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp seen; exact mem_language.mpr ⟨T-j,rfl⟩)
  simp only [List.length_append,List.length_map,List.length_range,A] at bound
  change _ ≤ (language w).length
  omega

private theorem collision {W w c h T n : Nat} (black : Solid T (-(W:Int)-1) (-(c:Int)-2))
    (past : n ≤ T) (fit : c+2+2*n ≤ w) (cap : w ≤ W) (back : n ≤ c)
    (hit : ¬Avoids w h T n) : ∃ u, w ≤ u+n ∧ u ≤ w+h+n ∧ Solid u (-(w:Int)+n) (-(c:Int)-2) := by
  classical
  obtain ⟨j, jn, t, late, eq⟩ :
      ∃ j ≤ n, ∃ t ≤ w+h, row w t = row w (T-j) := by
    simpa [Avoids, Classical.not_forall, Classical.not_imp, Classical.not_not] using hit
  have slab : Solid (t+j) (-(w:Int)+n) (-(c:Int)-2) := by
    intro p lo hi
    have e := Boundary.cone j t (T-j) p (fun a _ _ => readRow eq a (by omega) (by omega))
    rw [show T-j+j=T by omega] at e
    exact e.trans (black p (by omega) hi)
  have mark := slab (-(w:Int)+n) (by omega) (by omega)
  have front : w ≤ t+j+n := by
    refine Classical.byContradiction fun bad => ?_
    rw [cell_eq_false_of_lt (t+j) _ (by omega)] at mark
    exact Bool.noConfusion mark
  exact ⟨t+j,front,by omega,slab⟩

def TimeAt (w c n h t : Nat) :=
  w ≤ t+n ∧ t ≤ w+h+n ∧ Solid t (-(w:Int)+n) (-(c:Int)-2)

theorem shortfall_time {W w c h k T n : Nat} (black : Solid T (-(W:Int)-1) (-(c:Int)-2))
    (past : n ≤ T) (fit : c+2+2*n ≤ w) (cap : w ≤ W) (back : n ≤ c)
    (cat : Catalogue w k h) (small : H w < w+k+n+1) : ∃ t, TimeAt w c n h t := by
  apply collision black past fit cap back
  intro clear
  exact (Nat.not_lt_of_ge (count black past fit cap cat clear)) small

end Ruliology.CellularAutomata.Rule30HorizontalVocabulary.FlexibleSpacing

/-! When nearby widths spend an early sample on an ancestor of one
solid black interval, sufficiently close collision ages must coincide. -/
namespace Ruliology.CellularAutomata.Rule30HorizontalVocabulary.BandFreeze

open Ruliology.CellularAutomata Rule30Jen Rule30HorizontalDiversity
open FlexibleSpacing FiniteCarpet

private theorem locked {u v c n m x y span : Nat}
    (A : Solid x (-(u:Int)+n) (-(c:Int)-2)) (B : Solid y (-(v:Int)+m) (-(c:Int)-2))
    (nearX : x ≤ y+span) (nearY : y ≤ x+span)
    (roomX : c+2+n+2*span ≤ u) (roomY : c+2+m+2*span ≤ v) : x=y := by
  let p := -(c:Int)-2-(span:Int)
  have notEarlier {U V n m t s : Nat} (old : Solid t (-(U:Int)+n) (-(c:Int)-2))
      (later : Solid s (-(V:Int)+m) (-(c:Int)-2)) (lt : t < s) (near : s ≤ t+span)
      (ro : c+2+n+2*span ≤ U) (rl : c+2+m+2*span ≤ V) : False := by
    have off := BlackSpacing.white_after old (s-t-1) p (by dsimp [p]; omega) (by dsimp [p]; omega)
    have on := later p (by dsimp [p]; omega) (by dsimp [p]; omega)
    rw [show t+(s-t-1+1)=s by omega,on] at off
    contradiction
  exact Nat.le_antisymm (Nat.le_of_not_lt (fun lt => notEarlier B A lt nearX roomY roomX))
    (Nat.le_of_not_lt (fun lt => notEarlier A B lt nearY roomX roomY))

def radius (n h : Nat → Nat) (w : Nat) := 1+max (h w) (h (w+1))+n w+n (w+1)
def Room (c : Nat) (n h : Nat → Nat) (w : Nat) :=
  c+2+max (n w) (n (w+1))+2*radius n h w ≤ w

theorem adjacent {c w x y : Nat} {n h : Nat → Nat}
    (a : TimeAt w c (n w) (h w) x) (b : TimeAt (w+1) c (n (w+1)) (h (w+1)) y)
    (room : Room c n h w) : x=y := by
  obtain ⟨xl,xh,A⟩ := a
  obtain ⟨yl,yh,B⟩ := b
  unfold Room at room
  apply locked (span:=radius n h w) A B
  · dsimp [radius]; omega
  · dsimp [radius]; omega
  · omega
  · omega

/-- A putative early collision at every width in the band would give
one and the same physical black-slab age at both endpoints. -/
theorem some_free {L W c : Nat} (n h : Nat → Nat) (lo : L ≤ W)
    (room : ∀ w, L ≤ w → w < W → Room c n h w)
    (ends : L+h L+n L+n W < W) :
    ∃ w, L ≤ w ∧ w ≤ W ∧ ¬∃ t, TimeAt w c (n w) (h w) t := by
  classical
  refine Classical.byContradiction fun noneFree => ?_
  have all : ∀ w, L ≤ w → w ≤ W → ∃ t, TimeAt w c (n w) (h w) t := by
    intro w hw hW
    by_cases ht : ∃ t, TimeAt w c (n w) (h w) t
    · exact ht
    · exact (noneFree ⟨w, hw, hW, ht⟩).elim
  obtain ⟨t,init⟩ := all L (Nat.le_refl L) lo
  have propagate (k : Nat) : L+k ≤ W → TimeAt (L+k) c (n (L+k)) (h (L+k)) t := by
    induction k with
    | zero => simpa using (fun _ : L ≤ W => init)
    | succ k ih =>
      intro fit
      obtain ⟨s,ev⟩ := all (L+(k+1)) (by omega) fit
      have atNext : TimeAt (L+k+1) c (n (L+k+1)) (h (L+k+1)) s := ev
      have same := adjacent (ih (by omega)) atNext (room (L+k) (by omega) (by omega))
      exact same ▸ ev
  have right := propagate (W-L) (by omega)
  rw [show L+(W-L)=W by omega] at right
  have a := init.2.1
  have b := right.1
  omega

end Ruliology.CellularAutomata.Rule30HorizontalVocabulary.BandFreeze

/-! A cofinal 117/100 lower coefficient for the original centered
singleton vocabulary via rigidity of black-slab collision ages. -/
namespace Ruliology.CellularAutomata.Rule30HorizontalVocabulary.BandRate

open Ruliology.CellularAutomata Rule30Jen Rule30HorizontalDiversity
open FlexibleSpacing FiniteCarpet BandFreeze

def low (s : Nat) := 28200*s
def high (s : Nat) := 38700*s
def cutoff (s : Nat) := 6579*s
def extra (w : Nat) := w/12
def horizon (w : Nat) := 2*extra w
def past (w : Nat) := 13*w/150+2

private theorem bounds {s w : Nat} (large : 40 ≤ s) (lower : low s ≤ w) (upper : w ≤ high s) :
    past w ≤ cutoff s ∧ cutoff s+2+2*past w ≤ w ∧
    117*w ≤ 100*(w+extra w+past w+1) := by
  dsimp [past,extra,cutoff,low,high] at *
  omega

private theorem rooms {s w : Nat} (large : 40 ≤ s) (lower : low s ≤ w) (_upper : w < high s) :
    Room (cutoff s) past horizon w := by
  dsimp [Room,radius,past,horizon,extra,cutoff,low,high] at *
  omega

private theorem endpoints {s : Nat} (large : 40 ≤ s) :
    low s+horizon (low s)+past (low s)+past (high s) < high s := by
  dsimp [low,high,horizon,extra,past]
  omega

theorem absent_at_one_width {s : Nat} (large : 40 ≤ s) :
    ∃ w, low s ≤ w ∧ w ≤ high s ∧ ¬∃ t, TimeAt w (cutoff s) (past w) (horizon w) t :=
  some_free past horizon (by dsimp [low,high]; omega) (fun _ a b => rooms large a b) (endpoints large)

/-- Each sufficiently large band contains a width at which the
centered vocabulary attains the stated coefficient up to a fixed
additive constant independent of the band. -/
theorem bands : ∃ D : Nat, ∀ s ≥ D, 40 ≤ s →
    ∃ w, low s ≤ w ∧ w ≤ high s ∧ 117*w ≤ 100*H w+100*D := by
  obtain ⟨D,base⟩ := TemporalRank.recurrent_almost_full_linear
  refine ⟨D,fun s ds large => ?_⟩
  have lo : low s ≤ high s := by dsimp [low,high]; omega
  have fit : cutoff s < high s := by dsimp [cutoff,high]; omega
  rcases vocabulary_or_black fit with many|often
  · have bound := base (high s) (by dsimp [high]; omega)
    refine ⟨high s,lo,Nat.le_refl _,?_⟩
    have scaling : 117*high s=100*(high s+cutoff s) := by
      simp only [high,cutoff]; omega
    rw [scaling]
    omega
  obtain ⟨T,old,black⟩ := often (cutoff s)
  obtain ⟨w,lower,upper,no⟩ := absent_at_one_width large
  obtain ⟨depth,room,rate⟩ := bounds large lower upper
  obtain ⟨ages,size,age,nd⟩ := TwinRepair.twin_sample (w:=w) (k:=extra w) (by dsimp [extra]; omega)
  have cat : Catalogue w (extra w) (horizon w) := ⟨ages,by omega,age,nd⟩
  have enough : w+extra w+past w+1 ≤ H w :=
    Nat.le_of_not_lt (fun small => no (shortfall_time black (by omega) room upper depth cat small))
  exact ⟨w,lower,upper,by omega⟩

theorem cofinal_117_over_100 : ∃ C : Nat, ∀ N : Nat, ∃ w ≥ N, 117*w ≤ 100*H w+C := by
  obtain ⟨D,rich⟩ := bands
  refine ⟨100*D,fun N => ?_⟩
  obtain ⟨w,lower,_,large⟩ := rich (N+D+40) (by omega) (by omega)
  exact ⟨w,by dsimp [low] at lower; omega,large⟩

end Ruliology.CellularAutomata.Rule30HorizontalVocabulary.BandRate

/-! In the frame of the singleton's western edge, a rightmost mismatch
advances exactly two sites per tick. A settled lane at a site of the
correct parity prevents a long match to an eventually periodic background. -/
namespace Ruliology.CellularAutomata.Rule30HorizontalVocabulary.ParityBarrier
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals

abbrev Field := Int → Bool
def evolve (x : Field) : Nat → Field
  | 0 => x
  | t+1 => fun j => rule (evolve x t (j-2)) (evolve x t (j-1)) (evolve x t j)

def edgeRow (t : Nat) (j : Int) := cell t (j-t)

theorem evolved_edge (a n : Nat) (j : Int) :
    evolve (edgeRow a) n j = edgeRow (a+n) j := by
  induction n generalizing j with
  | zero => simp [evolve]
  | succ n ih =>
    simp only [evolve,ih]
    change rule (cell (a+n) (j-2-(a+n:Nat))) (cell (a+n) (j-1-(a+n:Nat))) (cell (a+n) (j-(a+n:Nat))) = _
    change _ = rule (cell (a+n) (j-(a+(n+1):Nat)-1)) (cell (a+n) (j-(a+(n+1):Nat))) (cell (a+n) (j-(a+(n+1):Nat)+1))
    congr 1 <;> congr 1 <;> omega

/-- Spatial periodic extension is specified directly by its q-bit period word. -/
def Periodic (q : Nat) (y : Field) := ∀ j : Int, y (j+q)=y j

theorem evolve_periodic {q : Nat} {y : Field} (period : Periodic q y) (n : Nat) :
    Periodic q (evolve y n) := by
  induction n with
  | zero => exact period
  | succ n ih =>
    intro j
    simp only [evolve,show j+(q:Int)-2=j-2+q by omega,show j+(q:Int)-1=j-1+q by omega,
      ih (j-2),ih (j-1),ih j]

theorem invariant_mul {q : Nat} {y : Field} (period : Periodic q y) (j k : Int) :
    y (j+k*q) = y j := by
  have up (n : Nat) (i : Int) : y (i+(n:Int)*q)=y i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul,←Int.add_assoc,period,ih]
  cases k with
  | ofNat n => exact up n j
  | negSucc n =>
    have back := up (n+1) (j+Int.negSucc n*q)
    have restore : j+Int.negSucc n*q+((n+1:Nat):Int)*q=j := by
      rw [Int.negSucc_eq,Int.neg_mul,Int.natCast_succ]
      omega
    exact (restore ▸ back).symm

theorem periodic_multiple {q Q : Nat} {y : Field} (period : Periodic q y) (dvd : q∣Q) :
    Periodic Q y := by
  obtain ⟨n,rfl⟩ := dvd
  intro j
  rw [Int.natCast_mul,Int.mul_comm]
  exact invariant_mul period j n

private theorem reduce_position {q : Nat} {y : Field} (period : Periodic q y) (j : Int) :
    y j=y (j%q) := by
  have step := invariant_mul period (j%q) (j/q)
  rwa [Int.emod_add_ediv_mul] at step

theorem periodic_ext {q : Nat} (pos : 0<q) {x y : Field}
    (xp : Periodic q x) (yp : Periodic q y) (bits : ∀ i<q,x i=y i) : x=y := by
  funext j
  rw [reduce_position xp j,reduce_position yp j]
  have lo := Int.emod_nonneg j (by omega : (q:Int)≠0)
  have hi := Int.emod_lt_of_pos j (by omega : (0:Int)<q)
  simpa [Int.toNat_of_nonneg lo] using bits (j%(q:Int)).toNat (by omega)

theorem evolve_add (x : Field) (s n : Nat) :
    evolve x (s+n)=evolve (evolve x s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext j
    change rule (evolve x (s+n) (j-2)) (evolve x (s+n) (j-1)) (evolve x (s+n) j)=_
    rw [ih]; rfl

/-- By time 2^q the complete orbit of a spatially q-periodic background
has already seen the state it currently occupies. -/
theorem periodic_state_returns {q n : Nat} {y : Field} (pos : 0<q)
    (period : Periodic q y) (late : 2^q≤n) : ∃ h<n, evolve y n=evolve y h := by
  classical
  let key (t : Nat) := Rule30LeftUnbounded.code (fun i => evolve y t i) q
  obtain ⟨a,b,lt,top,eq⟩ : ∃ a b : Nat, a<b ∧ b≤2^q ∧ key a=key b := by
    apply Classical.byContradiction
    intro no
    have inj (i j : Nat) (hi : i<2^q+1) (hj : j<2^q+1) (e : key i=key j) : i=j := by
      rcases Nat.lt_trichotomy i j with h|h|h
      · exact False.elim (no ⟨i,j,h,by omega,e⟩)
      · exact h
      · exact False.elim (no ⟨j,i,h,by omega,e.symm⟩)
    have bound := Rule30LeftUnbounded.pigeonhole (2^q) (2^q+1) key
      (fun t _ => Rule30LeftUnbounded.code_lt _ _) inj
    omega
  have states := periodic_ext pos (evolve_periodic period a) (evolve_periodic period b)
    (Rule30LeftUnbounded.code_inj _ _ q eq)
  refine ⟨a+(n-b),by omega,?_⟩
  calc
    evolve y n=evolve y (b+(n-b)) := by rw [Nat.add_sub_of_le (by omega : b≤n)]
    _ = evolve (evolve y b) (n-b) := evolve_add ..
    _ = evolve (evolve y a) (n-b) := by rw [states]
    _ = evolve y (a+(n-b)) := (evolve_add ..).symm

end Ruliology.CellularAutomata.Rule30HorizontalVocabulary.ParityBarrier

/-! Local, fixed-lag returns use the same 2p-bit reconstruction as global
periodic points, but impose no periodicity outside the observed interval.
Both the spatial origin and the starting age may vary between samples. -/
namespace Ruliology.CellularAutomata.Rule30HorizontalVocabulary.ReturnWindows
open Ruliology.CellularAutomata Rule30Jen Rule30LeftUnbounded

def patch (n t : Nat) (east : Int) :=
  (List.range n).map (fun d : Nat => cell t (east-(d:Int)))
def ReturnsAt (p n t : Nat) (east : Int) := patch n t east = patch n (t+p) east

theorem patch_eq {n t u : Nat} {a b : Int} : patch n t a = patch n u b ↔
    ∀ d<n, cell t (a-(d:Int)) = cell u (b-(d:Int)) := by
  simp [patch,List.map_inj_left]

private theorem align {t u : Nat} {a b c d : Int} (eq : cell t a = cell u b)
    (x : a=c) (y : b=d) : cell t c = cell u d := x ▸ y ▸ eq

private theorem cone_CampaignReturnWindows (r : Nat) {t u : Nat} {x y : Int}
    (eq : ∀ j : Nat, j≤2*r → cell t (x+j) = cell u (y+j)) :
    cell (t+r) (x+r) = cell (u+r) (y+r) := by
  induction r generalizing x y with
  | zero => simpa using eq 0 (by omega)
  | succ r ih =>
    have part (k : Nat) (bound : k≤2) : cell (t+r) ((x+k)+r) = cell (u+r) ((y+k)+r) := by
      apply ih
      intro j hj
      apply align (eq (k+j) (by omega)) <;> omega
    have E0 := part 0 (by omega)
    have E1 := part 1 (by omega)
    have E2 := part 2 (by omega)
    change rule (cell (t+r) (x+(r+1:Nat)-1)) (cell (t+r) (x+(r+1:Nat)))
      (cell (t+r) (x+(r+1:Nat)+1)) = _
    change _ = rule (cell (u+r) (y+(r+1:Nat)-1)) (cell (u+r) (y+(r+1:Nat)))
      (cell (u+r) (y+(r+1:Nat)+1))
    congr 1
    · apply align E0 <;> omega
    · apply align E1 <;> omega
    · apply align E2 <;> omega

/-- All bits strictly east of a mark in its light cone_CampaignReturnWindows and the final
right-moving cell uniquely determine the original mark. -/
theorem left_cancel (r : Nat) {t u : Nat} {x y : Int}
    (eq : ∀ j : Nat, 0<j → j≤2*r → cell t (x+j) = cell u (y+j))
    (out : cell (t+r) (x+r) = cell (u+r) (y+r)) : cell t x = cell u y := by
  induction r with
  | zero => simpa using out
  | succ r ih =>
    have part (k : Nat) (pos : 0<k) (cap : k≤2) :
        cell (t+r) ((x+k)+r) = cell (u+r) ((y+k)+r) := by
      apply cone_CampaignReturnWindows
      intro j hj
      apply align (eq (k+j) (by omega) (by omega)) <;> omega
    have a : cell (t+r) ((x+1)+r) = cell (u+r) ((y+1)+r) := part 1 (by decide) (by decide)
    have b : cell (t+r) ((x+2)+r) = cell (u+r) ((y+2)+r) := part 2 (by decide) (by decide)
    have step (v : Nat) (z : Int) :
        cell (v+(r+1)) (z+(r+1:Nat)) =
        rule (cell (v+r) (z+r)) (cell (v+r) ((z+1)+r)) (cell (v+r) ((z+2)+r)) := by
      change rule _ _ _ = _
      congr 1 <;> congr 1 <;> omega
    rw [step,step,a,b] at out
    exact ih (fun j hj cap => eq j hj (by omega)) (by simpa [rule] using out)

theorem reconstruct {p n t u : Nat} (pos : 0<p) {x y : Int}
    (rt : ReturnsAt p n t x) (ru : ReturnsAt p n u y)
    (head : ∀ d<n, d<2*p → cell t (x-(d:Int)) = cell u (y-(d:Int))) :
    patch n t x = patch n u y := by
  apply patch_eq.mpr
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro dn
    by_cases small : d<2*p
    · exact head d dn small
    · apply left_cancel p
      · intro j hj cap
        have used := ih (d-j) (by omega) (by omega)
        apply align used <;> omega
      · have a := patch_eq.mp rt (d-p) (by omega)
        have b := patch_eq.mp ru (d-p) (by omega)
        have used := a.symm.trans ((ih (d-p) (by omega) (by omega)).trans b)
        apply align used <;> omega

end Ruliology.CellularAutomata.Rule30HorizontalVocabulary.ReturnWindows

/-! For a fixed b, a centered observation omitting only the first b cells
of the western edge is a first visit at nearly every age. The local bound
on the exceptional count is independent of the length of the age interval;
its onset is allowed to depend on that length. -/
namespace Ruliology.CellularAutomata.Rule30HorizontalVocabulary.SparseReturns
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30LeftUnbounded Rule30HorizontalDiversity
open Ruliology.CellularAutomata.Rule30HorizontalVocabulary.ReturnWindows

def Exceptional (b t : Nat) := ∃ a<t, row (t-b) a = row (t-b) t

theorem lag_bound {b J a t : Nat} (bj : b≤J) (jt : J≤t) (early : a<t)
    (same : row (t-b) a=row (t-b) t) (black : D J t=true) : t-a≤J := by
  have bit := readRow same ((J:Int)-t) (by omega) (by omega)
  apply Nat.le_of_not_gt
  intro big
  rw [cell_eq_false_of_lt a _ (by omega)] at bit
  exact Bool.noConfusion (bit.trans black)

private theorem younger {u t w : Nat} (lt : u<t) (cap : t≤w) : row w u ≠ row w t := by
  intro eq
  have h := readRow eq (-(t:Int)) (by omega) (by omega)
  rw [cell_eq_false_of_lt u _ (by omega),cell_left_edge] at h
  contradiction

private theorem narrow {k w a t : Nat} (room : k≤w) (eq : row w a=row w t) : row k a=row k t := by
  apply List.map_congr_left
  intro j hj
  have := List.mem_range.mp hj
  exact readRow eq (-(j:Int)) (by omega) (by omega)

def BadWidth (b w : Nat) := ∃ t≤w+b, ∃ a<t, row w a=row w t

theorem bad_has_exception {b w : Nat} (bad : BadWidth b w) :
    ∃ i≤b, Exceptional b (w+i) := by
  obtain ⟨t,top,a,lt,eq⟩ := bad
  have after : w<t := Nat.lt_of_not_ge (fun cap => younger lt cap eq)
  refine ⟨t-w,by omega,?_⟩
  rw [show w+(t-w)=t by omega]
  exact ⟨a,lt,narrow (by omega) eq⟩

end Ruliology.CellularAutomata.Rule30HorizontalVocabulary.SparseReturns

/-! A finite time return has a spatially periodic interior. Two parities
of settled diagonals would therefore exclude *all* returns at fixed distance
from the edge. No restriction on the earlier age or on its lag is imposed. -/
namespace Ruliology.CellularAutomata.Rule30HorizontalVocabulary.EdgePeriod
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30HorizontalDiversity Rule30LeftUnbounded
open ParityBarrier ReturnWindows SparseReturns

private theorem periodic_extend {a B E q : Nat} (pos : 0<q)
    (copy : ∀ g : Nat, B≤g → g≤E → edgeRow a g=edgeRow a ((g:Int)+q)) :
    ∃ y : Field, Periodic q y ∧ ∀ j : Int, B≤j → j≤E → edgeRow a j=y j := by
  let y : Field := fun j => edgeRow a ((B:Int)+(j-B)%q)
  refine ⟨y,?_,?_⟩
  · intro j
    dsimp [y]
    rw [show j+(q:Int)-B=j-B+1*q by omega,Int.add_mul_emod_self_right]
  · have same (h : Nat) (limit : B+h≤E) :
        edgeRow a ((B+h:Nat):Int)=edgeRow a ((B+h%q:Nat):Int) := by
      induction h using Nat.strongRecOn with
      | ind h ih =>
        by_cases lt : h<q
        · rw [Nat.mod_eq_of_lt lt]
        · have recur := ih (h-q) (by omega) (by omega)
          have equal := copy (B+(h-q)) (by omega) (by omega)
          rw [show ((B+(h-q):Nat):Int)+q=(B+h:Nat) by omega] at equal
          have m : (h-q)%q=h%q := calc
            _ = ((h-q)+q)%q := by simp
            _ = h%q := by rw [show h-q+q=h by omega]
          rw [m] at recur
          exact equal.symm.trans recur
    intro j left right
    let h := (j-B).toNat
    have hj : j=(B+h:Nat) := by dsimp [h]; omega
    rw [hj]
    simpa [y,Int.natCast_emod,show (B:Int)+h-B=h by omega] using same h (by omega)

/-- A lag-p repeat at a fixed edge offset yields an interior with spatial
period at most 4^p. The prescribed eastern endpoint E is independent of age. -/
theorem local_return_model {b p E a : Nat} (pos : 0<p)
    (same : ∀ j : Int, b ≤ j → j ≤ (b+2^(2*p)+E:Nat) →
      cell a (j-a)=cell (a+p) (j-a)) :
    ∃ q, 0<q ∧ q≤2^(2*p) ∧ ∃ y : Field, Periodic q y ∧
      ∀ j : Int, (b+2^(2*p):Nat)≤j → j≤E → edgeRow a j=y j := by
  let N := 2^(2*p)
  let x (i : Nat) : Int := (b+i+E:Nat)- (a:Int)
  let key (i : Nat) := code (fun h : Nat => cell a (x i-h)) (2*p)
  obtain ⟨i,j,lt,big,eq⟩ : ∃ i j : Nat, i<j ∧ j≤N ∧ key i=key j := by
    apply Classical.byContradiction
    intro no
    have inj (i j : Nat) (hi : i<N+1) (hj : j<N+1) (e : key i=key j) : i=j := by
      rcases Nat.lt_trichotomy i j with h|h|h
      · exact False.elim (no ⟨i,j,h,by omega,e⟩)
      · exact h
      · exact False.elim (no ⟨j,i,h,by omega,e.symm⟩)
    have tooMany := pigeonhole N (N+1) key (fun i _ => code_lt _ _) inj
    omega
  have returned (r : Nat) (inside : r≤N) : ReturnsAt p (E+1) a (x r) := by
    apply patch_eq.mpr
    intro d hd
    let g : Int := (b+r+E:Nat)-d
    have natBound : b+r+E ≤ b+2^(2*p)+E := by dsimp [N] at inside; omega
    have upper : g ≤ (b+2^(2*p)+E:Nat) := by
      dsimp [g]
      have h1 : ((b+r+E:Nat):Int) - (d:Int) ≤ ((b+r+E:Nat):Int) :=
        Int.sub_le_self _ (Int.natCast_nonneg d)
      have h2 : ((b+r+E:Nat):Int) ≤ ((b+2^(2*p)+E:Nat):Int) := (Int.ofNat_le).mpr natBound
      exact Int.le_trans h1 h2
    have hit := same g (by dsimp [g]; omega) upper
    simpa only [show x r-(d:Int)=g-a by dsimp [x,g]; omega] using hit
  have equal := reconstruct pos (returned i (by omega)) (returned j big)
    (fun d _ dh => code_inj _ _ _ eq d dh)
  refine ⟨j-i,by omega,by omega,periodic_extend (by omega) ?_⟩
  intro g lo hi
  let d := b+i+E-g
  have h := patch_eq.mp equal d (by dsimp [d,N] at *; omega)
  unfold edgeRow
  rw [show x i-(d:Int)=(g:Int)-a by dsimp [x,d]; omega,
    show x j-(d:Int)=(g:Int)+(j-i:Nat)-a by dsimp [x,d,N] at *; omega] at h
  exact h

theorem return_model {b p E a : Nat} (pos : 0<p)
    (late : b+2^(2*p)+E≤a) (same : row (a+p-b) a=row (a+p-b) (a+p)) :
    ∃ q, 0<q ∧ q≤2^(2*p) ∧ ∃ y : Field, Periodic q y ∧
      ∀ j : Int, (b+2^(2*p):Nat)≤j → j≤E → edgeRow a j=y j := by
  apply local_return_model pos
  intro j lo hi
  exact readRow same _ (by omega) (by omega)

def ExcludesPeriodic := ∀ b q : Nat, 0 < q → ∃ E ≥ b, ∃ T, ∀ a ≥ T, ∀ y : Field,
  Periodic q y → ¬∀ j : Int, b ≤ j → j ≤ E → edgeRow a j=y j

theorem no_fixed_lag_of_exclusion (exclude : ExcludesPeriodic) {p : Nat} (pos : 0<p) (b : Nat) :
    ∃ A, ∀ a≥A, row (a+p-b) a ≠ row (a+p-b) (a+p) := by
  let N := 2^(2*p)
  obtain ⟨E,_,T,barrier⟩ := exclude (b+N) (lcmAll N) (lcmAll_pos N)
  refine ⟨b+N+E+T,fun a late same => ?_⟩
  obtain ⟨q,positive,small,y,per,contact⟩ := return_model (E:=E) pos (by dsimp [N] at *; omega) same
  exact barrier a (by omega) y (periodic_multiple per (dvd_lcmAll N q positive small)) contact

/-- Under cofinal settled diagonals on both parities, every bounded-offset
exception eventually disappears, even allowing the repeat lag to vary. -/
theorem eventual_offset_of_exclusion (exclude : ExcludesPeriodic) (b : Nat) : ∃ T, ∀ t≥T, ¬Exceptional b t := by
  obtain ⟨J,bj,U,black⟩ := D_infinitely_many_black b
  have uniform (K : Nat) : ∃ A, ∀ p≤K, 0<p → ∀ a≥A, row (a+p-b) a≠row (a+p-b) (a+p) := by
    induction K with
    | zero => exact ⟨0,fun _ h pos => by omega⟩
    | succ k ih =>
      obtain ⟨A,old⟩ := ih
      obtain ⟨B,new⟩ := no_fixed_lag_of_exclusion exclude (Nat.succ_pos k) b
      refine ⟨max A B,fun p inside pos a late => ?_⟩
      by_cases before : p≤k
      · exact old p before pos a (by omega)
      · have e : p=k+1 := by omega
        exact e ▸ new a (by omega)
  obtain ⟨A,exclude⟩ := uniform J
  refine ⟨A+J+U,fun t late ⟨a,lt,eq⟩ => ?_⟩
  have cap := lag_bound (by omega : b≤J) (by omega) lt eq (black t (by omega))
  exact exclude (t-a) cap (by omega) a (by omega) (by simpa [Nat.add_sub_of_le (Nat.le_of_lt lt)] using eq)

/-- Conditional resolution of the fixed-offset first-visit property.
The exact quantifiers of the parity premise are in BothParities. -/
theorem clean_of_exclusion (barrier : ExcludesPeriodic) (b : Nat) :
    ∃ W, ∀ w≥W, ∀ t≤w+b, Fresh w t := by
  obtain ⟨W,exclude⟩ := eventual_offset_of_exclusion barrier b
  refine ⟨W,fun w late t ht a lt eq => ?_⟩
  obtain ⟨i,_,bad⟩ := bad_has_exception (show BadWidth b w from ⟨t,ht,a,lt,eq⟩)
  exact exclude _ (by omega) bad

end Ruliology.CellularAutomata.Rule30HorizontalVocabulary.EdgePeriod

/-! Settled white and black diagonals two apart determine an adjacent
pair in the preceding row. A cyclic spatial background copying the edge
would copy progressively farther west under backward reconstruction. -/
namespace Ruliology.CellularAutomata.Rule30HorizontalVocabulary.BackwardBarrier
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30LeftUnbounded
open ParityBarrier

def Match (l r : Int) (x y : Field) := ∀ i : Int, l ≤ i → i ≤ r → x i=y i

theorem forward {l r : Int} {x y : Field} (obs : Match l r x y) (n : Nat) :
    Match (l+2*n) r (evolve x n) (evolve y n) := by
  induction n with
  | zero => simpa [evolve] using obs
  | succ n ih =>
    intro i lo hi
    simp only [evolve,ih (i-2) (by omega) (by omega),ih (i-1) (by omega) (by omega),
      ih i (by omega) hi]

/-- J and J+2 settled to white and black, respectively, give the input
pair at J,J+1. Left permutivity then recovers every preceding bit. -/
theorem restore {l r J : Int} {x y : Field}
    (obs : Match l r (evolve x 1) (evolve y 1))
    (room : l ≤ J ∧ J+3 ≤ r)
    (wall : x J=y J) (bx : x (J+2)=true) (by' : y (J+2)=true) :
    Match (l-2) J x y := by
  have recover (i : Int) (lo : l ≤ i+2) (hi : i+2 ≤ r)
      (b : x (i+1)=y (i+1)) (c : x (i+2)=y (i+2)) : x i=y i := by
    have step := obs (i+2) lo hi
    simp only [evolve,show i+2-2=i by omega,show i+2-1=i+1 by omega,rule,b,c] at step
    exact Bool.xor_left_inj.mp step
  have neighbor : x (J+1)=y (J+1) := by
    have step := obs (J+3) (by omega) room.2
    simpa only [evolve,show J+3-2=J+1 by omega,show J+3-1=J+2 by omega,
      rule,bx,by',Bool.true_or,Bool.xor_true,Bool.not_inj_iff] using step
  have read (n : Nat) (hz : l-2 ≤ J-n) :
      x (J-n)=y (J-n) ∧ x (J-n+1)=y (J-n+1) := by
    induction n with
    | zero => simpa using And.intro wall neighbor
    | succ n ih =>
      have ⟨b,c⟩ := ih (by omega)
      have e1 : J-(n+1:Nat)+1=J-n := by omega
      have e2 : J-(n+1:Nat)+2=J-n+1 := by omega
      exact ⟨recover _ (by omega) (by omega) (by rwa [e1]) (by rwa [e2]),by rwa [e1]⟩
  intro i lo hi
  have atI : J-((J-i).toNat:Nat)=i := by omega
  simpa only [atI] using (read (J-i).toNat (by omega)).1

/-- A temporally cyclic q-periodic model is impossible uniformly in
its spatial phase and in all positive temporal periods at most cap. -/
theorem no_cyclic {q : Nat} (qp : 0 < q) (cap k : Nat) :
    ∃ E : Nat, ∃ T : Nat, ∀ a ≥ T, ∀ y : Field, Periodic q y →
      (∃ P : Nat, 0 < P ∧ P ≤ cap ∧ evolve y P=y) →
      ¬Match (-(q:Int)+2*k) E (edgeRow a) y := by
  induction k with
  | zero =>
    refine ⟨0,0,fun a _ y yp _ agree => ?_⟩
    have zero := agree (-(q:Int)) (by omega) (by omega)
    have one := agree 0 (by omega) (by omega)
    have vac : edgeRow a (-(q:Int))=false := cell_eq_false_of_lt a _ (by omega)
    have seed : edgeRow a 0=true := by simpa [edgeRow,D] using D_zero a
    have chain := yp (-(q:Int))
    rw [show -(q:Int)+(q:Int)=0 by omega,←one,←zero,seed,vac] at chain
    contradiction
  | succ k ih =>
    obtain ⟨E,T,barrier⟩ := ih
    obtain ⟨J,jlarge,w⟩ := D_infinitely_many_white (E+2*k+2*cap+5)
    obtain ⟨B,black⟩ := D_black_after_white w
    obtain ⟨U,white⟩ := w
    refine ⟨J+3,T+B+U+1,fun a late y yp model obs => ?_⟩
    obtain ⟨P,pp,pc,cyc⟩ := model
    let z := evolve y (P-1)
    have prev : evolve z 1=y := by
      rw [show evolve z 1=evolve y ((P-1)+1) from (evolve_add ..).symm,Nat.sub_add_cancel pp,cyc]
    have cycZ : evolve z P=z := by
      change evolve (evolve y (P-1)) P=evolve y (P-1)
      rw [←evolve_add,Nat.add_comm (P-1) P,evolve_add,cyc]
    have copied := forward obs (P-1)
    have zw : z J=false := by
      have h := copied J (by omega) (by omega)
      rw [evolved_edge] at h
      exact h.symm.trans (white _ (by omega))
    have zb : z ((J:Int)+2)=true := by
      have h := copied ((J:Int)+2) (by omega) (by omega)
      rw [evolved_edge] at h
      exact h.symm.trans (black _ (by omega))
    have input : Match (-(q:Int)+2*(k+1:Nat)) (J+3:Nat)
        (evolve (edgeRow (a-1)) 1) (evolve z 1) := by
      intro i lo hi
      rw [evolved_edge,Nat.sub_add_cancel (by omega : 1 ≤ a),prev]
      exact obs i lo hi
    have before := restore (J:=(J:Int)) input (by omega)
      ((white (a-1) (by omega)).trans zw.symm) (black (a-1) (by omega)) zb
    apply barrier (a-1) (by omega) z (evolve_periodic yp _) ⟨P,pp,pc,cycZ⟩
    intro i lo hi
    exact before i (by omega) (by omega)

/-- For each fixed left endpoint and fixed spatial period, a finite
interval excludes every such periodic model at all sufficiently late ages. -/
theorem no_periodic_strip (b q : Nat) (pos : 0 < q) :
    ∃ E ≥ b, ∃ T, ∀ a ≥ T, ∀ y : Field, Periodic q y →
      ¬Match b E (edgeRow a) y := by
  let R := 2^q
  let k := b+q+2*R
  obtain ⟨E,T,impossible⟩ := no_cyclic pos R k
  refine ⟨max E b,by omega,T,fun a late y yp obs => ?_⟩
  obtain ⟨h,lt,back⟩ := periodic_state_returns (n:=R) pos yp (Nat.le_refl _)
  have cycle : evolve (evolve y R) (R-h)=evolve y R := by
    rw [back,←evolve_add,Nat.add_sub_of_le (Nat.le_of_lt lt),back]
  apply impossible (a+R) (by omega) (evolve y R) (evolve_periodic yp R) ⟨R-h,by omega,by omega,cycle⟩
  intro i lo hi
  have hit := forward obs R i (by dsimp [k] at lo; omega) (by omega)
  rwa [evolved_edge] at hit

/-- The first repeated centered word of width w occurs at an age whose
difference from w tends to infinity. -/
theorem clean_initial_segment (b : Nat) : ∃ W, ∀ w ≥ W, ∀ t ≤ w+b, Fresh w t :=
  EdgePeriod.clean_of_exclusion no_periodic_strip b

end Ruliology.CellularAutomata.Rule30HorizontalVocabulary.BackwardBarrier


namespace Ruliology.CellularAutomata.Rule30HorizontalVocabulary
open Ruliology.CellularAutomata Rule30HorizontalDiversity

/-- **Finite-age sample.** At every width there are `w + ⌊6w/59⌋ + 1` ages,
all at most `w + 8⌊6w/59⌋`, whose words are pairwise distinct. -/
theorem vocabulary_sample (w : Nat) : ∃ ages : List Nat, ages.length = w + 6 * w / 59 + 1 ∧
    (∀ t ∈ ages, t ≤ w + 8 * (6 * w / 59)) ∧ (ages.map (row w)).Nodup :=
  Ruliology.CellularAutomata.Rule30HorizontalVocabulary.FourthRepair.four_sample (w := w) (k := 6 * w / 59) (by omega)

/-- **All-width lower bound.** `H w ≥ w + ⌊6w/59⌋ + 1` at every width. -/
theorem vocabulary_lower (w : Nat) : w + 6 * w / 59 + 1 ≤ H w :=
  Ruliology.CellularAutomata.Rule30HorizontalVocabulary.FourthRepair.four_lower w

/-- **Proportional width bands with coefficient `117/100`.** -/
theorem vocabulary_bands : ∃ D : Nat, ∀ s ≥ D, 40 ≤ s →
    ∃ w, 28200 * s ≤ w ∧ w ≤ 38700 * s ∧ 117 * w ≤ 100 * H w + 100 * D :=
  Ruliology.CellularAutomata.Rule30HorizontalVocabulary.BandRate.bands

/-- **Cofinal coefficient.** `117 w ≤ 100 H(w) + C` at arbitrarily large widths. -/
theorem vocabulary_cofinal : ∃ C : Nat, ∀ N : Nat, ∃ w ≥ N, 117 * w ≤ 100 * H w + C :=
  Ruliology.CellularAutomata.Rule30HorizontalVocabulary.BandRate.cofinal_117_over_100

/-- **Fresh initial ages.** For every fixed `b`, once `w` is large enough, ages
`0,...,w+b` carry pairwise distinct width-`w` words. -/
theorem fresh_initial_segment (b : Nat) :
    ∃ W, ∀ w ≥ W, ∀ t ≤ w + b, ∀ s < t, row w s ≠ row w t :=
  Ruliology.CellularAutomata.Rule30HorizontalVocabulary.BackwardBarrier.clean_initial_segment b

end Ruliology.CellularAutomata.Rule30HorizontalVocabulary
