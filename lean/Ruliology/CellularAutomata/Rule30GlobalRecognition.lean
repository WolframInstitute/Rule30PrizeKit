module

public import Ruliology.CellularAutomata.Rule30GlobalRecognition.GlobalQuotient
public import Ruliology.CellularAutomata.Rule30GlobalRecognition.GlobalWitness
public import Ruliology.CellularAutomata.Rule30QuadraticLeftPermutive

/-!
# The global single-seed center recognition quotient of the 256 elementary rules

There are precisely 35 different **infinite** center traces from the single
black seed. The first 27 bits identify the whole trace. All 35 classes can be
recognized using six adaptive observations, whereas seven fixed observations
are necessary and sufficient even if the observations can be at arbitrary
nonnegative times. This is an inverse problem: the rule family and seed are
known; no algorithm for computing the nth Rule 30 bit is asserted.

Proof: finite packed signatures, then 144 finite inductive certificates on
folded half-infinite rows (134 classification, 10 witness). Their phase and
position tags reduce infinite closure to finitely many local window checks.
Reflection and the no-101 invariant for rules 129 and 161 handle the remaining
classes. Seven disjoint time sets, including three unbounded residue bands,
force seven fixed queries; a six-level tree with 35 distinct leaves reaches
the binary information bound. Every certificate is checked by `decide +kernel`,
not `native_decide`. No claim about any of the three prize problems is made.

This extends the target-specific recognition perspective of Jonathan Hill's
PR #980. The OEIS Index to Elementary Cellular Automata catalogs center-column
sequences; we make no claim of priority for knowing individual sequences.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GlobalRecognition

/-- The actual kit evolution with the Wolfram-coded elementary rule. -/
def centerForRule (r t : Nat) : Bool :=
  Rule30QuadraticLeftPermutive.evolve (GlobalRecognition.ruleBit r)
    Rule30QuadraticLeftPermutive.singleSeed t 0

theorem kit_evolution (r t : Nat) (x : Int) :
    Rule30QuadraticLeftPermutive.evolve (GlobalRecognition.ruleBit r)
      Rule30QuadraticLeftPermutive.singleSeed t x = GlobalRecognition.evolve r t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp only [Rule30QuadraticLeftPermutive.evolve,GlobalRecognition.evolve,GlobalRecognition.next,ih]

theorem centerForRule_eq (r t : Nat) : centerForRule r t=GlobalRecognition.evolve r t 0 := kit_evolution r t 0

theorem rule30_center (t : Nat) : centerForRule 30 t=Rule30Prize.center t := by
  rw [centerForRule_eq,Rule30Prize.center]
  have h : ∀ t x, GlobalRecognition.evolve 30 t x = Rule30Jen.cell t x := by
    intro t x
    induction t generalizing x with
    | zero => rfl
    | succ t ih =>
      simp only [GlobalRecognition.evolve,GlobalRecognition.next,Rule30Jen.cell,ih]
      exact (by decide +kernel : ∀ a b c : Bool, GlobalRecognition.ruleBit 30 a b c = Rule30Jen.rule a b c) _ _ _
  exact h t 0

/-- Exact recognition of infinite central traces by the 27-bit signature. -/
theorem trace_iff (r s : Nat) (hr : r<256) (hs : s<256) :
    DecisionQuotient.signature r=DecisionQuotient.signature s ↔ ∀ t, centerForRule r t=centerForRule s t := by
  simp only [centerForRule_eq]
  exact GlobalQuotient.signature_all_time_iff r s hr hs

/-- The list of signatures is a complete, realized, duplicate-free index of
    all 35 distinct infinite center-trace classes. -/
theorem global_classes : DecisionQuotient.quotientWords.length=35 ∧ DecisionQuotient.quotientWords.Nodup ∧
    (∀ r, r<256 → DecisionQuotient.signature r∈DecisionQuotient.quotientWords) ∧
    (∀ a, a∈DecisionQuotient.quotientWords → ∃ r, r<256 ∧ DecisionQuotient.signature r=a) ∧
    (∀ r s, r<256 → s<256 → (DecisionQuotient.signature r=DecisionQuotient.signature s ↔ ∀ t, centerForRule r t=centerForRule s t)) := by
  simpa only [centerForRule_eq] using GlobalQuotient.global_classes

/-- A list of arbitrary nonnegative observation times recognizes an entire
    infinite center trace if agreement at those times forces all-time agreement. -/
def FixedRecognizes (q : List Nat) : Prop :=
  ∀ r s, r<256 → s<256 → (∀ t, t∈q → centerForRule r t=centerForRule s t) →
    ∀ t, centerForRule r t=centerForRule s t

/-- Seven fixed observations are sufficient and necessary, with no horizon
    restriction on the competing query lists. -/
theorem fixed_optimal : FixedRecognizes DecisionQuotient.fixed ∧ DecisionQuotient.fixed.length=7 ∧
    ∀ q, FixedRecognizes q → 7≤q.length := by
  refine ⟨?_,by decide,?_⟩
  · simpa only [FixedRecognizes,centerForRule_eq,GlobalQuotient.GlobalFixedRecognition] using GlobalQuotient.fixed_upper
  · intro q h
    apply GlobalWitness.global_fixed_lower q
    simpa only [FixedRecognizes,centerForRule_eq,GlobalWitness.GlobalFixedRecognizes] using h

/-- A six-level adaptive tree recognizes the complete global trace class;
    every tree recognizing all classes has depth at least six, regardless of
    the time indices queried. -/
theorem adaptive_optimal : DecisionQuotient.TreeActualRecognition DecisionQuotient.decisionTree ∧
    DecisionQuotient.decisionTree.depth=6 ∧
    ∀ tr, DecisionQuotient.TreeActualRecognition tr → 6≤tr.depth := GlobalQuotient.adaptive_global_optimal

end Ruliology.CellularAutomata.Rule30GlobalRecognition
