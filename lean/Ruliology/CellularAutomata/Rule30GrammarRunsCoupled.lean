module

public import Ruliology.CellularAutomata.Rule30WhiteTenWall
public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen

/-!
# A finite coupled length bound for long white runs and short even black runs

A configuration has leftmost black at -W and arbitrary east. Suppose
column 0 on [0,B) is P-periodic there and is a concatenation of complete
blocks `0^r 1^m` with r ≥ 8 and m in {2,4}. Then B + 6 ≤ 7 W + 14 P.
Both the run lengths and their order may vary. Periodicity is needed
only for the finite center segment. `Blocks c B 0` records the partition
by its endpoints and includes the empty segment.

`Rule30GrammarRuns.not_eventually_grammar` excludes a larger alphabet
on the single seed. Here two changes in the response of column 1 give
a finite bound for arbitrary east. A hit at a white tick forces hits
at all later whites except possibly the first of each run. A hit at
a first white forces hits at all later whites. Use the public responses
of `Rule30WhiteTenWall` and apply `Rule30FiniteMaskedJen.window_jen_col`
three times. The intermediate comparison starts at a tick, so no extra
period is needed for a transition block.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GrammarRunsCoupled

open Rule30Jen Rule30Realization Rule30FiniteMaskedJen
open Rule30WhiteTenWall (evol_step latch after_at resp_two resp_four)

/-- A partition of [s,B) by consecutive white and black runs.
In a block [s,b), a marks the first black. -/
inductive Blocks (c : Int → Bool) (B : Nat) : Nat → Prop where
  | done : Blocks c B B
  | more {s a b : Nat} (long : s+8 ≤ a) (len : b = a+2 ∨ b = a+4)
      (wh : ∀ t, s ≤ t → t < a → evol c t 0 = false)
      (bl : ∀ t, a ≤ t → t < b → evol c t 0 = true)
      (rest : Blocks c B b) : Blocks c B s

def First (c : Int → Bool) (t : Nat) : Prop :=
  t = 0 ∨ evol c (t-1) 0 = true

private theorem first_two {c : Int → Bool} {B s : Nat} (run : Blocks c B s) (hs : s < B) :
    evol c s 0 = false ∧ evol c (s+1) 0 = false := by
  cases run with
  | done => omega
  | more long len wh bl rest => exact ⟨wh s (by omega) (by omega), wh (s+1) (by omega) (by omega)⟩

/-- Two black ticks together preserve the OR. The second site's update
needs only the three eastern bits at the intermediate tick. -/
private theorem two_black {c : Int → Bool} {t : Nat}
    (h : evol c t 0 = true) (h' : evol c (t+1) 0 = true)
    (on : (evol c t 1 || evol c t 2) = true) :
    (evol c (t+2) 1 || evol c (t+2) 2) = true := by
  have law : ∀ x y v z : Bool, (x || y) = true →
      (rule true (rule true x y) v || rule (rule true x y) v z) = true := by decide
  show (evol c (t+1+1) 1 || evol c (t+1+1) 2) = true
  rw [evol_step c (t+1) 0 1 2 (by decide) (by decide),
      evol_step c (t+1) 1 2 3 (by decide) (by decide), h',
      evol_step c t 0 1 2 (by decide) (by decide), h]
  exact law _ _ _ _ on

/-- A hit propagates to a later white if the earlier white was first
or if the later white is not first. Neither time must be a period cut. -/
theorem hit_propagates {c : Int → Bool} {B s : Nat} (run : Blocks c B s) :
    ∀ u v, s ≤ u → u ≤ v → v < B →
    evol c u 0 = false → evol c v 0 = false → evol c u 1 = true →
    (First c u ∨ ¬ First c v) → evol c v 1 = true := by
  induction run with
  | done => intro u v su uv vb; omega
  | @more s a b long len wh bl rest ih =>
    intro u v su uv vb wu wv hit cond
    by_cases nextBlock : b ≤ u
    · exact ih u v nextBlock uv vb wu wv hit cond
    have ua : u < a := by
      by_cases h : u < a
      · exact h
      · have bad := bl u (by omega) (by omega)
        rw [wu] at bad
        contradiction
    have stays (j : Nat) (uj : u ≤ j) (ja : j ≤ a) : evol c j 1 = true := by
      have l := latch c 0 u hit (j-u) (fun k hk => wh (u+k) (by omega) (by omega))
      rw [show u+(j-u) = j by omega] at l
      exact l
    by_cases inside : v < b
    · by_cases va : v < a
      · exact stays v uv (by omega)
      · have bad := bl v (by omega) inside
        rw [wv] at bad
        contradiction
    have fb : First c b := Or.inr (bl (b-1) (by omega) (by omega))
    obtain ⟨wb,wb'⟩ := first_two rest (by omega)
    have ba := bl a (by omega) (by omega)
    have ba1 := bl (a+1) (by omega) (by omega)
    rcases cond with fu|nv
    · have eq : u = s := by
        rcases fu with e|prev
        · omega
        · by_cases eq : u = s
          · exact eq
          · rw [wh (u-1) (by omega) (by omega)] at prev
            contradiction
      have after := after_at c 0 u a (by omega) stays ba
      have hb : evol c b 1 = true := by
        rcases len with e|e
        · rw [e]
          exact resp_two c 0 a after ba1
        · have ba2 := bl (a+2) (by omega) (by omega)
          have ba3 := bl (a+3) (by omega) (by omega)
          rw [e]
          exact resp_four c 0 a after ba1 ba2 ba3
      exact ih b v (by omega) (by omega) vb wb wv hb (Or.inl fb)
    · have bv : b < v := by
        by_cases e : b = v
        · exact False.elim (nv (e ▸ fb))
        · omega
      have hit2 := two_black ba ba1 (by rw [stays a (by omega) (by omega)] <;> rfl)
      have pair : (evol c b 1 || evol c b 2) = true := by
        rcases len with e|e
        · rw [e]
          exact hit2
        · have ba2 := bl (a+2) (by omega) (by omega)
          have ba3 := bl (a+3) (by omega) (by omega)
          rw [e]
          exact two_black ba2 ba3 hit2
      have hb : evol c (b+1) 1 = true := by
        rw [evol_step c b 0 1 2 (by decide) (by decide), wb]
        unfold rule
        rw [pair] <;> rfl
      exact ih (b+1) v (by omega) (by omega) vb wb' wv hb (Or.inr nv)

/-! ### Three finite windows -/

def PeriodOn (c : Int → Bool) (B P : Nat) : Prop :=
  ∀ t, t+P < B → evol c (t+P) 0 = evol c t 0

/-- A mismatch supplies both colors on white ticks in the window.
At positive starting times the two whites have the same first-run status. -/
theorem window_change {c : Int → Bool} {B P W : Nat}
    (edge : c (-(W : Int)) = true) (west : ∀ p : Int, p < -(W : Int) → c p = false)
    (pos : 0 < P) (per : PeriodOn c B P)
    (s : Nat) (room : 2*s+W+2*P < B) :
    ∃ u v, s ≤ u ∧ u < 2*s+W+2*P ∧ s ≤ v ∧ v < 2*s+W+2*P ∧
      evol c u 0 = false ∧ evol c v 0 = false ∧
      evol c u 1 = true ∧ evol c v 1 = false ∧ (0 < s → (First c u ↔ First c v)) := by
  apply Classical.byContradiction
  intro none
  apply window_jen_col edge west (i := 0) (t₁ := s) (t₂ := s+P) (W+(s+P))
    (by omega) (by omega)
  · intro j hj
    rw [show s+P+j = s+j+P by omega, per (s+j) (by omega)]
  · intro j hj
    let t := s+j
    have e : evol c (t+P) 0 = evol c t 0 := per t (by unfold t; omega)
    have ft (hs : 0 < s) : First c t ↔ First c (t+P) := by
      have ht : 0 < t := by unfold t; omega
      have prev := per (t-1) (by unfold t; omega)
      rw [show t-1+P = t+P-1 by omega] at prev
      unfold First
      rw [prev]
      simp [show t ≠ 0 by omega, show t+P ≠ 0 by omega]
    rw [show s+P+j = t+P by unfold t; omega]
    show (evol c t 0 || evol c t 1) = (evol c (t+P) 0 || evol c (t+P) 1)
    rw [e]
    have low : s ≤ t := by unfold t; omega
    have high : t+P < 2*s+W+2*P := by unfold t; omega
    cases z : evol c t 0 with
    | true => rfl
    | false =>
      have z' := e.trans z
      cases a : evol c t 1 <;> cases b : evol c (t+P) 1
      · rfl
      · exact False.elim (none ⟨t+P,t,by omega,high,low,by omega,z',z,b,a,
          fun hs => (ft hs).symm⟩)
      · exact False.elim (none ⟨t,t+P,low,by omega,by omega,high,z,z',a,b,ft⟩)
      · rfl

/-- Uniform finite bound on the exclusive end of the last complete block.
The right half may be infinite. -/
theorem complete_blocks_bound {c : Int → Bool} {W P B : Nat}
    (edge : c (-(W : Int)) = true) (west : ∀ p : Int, p < -(W : Int) → c p = false)
    (pos : 0 < P) (per : PeriodOn c B P) (run : Blocks c B 0) :
    B + 6 ≤ 7*W + 14*P := by
  apply Nat.le_of_not_gt
  intro long
  let s := W+2*P-1
  let t := 2*s+W+2*P-1
  have hs : s+1 = W+2*P := by unfold s; omega
  have ht : t+1 = 2*s+W+2*P := by unfold t; omega
  have big : 2*t+W+2*P < B := by omega
  obtain ⟨u,_,_,hu,_,_,wu,_,on,_,_⟩ := window_change edge west pos per 0 (by omega)
  obtain ⟨v,z,vs,vh,zs,zh,wv,wz,hit,off,eq⟩ := window_change edge west pos per s (by omega)
  have fz : First c z := by
    apply Classical.byContradiction
    intro nz
    have bad := hit_propagates run u z (by omega) (by omega) (by omega) wu wz on (Or.inr nz)
    rw [off] at bad
    contradiction
  have fv := (eq (by omega)).2 fz
  obtain ⟨_,q,_,_,qt,qh,_,wq,_,white,_⟩ := window_change edge west pos per t big
  have bad := hit_propagates run v q (by omega) (by omega) (by omega) wv wq hit (Or.inl fv)
  rw [white] at bad
  contradiction

end Ruliology.CellularAutomata.Rule30GrammarRunsCoupled
