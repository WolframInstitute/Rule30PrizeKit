module

public import Ruliology.CellularAutomata.Rule30MahlerLucasEastAlgebra

/-!
# Newton supports of the singleton's right diagonals

`support_read` specializes `Rule30MahlerLucasEastAlgebra.diagonal_recurrence`
to the singleton. `support_step` constructs the next support from its two
predecessors. `U_nodup_all` proves that no index occurs twice. For raw
lists, `eval_append` and `eval_count_parity` count repetitions modulo two.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SingletonSupport
open Rule30MahlerLucasEastAlgebra Rule30Diagonals Rule30FiniteDiagonals

/-- Newton indices of the singleton's right diagonal `k`. -/
def support (k:Nat):List Nat:=U Rule30Realization.seed 0 k

private theorem seed_right (p:Int) (h:0<p):Rule30Realization.seed p=false:=by
  simp [Rule30Realization.seed,show p≠0 by omega]

/-- Evaluating support `k` at time `t` gives the singleton reading `R k t`. -/
theorem support_read (k t:Nat):eval (support k) t=R k t:=by
  have H:=diagonal_recurrence Rule30Realization.seed 0 seed_right t k
  simpa [support,R,Rd,Rule30Realization.evol_seed] using H

/-- Combine two adjacent supports and shift each surviving index up by one. -/
theorem support_step (k:Nat):
    support (k+2)=(combined (support (k+1)) (support k)).map (·+1) := by
  unfold support
  rw [U]
  have z:Rule30Realization.seed (0-(k+2:Nat))=false:=by
    simp [Rule30Realization.seed,show (k:Int)+2≠0 by omega]
  rw [z]
  rfl

theorem sym_preserves_nodup (xs ys:List Nat) (h:ys.Nodup):(sym xs ys).Nodup:=by
  induction xs with
  | nil => exact h
  | cons a xs ih =>
    unfold sym toggle
    split
    · exact ih.erase _
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

theorem orMul_nodup (xs ys:List Nat):(orMul xs ys).Nodup:=by
  induction xs with
  | nil=>exact List.nodup_nil
  | cons a xs ih=>exact sym_preserves_nodup _ _ ih

theorem shifted_nodup {xs:List Nat} (h:xs.Nodup):(xs.map (·+1)).Nodup:=by
  induction xs with
  | nil=>exact List.nodup_nil
  | cons a xs ih=>
    refine List.nodup_cons.mpr ⟨?_,ih (List.nodup_cons.mp h).2⟩
    intro conflict
    obtain ⟨b,hb,e⟩:=List.mem_map.mp conflict
    change b+1=a+1 at e
    exact (List.nodup_cons.mp h).1 (show a∈xs by rwa [show a=b by omega])

theorem U_nodup_all (x : Int→Bool) (M:Int) (j:Nat) : (U x M j).Nodup := by
  cases j with
  | zero=>change (constant (x M)).Nodup;cases x M <;> decide
  | succ j=>
    cases j with
    | zero=>
      unfold U
      apply sym_preserves_nodup
      apply shifted_nodup
      change (constant (x M)).Nodup
      cases x M <;> decide
    | succ j=>
      unfold U
      apply sym_preserves_nodup
      apply shifted_nodup
      unfold combined
      exact sym_preserves_nodup _ _ (orMul_nodup _ _)

/-- Every index of a singleton support occurs exactly once. -/
theorem support_nodup (k : Nat) : (support k).Nodup :=
  U_nodup_all _ _ _

/-- Evaluation takes list concatenation to Boolean XOR. -/
theorem eval_append (xs ys:List Nat) (t:Nat):
    eval (xs++ys) t=(eval xs t ^^ eval ys t):=by
  induction xs with
  | nil=>simp [eval]
  | cons a xs ih=>
    simp only [List.cons_append,eval,ih]
    cases binom2 t a <;> cases eval xs t <;> cases eval ys t <;> rfl

/-- A read is the parity of the list entries passing the Lucas test. -/
theorem eval_count_parity (xs:List Nat) (t:Nat) :
    eval xs t=decide ((xs.filter (binom2 t)).length%2=1):=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    rw [eval,ih]
    cases E:binom2 t a
    · simp [E]
    · simp only [List.filter_cons,E,ite_true,List.length_cons,Bool.true_xor]
      have boolEq:∀x y:Bool,(x=true↔y=true)→x=y:=by decide
      apply boolEq
      simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
      omega

end Ruliology.CellularAutomata.Rule30SingletonSupport
