module

public import Ruliology.CellularAutomata.Rule30RequiredGapFactor

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SturmianGaps

open Ruliology.CellularAutomata.Rule30Certificates.RequiredGapFactor

private abbrev Pair (v : Fin 6) := v.val = 3 ∨ v.val = 4

/-- Direct reading of the two columns of the existing six-state certificate.
The Boolean letter is true for the ten-white gap. -/
private theorem transitions : ∀ u w : Fin 6, ∀ b : Bool,
    edge u (if b then 10 else 9) w →
    w.val ≠ 5 ∧
    (u.val = 0 → b = true ∧ (w.val = 0 ∨ w.val = 2)) ∧
    (u.val = 2 → b = true) ∧
    (u.val = 3 → w.val = 0 ∨ w.val = 4) ∧
    (u.val = 4 → b = false ∧ w.val = 3) ∧
    (¬Pair u → u.val ≠ 5 → Pair w → b = false ∧ w.val = 4) := by
  unfold edge Pair
  intro u w b
  cases b <;> revert w u <;> decide +kernel

private theorem color_of_ne : ∀ v : Fin 6, v.val ≠ 3 → color v = false := by
  decide +kernel

/-- A path cannot stay in states 3 and 4 once every parity sees a ten-white gap. -/
private theorem escapes (v : Nat → Fin 6) (b : Nat → Bool)
    (step : ∀ n, edge (v n) (if b n then 10 else 9) (v (n+1)))
    (both : ∀ s, ∃ j, b (s+2*j) = true) (s : Nat) :
    ∃ n, s ≤ n ∧ ¬Pair (v n) := by
  apply Classical.byContradiction
  intro no
  have inside (i : Nat) (hi : s ≤ i) : Pair (v i) := by
    apply Classical.byContradiction
    exact fun h => no ⟨i, hi, h⟩
  have after3 (i : Nat) (hi : s ≤ i) (h : (v i).val = 3) : (v (i+1)).val = 4 := by
    have a := (transitions _ _ _ (step i)).2.2.2.1 h
    have z := inside (i+1) (by omega)
    rcases z with z | z <;> omega
  obtain ⟨t, ht, four⟩ : ∃ t, s ≤ t ∧ (v t).val = 4 := by
    rcases inside s (by omega) with three | four
    · exact ⟨s+1, by omega, after3 _ (by omega) three⟩
    · exact ⟨s, by omega, four⟩
  have even (j : Nat) : (v (t+2*j)).val = 4 := by
    induction j with
    | zero => simpa using four
    | succ j ih =>
      have three := ((transitions _ _ _ (step (t+2*j))).2.2.2.2.1 ih).2
      have next := after3 (t+2*j+1) (by omega) three
      simpa only [Nat.mul_succ, Nat.add_assoc] using next
  obtain ⟨j, yes⟩ := both t
  have noB := ((transitions _ _ _ (step (t+2*j))).2.2.2.2.1 (even j)).1
  simp [yes] at noB

/-- If one doubled letter is absent and ten-white gaps visit both parities,
the six-state path certified in `Rule30RequiredGapFactor` has eventually constant (false) output. -/
theorem eventual_color (v : Nat → Fin 6) (b : Nat → Bool)
    (step : ∀ n, edge (v n) (if b n then 10 else 9) (v (n+1)))
    (both : ∀ s, ∃ j, b (s+2*j) = true)
    (balance : (∀ n, b n = false → b (n+1) = true) ∨
               (∀ n, b n = true → b (n+1) = false)) :
    ∃ N, ∀ n, N ≤ n → color (v n) = false := by
  rcases balance with noAA | noBB
  · obtain ⟨N, positive, out⟩ := escapes v b step both 1
    have stays (k : Nat) : ¬Pair (v (N+k)) := by
      induction k with
      | zero => simpa using out
      | succ k ih =>
        intro inside
        let t := N+k
        have eq : t-1+1=t := by dsimp [t]; omega
        have ne5 : (v t).val ≠ 5 := by
          simpa only [eq] using (transitions _ _ _ (step (t-1))).1
        obtain ⟨aa, four⟩ := (transitions _ _ _ (step t)).2.2.2.2.2 ih ne5 inside
        have bb := ((transitions _ _ _ (step (t+1))).2.2.2.2.1 four).1
        exact Bool.noConfusion ((noAA t aa).symm.trans bb)
    refine ⟨N, ?_⟩
    intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact color_of_ne _ (fun h => stays k (Or.inl h))
  · have ne0 (n : Nat) : (v n).val ≠ 0 := by
      intro zero
      obtain ⟨bb, next⟩ := (transitions _ _ _ (step n)).2.1 zero
      have nextB : b (n+1) = true := by
        rcases next with zero | two
        · exact ((transitions _ _ _ (step (n+1))).2.1 zero).1
        · exact (transitions _ _ _ (step (n+1))).2.2.1 two
      exact Bool.noConfusion ((noBB n bb).symm.trans nextB)
    refine ⟨0, fun n _ => color_of_ne _ (fun three => ?_)⟩
    have stays (k : Nat) : Pair (v (n+k)) := by
      induction k with
      | zero => exact Or.inl (by simpa using three)
      | succ k ih =>
        rcases ih with a | a
        · exact Or.inr (((transitions _ _ _ (step (n+k))).2.2.2.1 a).resolve_left (ne0 _))
        · exact Or.inl (((transitions _ _ _ (step (n+k))).2.2.2.2.1 a).2)
    obtain ⟨m, hm, out⟩ := escapes v b step both n
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
    exact out (stays k)

open Rule30Realization Rule30RequiredGapLogic
  Rule30RequiredGapLogic.RunFamilies Rule30RequiredGapFactor

/-- For any Rule 30 realization of such a gap sequence, the eastern cell on
the second white of each gap eventually takes one fixed color. -/
theorem second_white_constant {x : Int → Bool} {j : Int} {s : Nat} (b : Nat → Bool)
    (both : ∀ n, ∃ k, b (n+2*k) = true)
    (balance : (∀ n, b n = false → b (n+1) = true) ∨
               (∀ n, b n = true → b (n+1) = false))
    (drive : Fitted x j s (fun n => if b n then 10 else 9)) :
    ∃ N c, ∀ n, N ≤ n →
      evol x (s + stamp (fun k => if b k then 10 else 9) n + 2) (j+1) = c := by
  classical
  let q := fun n => if b n then 10 else 9
  let z := samples x j s 19 q
  have range (n : Nat) : 9 ≤ q n ∧ q n ≤ 16 := by
    dsimp [q]; split <;> decide
  have allowed := supported_state range (fun n h => by
    have h12 := h.1; dsimp [q] at h12; split at h12 <;> contradiction)
  have size (n : Nat) : z n < 2^19 := (Rule30FiniteStrips.enc_encRow (x:=x) 19 _ j).1
  have actual (n : Nat) := actual_color drive range 19 n (by decide)
  apply Classical.byContradiction
  intro notConst
  have below (k : Nat) (hk : k ≤ 3) : ∀ n, ¬(upper (4-k) (state q n)).testBit (z n)=true := by
    induction k with
    | zero =>
      intro n
      change ¬(upper 4 (state q n)).testBit (z n)=true
      rw [(level_data _ (state_bound q n)).2.2.1]; simp
    | succ k ih =>
      let i := 4-(k+1)
      have lo : 1 ≤ i := by dsimp [i]; omega
      have hi : i ≤ 3 := by dsimp [i]; omega
      have after : i+1=4-k := by dsimp [i]; omega
      intro n here
      apply notConst
      refine ⟨n, bandColor i, fun t ht => (actual t).symm.trans ?_⟩
      apply uniform (state_bound q t) lo hi (size t)
        (settled certifiedCoverage drive allowed i (by omega) n here t ht)
      rw [after]; exact ih (by omega) t
  have missing := below 3 (by decide)
  have warmup (n : Nat) (hn : n ≤ 7) : (warm n (state q n)).testBit (z n)=true := by
    induction n with
    | zero =>
      rw [(level_data _ (state_bound q 0)).1,Rule30FastImage.testBit_fullSet]
      exact decide_eq_true (size 0)
    | succ n ih =>
      exact apply_at drive n (allowed _)
        (certifiedCoverage.warmStep n _ (by omega) (state_bound q n)) (ih (by omega))
  have seven : (upper 0 (state q 7)).testBit (z 7)=true := by
    rw [←(level_data _ (state_bound q 7)).2.1]; exact warmup _ (by decide)
  have selected (n : Nat) := hot (state_bound q (7+n))
    (settled certifiedCoverage drive allowed 0 (by decide) 7 seven (7+n) (by omega))
    (missing (7+n))
  let v := fun n => (selected n).choose
  have member (n : Nat) : (group (v n).val (state q (7+n))).testBit (z (7+n))=true :=
    (selected n).choose_spec
  have path (n : Nat) : edge (v n) (q (7+n)) (v (n+1)) := by
    apply child_of_out _ _ (state q (7+n)) _ (z (7+n+1)) (range_alphabet (range _)) (state_bound q (7+n+1))
    · exact apply_at drive (7+n) (allowed _) (certifiedCoverage.groupStep (v n).val _ (v n).isLt
        (state_bound q _)) (member n)
    · exact missing (7+n+1)
    · exact member (n+1)
  have shifted (n : Nat) : ∃ k, b (7+(n+2*k))=true := by
    simpa only [Nat.add_assoc] using both (7+n)
  have ba : (∀ n, b (7+n)=false → b (7+(n+1))=true) ∨
            (∀ n, b (7+n)=true → b (7+(n+1))=false) := by
    rcases balance with h | h
    · exact Or.inl (fun n => h (7+n))
    · exact Or.inr (fun n => h (7+n))
  obtain ⟨N,hN⟩ := eventual_color v (fun n => b (7+n)) path shifted ba
  apply notConst
  refine ⟨7+N,false,fun t ht => ?_⟩
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 7≤t by omega)
  exact (actual _).symm.trans ((group_color (v u) (state_bound q _) (size _) (member u)).trans
    (hN u (by omega)))

end Ruliology.CellularAutomata.Rule30SturmianGaps
