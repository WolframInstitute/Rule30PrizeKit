module

public import Ruliology.CellularAutomata.Rule30Certificates.PhaseCensusVocabulary

/-! From cofinal temporal growth to an exact integer inequality at each
single block length, entirely in core Lean. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PhaseCensus

open Rule30Certificates.HorizontalDiversity

private def blocks (words : List (List Bool)) : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => words.flatMap (fun u => (blocks words n).map (u ++ ·))

private theorem seg_add (f : Nat → Bool) (t m n : Nat) :
    segment f t (m+n) = segment f t m ++ segment f (t+m) n := by
  induction m generalizing t with
  | zero => simp [segment]
  | succ m ih =>
    simpa only [Nat.succ_add,segment,List.cons_append,List.cons.injEq,true_and,
      show t+1+m=t+(m+1) by omega] using congrArg (f t :: ·) (ih (t+1))

private theorem seg_cut (f : Nat → Bool) (t n k : Nat) (h : n≤k) :
    (segment f t k).take n = segment f t n := by
  induction n generalizing t k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => simp [segment,ih (t+1) k (by omega)]

private theorem seg_length (f : Nat → Bool) (t n : Nat) : (segment f t n).length=n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp [segment,ih]

private theorem blocks_size (words : List (List Bool)) (n : Nat) :
    (blocks words n).length=words.length^n := by
  have const_sum (L : List (List Bool)) (v : Nat) :
      (L.map (fun _ => v)).sum = L.length*v := by
    induction L with
    | nil => simp
    | cons _ tail ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    rw [blocks,List.length_flatMap]
    simp [ih,Nat.pow_succ,Nat.mul_comm,const_sum]

private theorem blocks_mem (words : List (List Bool)) (k : Nat)
    (cover : ∀ t, clock t k ∈ words) (r t : Nat) :
    clock t (k*r) ∈ blocks words r := by
  induction r generalizing t with
  | zero => simp [clock,segment,blocks]
  | succ r ih =>
    rw [Nat.mul_succ, Nat.add_comm (k*r) k]
    exact List.mem_flatMap.mpr ⟨clock t k,cover t,List.mem_map.mpr
      ⟨_,ih (t+k),(seg_add _ _ _ _).symm⟩⟩

/-- A cover by length-k actual centre words gives one at width n with
at most length(cover)^m entries when k*m≥n. -/
private theorem expand_cover {k n m : Nat} (hn : n≤k*m) (words : List (List Bool))
    (cover : ∀ t, clock t k ∈ words) :
    ∃ out : List (List Bool), out.length ≤ words.length^m ∧
      (∀ c∈out, c.length=n) ∧ ∀ t, clock t n∈out := by
  let out := ((blocks words m).map (List.take n)).filter (fun x => x.length == n)
  refine ⟨out,?_,?_,?_⟩
  · simpa [out,blocks_size] using
      List.length_filter_le (fun x : List Bool => x.length == n) ((blocks words m).map (List.take n))
  · intro c hc; exact beq_iff_eq.mp (List.mem_filter.mp hc).2
  · intro t
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,blocks_mem words k cover m t,seg_cut _ _ _ _ hn⟩,?_⟩
    simp [clock,seg_length]

-- The elementary strict-growth argument of Galindo and `Rule30TerminalHearing`, at arbitrary integer bases.
private theorem gap (a b K : Nat) (ha : 0<a) (hab : a<b) :
    ∃ L, ∀ s≥L, K*a^s < b^s := by
  have h (s : Nat) : (s+a)*a^s ≤ a*b^s := by
    induction s with
    | zero => simp
    | succ s ih =>
      have one : (s+1+a)*a ≤ (a+1)*(s+a) := calc
        _ = (s+a)*a+a := by rw [show s+1+a=(s+a)+1 by omega,Nat.add_mul,Nat.one_mul]
        _ ≤ (s+a)*a+(s+a) := Nat.add_le_add_left (by omega) _
        _ = _ := by rw [Nat.add_mul a 1 (s+a),Nat.one_mul,Nat.mul_comm a (s+a)]
      calc
        _ = ((s+1+a)*a)*a^s := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ ((a+1)*(s+a))*a^s := Nat.mul_le_mul_right _ one
        _ = (a+1)*((s+a)*a^s) := Nat.mul_assoc ..
        _ ≤ b*(a*b^s) := Nat.mul_le_mul (by omega) ih
        _ = _ := by rw [Nat.pow_succ]; ac_rfl
  refine ⟨a*K+1,?_⟩
  intro s hs
  apply Nat.lt_of_not_ge
  intro low
  have cmp := Nat.le_trans (h s) (Nat.mul_le_mul_left a low)
  rw [← Nat.mul_assoc] at cmp
  exact Nat.not_lt_of_ge cmp (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos ha))

/-- Every cover of the singleton's temporal words of any fixed length k
must have at least 2^(ck) entries under the exact hypothesis of `one_in_seven`,
where c=2/7-log₂(39/32). No stationarity or phase assumption. -/
theorem one_in_seven_every_length (ab : Rule30TerminalHearing.PairDensity 1 7)
    (k : Nat) (hk : 0<k) (words : List (List Bool)) (cover : ∀ t, clock t k ∈ words) :
    (4*32^7)^k ≤ words.length^7*(39^7)^k := by
  let A := 4*32^7
  let B := 39^7
  let V := words.length
  have hv : 0 < V := List.length_pos_of_mem (cover 0)
  change A^k ≤ V^7*B^k
  apply Nat.le_of_not_lt
  intro small
  obtain ⟨L,hL⟩ := gap (V^7*B^k) (A^k) (9^(7*k)*(V^7)^(k+1))
    (Nat.mul_pos (Nat.pow_pos hv) (Nat.pow_pos (by decide : 0<39^7))) small
  obtain ⟨s,hs,cofinal⟩ := one_in_seven_forces_temporal_growth ab L
  let m := (s+1)/k+1
  have hmod := Nat.mod_add_div (s+1) k
  have hm : s+1≤k*m := by dsimp [m]; rw [Nat.mul_succ]; have := Nat.mod_lt (s+1) hk; omega
  have upper : k*m≤s+(k+1) := by dsimp [m]; rw [Nat.mul_succ]; omega
  obtain ⟨out,sz,sizes,all⟩ := expand_cover hm words cover
  have b : A^s ≤ (9*V^m)^7*B^s := Nat.le_trans (cofinal out sizes all)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left 9 sz) _))
  have ee : (V^m)^(7*k) ≤ (V^7)^(s+(k+1)) := calc
    _ = (V^7)^(k*m) := by rw [←Nat.pow_mul,←Nat.pow_mul]; congr 1; ac_rfl
    _ ≤ _ := Nat.pow_le_pow_right (Nat.pow_pos hv) upper
  have impossible : (A^k)^s ≤ (9^(7*k)*(V^7)^(k+1))*(V^7*B^k)^s := calc
    _ = (A^s)^k := Nat.pow_right_comm ..
    _ ≤ ((9*V^m)^7*B^s)^k := Nat.pow_le_pow_left b k
    _ = 9^(7*k)*(V^m)^(7*k)*(B^k)^s := by
      rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_pow,Nat.pow_right_comm B]
    _ ≤ 9^(7*k)*(V^7)^(s+(k+1))*(B^k)^s := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ee)
    _ = _ := by rw [Nat.pow_add,Nat.mul_pow]; ac_rfl
  exact Nat.not_lt_of_ge impossible (hL s hs)

end Ruliology.CellularAutomata.Rule30PhaseCensus
