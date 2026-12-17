module

public import Ruliology.CellularAutomata.Rule30PairReadings
public import Ruliology.CellularAutomata.Rule30PreimagePeriodLift

/-!
# Optimal spatial phase readings on two neighboring Rule 30 diagonals

For every nonempty finite seed and every n, a fixed schedule of n+2 binary
observations distinguishes the 3 * 2^n spatial phases on arbitrarily wide
bands, arbitrarily late along every odd-step progression. The times are fixed
relative to one common translation. Only the choice of diagonal can depend
on the previous answers. The decoder reads a saved spacetime strip in reverse
time order. It is not a prediction algorithm for the center.

The key is that an inverse row which loses period p cannot agree with its
p-shift in even one adjacent pair sufficiently far west. Use the residue
already recovered modulo p to choose a separating cell for the next bit.

Trevor Cappallo with OpenAI Codex.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30InversePhases

open Rule30Jen (rule)
open Rule30PairReadings (Seed Layers A frame get_layers copy_prefix step)
open Rule30AlternatingPreimageSync (west)

variable {x : Int → Bool} {L R : Int} {Y : Nat → Int → Bool}

/-- Column i counts westward in the moving frame. Layer r+1 precedes layer r. -/
def ray (Y : Nat → Int → Bool) (r i : Nat) := Y r (-(i : Int))

def PeriodFrom (f : Nat → Bool) (B p : Nat) := ∀ i, B ≤ i → f (i+p) = f i

def HasPeriod (f : Nat → Bool) (p : Nat) := ∃ B, PeriodFrom f B p

private theorem link (h : Layers x R Y) (r i : Nat) :
    ray Y r (i+2) =
      rule (ray Y (r+1) (i+2)) (ray Y (r+1) (i+1)) (ray Y (r+1) i) := by
  unfold ray
  rw [← h.2.1 r]
  unfold A
  congr 2 <;> omega

private theorem black (h : Layers x R Y) (r B : Nat) :
    ∃ i : Nat, B ≤ i ∧ ray Y r i = true := by
  obtain ⟨j,hj,b⟩ := (h.2.2 r).2 (-↑B)
  exact ⟨(-j).toNat, by omega, by unfold ray; rwa [show -↑(-j).toNat = j by omega]⟩

private theorem white (h : Layers x R Y) {r : Nat} (hr : 0 < r) (B : Nat) :
    ∃ i : Nat, B ≤ i ∧ ray Y r i = false := by
  cases r with
  | zero => omega
  | succ r =>
    apply Classical.byContradiction
    intro hw
    have all (i : Nat) (hi : B ≤ i) : ray Y (r+1) i = true :=
      by cases e : ray Y (r+1) i with | true => rfl | false => exact False.elim (hw ⟨i,hi,e⟩)
    obtain ⟨j,hj,b⟩ := black h r (B+2)
    rw [show j = j-2+2 by omega, link h, all _ (by omega), all _ (by omega),
      all _ (by omega)] at b
    contradiction

private theorem solid (h : Layers x R Y) :
    ∃ B : Nat, ∀ i : Nat, B ≤ i → ray Y 0 i = true := by
  obtain ⟨l,hl⟩ := h.1
  exact ⟨(-l).toNat, fun i hi => hl _ (by omega)⟩

private theorem lift_period (h : Layers x R Y) {r p : Nat}
    (hr : 0 < r) (hp : 2 ≤ p) (per : HasPeriod (ray Y r) p) :
    HasPeriod (ray Y (r+1)) (2*p) := by
  obtain ⟨B,hB⟩ := per
  let d := (B : Int) - 1
  let y := Y (r+1)
  have read (i : Nat) : west y 1 (d+i) = ray Y r (B+i) := by
    have e : frame y 1 = Y r := by
      rw [step, show frame y 0 = y by funext j; simp [frame, Rule30Realization.evol]]
      exact h.2.1 r
    unfold ray
    rw [← e]
    unfold west frame
    congr 1
    unfold d
    omega
  have colors (c : Bool) (hc : ∃ i, B ≤ i ∧ ray Y r i = c) :
      ∃ i : Nat, west y 1 (d+i) = c := by
    obtain ⟨i,hi,e⟩ := hc
    exact ⟨i-B, by rw [read, Nat.add_sub_of_le hi, e]⟩
  obtain ⟨s,hs⟩ := Rule30PreimagePeriodLift.mixed_periodic_tail y 0 d p hp
    (fun i => by rw [read,read,← Nat.add_assoc]; exact hB _ (by omega))
    (colors false (white h hr B)) (colors true (black h r B))
  refine ⟨B+s, fun i hi => ?_⟩
  have v := hs (i+1-B) (by omega)
  change y (-(d+↑(i+1-B+2*p))) = y (-(d+↑(i+1-B))) at v
  unfold ray
  unfold d at v
  rwa [show -((B : Int)-1+↑(i+1-B+2*p)) = -↑(i+2*p) by omega,
       show -((B : Int)-1+↑(i+1-B)) = -↑i by omega] at v

private theorem distinct_layers (h : Layers x R Y) (a b : Nat) (lt : a < b)
    (B : Nat) (eq : ∀ i, B ≤ i → ray Y a i = ray Y b i) : False := by
  induction a generalizing b B with
  | zero =>
    obtain ⟨C,hC⟩ := solid h
    obtain ⟨i,hi,hw⟩ := white h lt (B+C)
    rw [← eq i (by omega), hC i (by omega)] at hw
    contradiction
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      apply ih b (by omega) (B+2)
      intro i hi
      rw [show i = i-2+2 by omega, link h a, link h b, eq _ (by omega),
        eq _ (by omega), eq _ (by omega)]

/-- A fixed spatial period must fail within a bounded number of inverse steps. -/
theorem first_loss (h : Layers x R Y) (m p : Nat) (hp : 0 < p)
    (hm : HasPeriod (ray Y m) p) :
    ∃ r, m ≤ r ∧ r < m + 2^p ∧ HasPeriod (ray Y r) p ∧
      ¬ HasPeriod (ray Y (r+1)) p := by
  apply Classical.byContradiction
  intro no
  have common (k : Nat) (hk : k ≤ 2^p) :
      ∃ B, ∀ j, j ≤ k → PeriodFrom (ray Y (m+j)) B p := by
    induction k with
    | zero =>
      obtain ⟨B,hB⟩ := hm
      exact ⟨B, fun j hj => by rw [show j = 0 by omega, Nat.add_zero]; exact hB⟩
    | succ k ih =>
      obtain ⟨B,hB⟩ := ih (by omega)
      have next : HasPeriod (ray Y (m+k+1)) p :=
        Classical.byContradiction fun bad =>
          no ⟨m+k, by omega, by omega, ⟨B,hB k (by omega)⟩, bad⟩
      obtain ⟨C,hC⟩ := next
      refine ⟨B+C, fun j hj i hi => ?_⟩
      by_cases e : j = k+1
      · rw [e, ← Nat.add_assoc]; exact hC _ (by omega)
      · exact hB j (by omega) i (by omega)
  obtain ⟨B,hB⟩ := common (2^p) (by omega)
  let snap := fun k => (List.range p).map fun j => ray Y (m+k) (B+j)
  obtain ⟨a,b,hab,hb,e⟩ := Rule30Jen.pigeonhole p snap (fun _ => by simp [snap])
  apply distinct_layers h (m+a) (m+b) (by omega) B
  intro i hi
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : i < B+p
    · have lt : i-B < p := by omega
      have v := congrArg (fun w => w.getD (i-B) false) e
      simpa only [snap,List.getD_eq_getElem?_getD,List.getElem?_map,
        List.getElem?_range lt,Option.map_some,Option.getD_some,Nat.add_sub_of_le hi] using v
    · have v := ih (i-p) (by omega) (by omega)
      rw [show i = i-p+p by omega, hB a (by omega) _ (by omega),
        hB b hb _ (by omega)]
      exact v

/-- At the first failure, the disagreement set meets every pair of neighbors. -/
theorem pair_separation (h : Layers x R Y) {r p B : Nat}
    (per : PeriodFrom (ray Y r) B p) (loss : ¬ HasPeriod (ray Y (r+1)) p)
    (i : Nat) (hi : B ≤ i) :
    ray Y (r+1) i ≠ ray Y (r+1) (i+p) ∨
    ray Y (r+1) (i+1) ≠ ray Y (r+1) (i+1+p) := by
  apply Classical.byContradiction
  intro bad
  have same (j : Nat) (hj : i ≤ j) : ray Y (r+1) j = ray Y (r+1) (j+p) := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases e : j = i
      · subst j; exact Classical.byContradiction fun ne => bad (.inl ne)
      by_cases e' : j = i+1
      · subst j; exact Classical.byContradiction fun ne => bad (.inr ne)
      have v := per (j-2+2) (by omega)
      rw [show j-2+2+p = j-2+p+2 by omega,link h r,link h r,
        show j-2+p+1 = j-2+1+p by omega, ← ih (j-2+1) (by omega) (by omega),
        ← ih (j-2) (by omega) (by omega),show j-2+p+2 = j+p by omega,
        show j-2+2 = j by omega] at v
      exact (show ∀ a b c d : Bool, rule b c d = rule a c d → a = b by decide) _ _ _ _ v
  exact loss ⟨i, fun j hj => (same j hj).symm⟩


/-- The schedule fixes the layers. At each later query the previous list of
answers chooses the diagonal (true for i, false for i+1). -/
inductive Probe where
  | start
  | add (P : Probe) (r : Nat) (side : List Bool → Bool)

def Probe.cost : Probe → Nat
  | .start => 2
  | .add P _ _ => P.cost + 1

def Probe.top : Probe → Nat
  | .start => 1
  | .add P r _ => max P.top r

def Probe.read (z : Nat → Nat → Bool) : Probe → Nat → List Bool
  | .start, i => [z 1 i, z 1 (i+1)]
  | .add P r side, i =>
    let w := P.read z i
    z r (if side w then i else i+1) :: w

theorem read_length (z : Nat → Nat → Bool) (P : Probe) (i : Nat) :
    (P.read z i).length = P.cost := by
  induction P <;> simp_all [Probe.read, Probe.cost]

def Decodes (f : Nat → List Bool) (B p : Nat) :=
  ∀ i, B ≤ i → ∀ d, f i = f (i+d) ↔ p ∣ d

private theorem reps {α : Type} {f : Nat → α} {p B : Nat}
    (per : ∀ j, B ≤ j → f (j+p) = f j) (i : Nat) (hi : B ≤ i) (k : Nat) :
    f (i+p*k) = f i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, per _ (by omega), ih]

private theorem start_three (h : Layers x R Y) :
    ∃ B, HasPeriod (ray Y 1) 3 ∧ Decodes (Probe.start.read (ray Y)) B 3 := by
  obtain ⟨C,hC⟩ := solid h
  let f := ray Y 1
  have a (i : Nat) (hi : C ≤ i) : rule (f (i+2)) (f (i+1)) (f i) = true :=
    (link h 0 i).symm.trans (hC _ (by omega))
  have per : PeriodFrom f (C+1) 3 := by
    intro i hi
    have step3 : ∀ u v w z t : Bool, rule w v u = true → rule z w v = true →
        rule t z w = true → t = v := by decide
    have e := step3 _ _ _ _ _ (a (i-1) (by omega)) (a (i-1+1) (by omega))
      (a (i-1+2) (by omega))
    rwa [show i-1+2+2 = i+3 by omega, show i-1+1 = i by omega] at e
  let g := Probe.start.read (ray Y)
  have shift (j : Nat) (hj : C+1 ≤ j) : g (j+3) = g j := by
    change [f (j+3), f (j+3+1)] = [f j, f (j+1)]
    rw [per _ hj, show j+3+1 = j+1+3 by omega, per _ (by omega)]
  refine ⟨C+1, ⟨C+1,per⟩, fun i hi d => ?_⟩
  change g i = g (i+d) ↔ _
  have v := reps shift (i+d%3) (by omega) (d/3)
  rw [Nat.add_assoc, Nat.mod_add_div] at v
  rw [v, Nat.dvd_iff_mod_eq_zero]
  have ne : ∀ u v w z : Bool, rule w v u = true → rule z w v = true →
      [u,v] ≠ [v,w] ∧ [u,v] ≠ [w,z] := by decide
  have both : g i ≠ g (i+1) ∧ g i ≠ g (i+2) :=
    ne _ _ _ _ (a i (by omega)) (a (i+1) (by omega))
  have cases3 : d%3 = 0 ∨ d%3 = 1 ∨ d%3 = 2 := by omega
  rcases cases3 with e|e|e
  · simp [e]
  · simp [e,both.1]
  · simp [e,both.2]

/-- The predicate "this diagonal distinguishes the two lifts" depends only
on the old phase. Thus one additional bit suffices even though the choice of
diagonal need not be uniform over phases. -/
private theorem extra_bit {f : Nat → Bool} {g : Nat → List Bool} {p B : Nat}
    (hp : 0 < p) (old : Decodes g B p) (per : PeriodFrom f B (2*p))
    (sep : ∀ i, B ≤ i → f i ≠ f (i+p) ∨ f (i+1) ≠ f (i+1+p)) :
    ∃ side : List Bool → Bool,
      Decodes (fun i => f (if side (g i) then i else i+1) :: g i) B (2*p) := by
  classical
  let good := fun i => f i ≠ f (i+p)
  have invariant (i : Nat) (hi : B ≤ i) (k : Nat) : good (i+p*k) ↔ good i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, ← ih]
      unfold good
      rw [show i+p*k+p+p = i+p*k+2*p by omega, per _ (by omega)]
      exact ne_comm
  let side := fun w => decide (∃ j, B ≤ j ∧ g j = w ∧ good j)
  have pick (i : Nat) (hi : B ≤ i) : side (g i) = true ↔ good i := by
    simp only [side, decide_eq_true_eq]
    refine ⟨?_,fun e => ⟨i,hi,rfl,e⟩⟩
    rintro ⟨j,hj,e,ok⟩
    rcases Nat.le_total i j with le|le
    · obtain ⟨k,hk⟩ := (old i hi (j-i)).mp (by rwa [Nat.add_sub_of_le le,eq_comm])
      apply (invariant i hi k).mp
      rwa [← hk,Nat.add_sub_of_le le]
    · obtain ⟨k,hk⟩ := (old j hj (i-j)).mp (by rwa [Nat.add_sub_of_le le])
      have v := (invariant j hj k).mpr ok
      rwa [← hk,Nat.add_sub_of_le le] at v
  let bit := fun i => f (if side (g i) then i else i+1)
  have diff (i : Nat) (hi : B ≤ i) : bit i ≠ bit (i+p) := by
    unfold bit
    rw [← (old i hi p).mpr (Nat.dvd_refl _),show i+p+1 = i+1+p by omega]
    split
    · exact (pick i hi).mp ‹_›
    · exact (sep i hi).resolve_left (fun e => ‹side (g i) ≠ true› ((pick i hi).mpr e))
  have shift (i : Nat) (hi : B ≤ i) : bit (i+2*p) = bit i := by
    unfold bit
    rw [← (old i hi (2*p)).mpr (Nat.dvd_mul_left _ _),show i+2*p+1 = i+1+2*p by omega]
    split <;> exact per _ (by omega)
  refine ⟨side, fun i hi d => ?_⟩
  change bit i :: g i = bit (i+d) :: g (i+d) ↔ _
  rw [List.cons.injEq,old i hi d]
  constructor
  · rintro ⟨e,k,rfl⟩
    have v := Nat.mod_add_div k 2
    by_cases even : k%2 = 0
    · refine ⟨k/2,?_⟩
      rw [Nat.mul_assoc,Nat.mul_left_comm]
      rw [show 2*(k/2) = k by omega]
    · have odd : p*k = p+2*p*(k/2) := by
        conv => lhs; rhs; rw [show k = 1+2*(k/2) by omega]
        rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm p 2]
      rw [odd, ← Nat.add_assoc, reps shift (i+p) (by omega)] at e
      exact False.elim (diff i hi e)
  · rintro ⟨k,rfl⟩
    exact ⟨(reps shift i hi k).symm, Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)⟩

theorem inverse_decoder (h : Layers x R Y) (n : Nat) :
    ∃ (P : Probe) (B : Nat), P.cost = n+2 ∧ 1 ≤ P.top ∧
      HasPeriod (ray Y P.top) (3*2^n) ∧ Decodes (P.read (ray Y)) B (3*2^n) := by
  induction n with
  | zero =>
    obtain ⟨B,per,dec⟩ := start_three h
    exact ⟨.start,B,rfl,by decide,per,dec⟩
  | succ n ih =>
    obtain ⟨P,B,cost,pos,per,dec⟩ := ih
    let p := 3*2^n
    have hp : 2 ≤ p := by have := Nat.two_pow_pos n; unfold p; omega
    obtain ⟨r,hr,_,⟨C,hC⟩,loss⟩ := first_loss h P.top p (by omega) per
    obtain ⟨D,hD⟩ := lift_period h (r := r) (by omega) hp ⟨C,hC⟩
    obtain ⟨side,ok⟩ := extra_bit (p := p) (B := B+C+D) (g := P.read (ray Y))
      (f := ray Y (r+1)) (by omega) (fun i hi => dec i (by omega))
      (fun i hi => hD i (by omega)) (fun i hi => pair_separation h hC loss i (by omega))
    rw [show 3*2^(n+1) = 2*p by unfold p; rw [Nat.pow_succ, ← Nat.mul_assoc,Nat.mul_comm _ 2]]
    refine ⟨.add P (r+1) side,B+C+D,by simp [Probe.cost,cost],?_,?_,ok⟩
    · simp only [Probe.top]; omega
    · rw [Probe.top,Nat.max_eq_right (by omega)]
      exact ⟨D,hD⟩

/-- Even an unrestricted fixed-length binary code needs at least n+2 bits
to distinguish one complete block of phases. -/
theorem reading_lower_bound (n k B : Nat) (f : Nat → List Bool)
    (len : ∀ i, (f i).length = k)
    (sep : ∀ i j, B ≤ i → i < j → j < B+3*2^n → f i ≠ f j) : n+2 ≤ k := by
  apply Classical.byContradiction
  intro few
  have bound := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k ≤ n+1 by omega)
  rw [Nat.pow_succ] at bound
  obtain ⟨i,j,lt,up,e⟩ := Rule30Jen.pigeonhole k (fun i => f (B+i)) (fun i => len _)
  exact sep (B+i) (B+j) (by omega) (by omega) (by omega) e

/-- Layer r is observed at time t + (m-r). The two sites at that time
have ordinary coordinates time-i and time-i-1. -/
def strip (x : Int → Bool) (t m r i : Nat) := frame x (t+(m-r)) (-↑i)

private theorem copy_strip (h : Layers x R Y) (m N a q T : Nat) :
    ∃ t : Nat, T ≤ t ∧ (∃ j : Nat, t = a+(2*q+1)*j) ∧
      ∀ r, r ≤ m → ∀ i, i ≤ N+1 → strip x t m r i = ray Y r i := by
  obtain ⟨t,ht,prog,rep⟩ := copy_prefix (h.2.2 m).1 a q T (-↑(N+1))
  have agree (k r : Nat) (eq : r+k = m) (j : Int) (hj : -↑(N+1) ≤ j) :
      frame x (t+k) j = Y r j := by
    induction k generalizing r j with
    | zero => rw [show r = m by omega]; exact rep j hj
    | succ k ih =>
      rw [← Nat.add_assoc,step,← h.2.1 r]
      unfold A
      rw [ih (r+1) (by omega) j hj,ih (r+1) (by omega) (j+1) (by omega),
        ih (r+1) (by omega) (j+2) (by omega)]
  exact ⟨t,ht,prog,fun r hr i hi => agree (m-r) r (by omega) _ (by omega)⟩

private theorem read_agrees (P : Probe) (z y : Nat → Nat → Bool) (i : Nat)
    (h : ∀ r, r ≤ P.top → ∀ j, j ≤ i+1 → z r j = y r j) :
    P.read z i = P.read y i := by
  induction P with
  | start => simp only [Probe.read, h 1 (by decide) i (by omega), h 1 (by decide) (i+1) (by omega)]
  | add P r side ih =>
    simp only [Probe.top] at h
    have e := ih (fun u hu => h u (by omega))
    simp only [Probe.read,e]
    rw [h r (by omega) _ (by split <;> omega)]

/-- For every finite nonempty seed and n, one fixed probe schedule identifies
spatial residues modulo 3 * 2^n on every finite band [B,N]. The start time
can be arbitrarily late on any odd-step progression. -/
theorem phase_readings (s : Seed x L R) (n : Nat) :
    ∃ (P : Probe) (B : Nat), P.cost = n+2 ∧
      ∀ N a q T : Nat, ∃ t : Nat, T ≤ t ∧ (∃ j : Nat, t = a+(2*q+1)*j) ∧
        ∀ i, B ≤ i → ∀ d, i+d ≤ N →
          (P.read (strip x t P.top) i = P.read (strip x t P.top) (i+d) ↔ 3*2^n ∣ d) := by
  obtain ⟨Y,h⟩ := get_layers s
  obtain ⟨P,B,cost,_,_,dec⟩ := inverse_decoder h n
  refine ⟨P,B,cost,fun N a q T => ?_⟩
  obtain ⟨t,ht,prog,ok⟩ := copy_strip h P.top N a q T
  have transfer (i : Nat) (hi : i ≤ N) :
      P.read (strip x t P.top) i = P.read (ray Y) i :=
    read_agrees _ _ _ i (fun r hr j hj => ok r hr j (by omega))
  refine ⟨t,ht,prog,fun i hi d hd => ?_⟩
  rw [transfer _ (by omega),transfer _ hd]
  exact dec i hi d

end Ruliology.CellularAutomata.Rule30InversePhases
