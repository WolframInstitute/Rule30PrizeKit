module

public import Ruliology.CellularAutomata.Rule30Certificates.FlipReachCorner
public import Ruliology.CellularAutomata.Rule30HealingBound

/-!
# Two Rule 30 columns and the westward reach of one flipped cell

On a row of independent fair bits, observe sites -1 and 0 from tick 0 through tick L. `PhysicalEntropy.label L` is
that word, on the cube of the 2L+2 seed bits at sites -L-1 through L. `OriginMean.record L u` is the greatest distance
west reached through tick L by a flip of site 0; each threshold is read on a ring whose windows carry its full-line
law (`OriginMean.threshold_window`).

* `OriginMean.entropy_origin_record`: in natural numbers, 2^(n 2^n) <= 2^(2^n (L+2) + sum of records) * prod m^m over
  the word fibres, n = 2L+2. Taking logarithms: the Shannon entropy of the word is at most L+2 plus the mean record.
* `EastDependence.inside_record`: the directed single-bit edges inside the word fibres and the summed records add up
  to L * 2^n exactly; the difference between the two sides of the entropy bound is the averaged conditional dual
  total correlation of the eastern seed bits.
* `HealingRecord.reach_le_frontier`, `HealingRecord.halfline_le_frontier`: a flip of site 0 seen at or west of -j by
  tick L satisfies j + B <= L, where B counts the black cells read in the first L ticks by the recruitment frontier of
  `Rule30HealingBound`; the same bound holds for every change confined to the eastern half-line. On a fair row the
  reads are fair coins, so the mean record is at most L/2.
* `CornerPhysicalCount.physical_product`, `CornerSharp.product_two`: at every L >= 2, 2^L faces in the two furthest
  eastern inputs split three to one, each costing a factor 27/16 in the product; at L = 2 the bound is attained.
* `FirstHitLower.first_contact`, `FirstHitLower.paired_errors`, `FirstHitMean.origin_record_forecast`,
  `FirstHitMean.origin_band_forecast`: on a first arrival from depth j the row and its flip at j have the same
  western history and opposite next centre colours, so every forecast from the western past errs on one of the two;
  summed over a finite cube, twice the errors bound the record gains.
* `ArrivalMultiplicity.multiplicity_forecast_bound`: with D the number of listed eastern sources first arriving at the
  forecast tick and e the error of any forecast from the western past, summed over a finite cube,
  (sum D)^2 + 2 (sum e)(sum D) <= 4 (sum e)(sum D^2); with one source this is `FirstHitLower.finite_forecast_bound`.

The real-valued forms (Shannon entropy, the collision bound, the dependence floor and the conditional entropy of the
next centre reading) use Mathlib and are in the portal entry.
-/

@[expose] public section

section

/-! Transfer each shifted pivotal event to the same origin of a finite
uniform ring. Only the background is periodized; the damage flips one site. -/
namespace Ruliology.CellularAutomata.Rule30FlipReachEntropy.OriginMean

open PhysicalEntropy (row hit label Bits)
open FlipRecord (pairWord shifted reached)
open CubeBoundary (sumx total tab factors rot)

def ring (L : Nat) (u : Bits) (q : Int) :=
  u (((q+L+1) % ((2*L+2:Nat):Int)).toNat)

theorem ring_inside (L : Nat) (u : Bits) (q : Int)
    (lo : -(L:Int)-1 ≤ q) (hi : q ≤ (L:Int)) : row L u q = ring L u q := by
  have inside : -(L:Int)-1 ≤ q ∧ q ≤ (L:Int) := ⟨lo,hi⟩
  simp only [row,ite_eq_left inside,ring,
    Int.emod_eq_of_lt (show 0 ≤ q+L+1 by omega) (show q+L+1 < ((2*L+2:Nat):Int) by omega)]

private theorem mod_shift (a : Int) (j n : Nat) (positive : 0<n) :
    ((a % (n:Int)).toNat + j) % n = ((a+(j:Int)) % (n:Int)).toNat := by
  have lo := Int.emod_nonneg a (by omega : (n:Int) ≠ 0)
  have lo' := Int.emod_nonneg (a+(j:Int)) (by omega : (n:Int) ≠ 0)
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg lo']
  change ((((a % (n:Int)).toNat+j:Nat):Int) % n) = _
  rw [Int.natCast_add,Int.toNat_of_nonneg lo,Int.emod_add_emod]

theorem ring_rotate (L j : Nat) (u : Bits) :
    shifted (ring L u) (j:Int) = ring L (rot (2*L+2) j u) := by
  funext q
  let n := 2*L+2
  let a := q+(L:Int)+1
  have pos : 0<n := by dsimp [n]; omega
  have lo := Int.emod_nonneg a (by omega : (n:Int) ≠ 0)
  have hi := Int.emod_lt_of_pos a (by omega : (0:Int) < n)
  have small : (a % (n:Int)).toNat < n := by omega
  change u (((q+(j:Int)+L+1) % (n:Int)).toNat) =
    rot n j u ((a % (n:Int)).toNat)
  rw [rot, ite_eq_left small,mod_shift a j n pos]
  have eq : q+(j:Int)+L+1 = a+(j:Int) := by dsimp [a]; omega
  rw [eq]

noncomputable def originHit (L : Nat) (u : Bits) (j : Nat) : Nat := by
  classical
  exact (decide (reached (ring L u) L (j+1))).toNat

theorem hit_rotate (L : Nat) (u : Bits) (j : Nat) :
    hit L u j = originHit L (rot (2*L+2) (j+1) u) j := by
  classical
  have base := FlipRecord.pair_local (row L u) (ring L u) L (ring_inside L u)
  have flipped : pairWord (FlipRecord.flip (row L u) (j+1:Nat)) L =
      pairWord (FlipRecord.flip (ring L u) (j+1:Nat)) L := by
    apply FlipRecord.pair_local
    intro q lo hi
    simp only [FlipRecord.flip,ring_inside L u q lo hi]
  have relate : reached (shifted (row L u) (j+1:Nat)) L (j+1) ↔
      reached (ring L (rot (2*L+2) (j+1) u)) L (j+1) := by
    rw [←ring_rotate]
    rw [←FlipRecord.eastern_pivotal_iff _ _ _ (by omega),
        ←FlipRecord.eastern_pivotal_iff _ _ _ (by omega),base,flipped]
  unfold hit originHit
  apply congrArg Bool.toNat
  by_cases yes : reached (shifted (row L u) (j+1:Nat)) L (j+1)
  · exact (decide_eq_true yes).trans (decide_eq_true (relate.mp yes)).symm
  · exact (decide_eq_false yes).trans (decide_eq_false (fun h => yes (relate.mpr h))).symm

/-- Tail-sum formula for one physical origin flip. Its summands are nested
historical reach events; each grid distance reached contributes one. -/
noncomputable def record (L : Nat) (u : Bits) := total L (originHit L u)

private theorem sum_total (n k : Nat) (x : Bits) (f : Bits → Nat → Nat) :
    sumx n x (fun u => total k (f u)) = total k (fun j => sumx n x (fun u => f u j)) := by
  induction k with
  | zero => simp only [total,CubeBoundary.sumx_const,Nat.mul_zero]
  | succ k ih =>
    change sumx n x (fun u => total k (f u) + f u k) =
      total k (fun j => sumx n x (fun u => f u j)) + sumx n x (fun u => f u k)
    rw [CubeBoundary.sumx_add,ih]

private theorem total_congr (k : Nat) (f g : Nat → Nat) (h : ∀ j<k, f j = g j) :
    total k f = total k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [total,h k (by omega),ih (fun j hj => h j (by omega))]

private theorem reached_down (r : FlipRecord.Row) (L j k : Nat) (le : j ≤ k)
    (hk : reached r L k) : reached r L j := by
  obtain ⟨t,ht,p,hp,diff⟩ := hk
  exact ⟨t,ht,p,by omega,diff⟩

/-- Positive threshold d depends on an interval of exactly 2L+2 seed
sites. Thus its fair full-line probability is also its fair ring frequency
at circumference 2L+2, even when the interval crosses the ring seam. -/
theorem threshold_window (L d : Nat) (pos : 0<d) (r s : FlipRecord.Row)
    (same : ∀ p : Int, -(L:Int)-1-d ≤ p → p ≤ (L:Int)-d → r p=s p) :
    reached r L d ↔ reached s L d := by
  let a := shifted r (-(d:Int))
  let b := shifted s (-(d:Int))
  have localEq (p : Int) (lo : -(L:Int)-1 ≤ p) (hi : p ≤ L) : a p=b p := by
    exact same _ (by omega) (by omega)
  have canon (v : FlipRecord.Row) : shifted (shifted v (-(d:Int))) (d:Int) = v := by
    funext p
    exact congrArg v (by omega : p+(d:Int)+(-d:Int)=p)
  have unshiftA : shifted a d = r := canon r
  have unshiftB : shifted b d = s := canon s
  have tr := FlipRecord.pair_local a b L localEq
  have fl : pairWord (FlipRecord.flip a d) L = pairWord (FlipRecord.flip b d) L := by
    apply FlipRecord.pair_local
    intro p lo hi
    simp only [FlipRecord.flip,localEq p lo hi]
  rw [←unshiftA,←unshiftB,←FlipRecord.eastern_pivotal_iff _ _ _ pos,
      ←FlipRecord.eastern_pivotal_iff _ _ _ pos,tr,fl]

theorem outside_reach (L d : Nat) (far : L<d) (r : FlipRecord.Row) : ¬reached r L d := by
  rintro ⟨t,ht,p,hp,diff⟩
  apply diff
  apply Ruliology.CellularAutomata.Rule30LightCone.evol_window
  intro q hlow hhigh
  simp [FlipRecord.flip,show q ≠ 0 by omega]

private theorem total_one_prefix (k s : Nat) :
    total k (fun j => (decide (j<s)).toNat) = min k s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [total,ih]
    by_cases lt : k<s
    · simp only [decide_eq_true lt,Bool.toNat_true]
      omega
    · simp only [decide_eq_false lt,Bool.toNat_false]
      omega

/-- The numerical record is the largest positive displacement reached,
with 0 when none was reached. This identifies it without expected values. -/
theorem record_tail (L : Nat) (u : Bits) (d : Nat) (pos : 0<d) (small : d≤L) :
    d ≤ record L u ↔ reached (ring L u) L d := by
  classical
  have initialSegment (k : Nat) :
      ∃ s ≤ k, (∀ j < k, (j<s ↔ reached (ring L u) L (j+1))) := by
    induction k with
    | zero => exact ⟨0,by omega,fun j hj => by omega⟩
    | succ k ih =>
      obtain ⟨s,sk,prior⟩ := ih
      by_cases last : reached (ring L u) L (k+1)
      · exact ⟨k+1,by omega,fun j hj => ⟨fun _ => reached_down _ _ _ _ (by omega) last,fun _ => hj⟩⟩
      · refine ⟨s,by omega,fun j hj => ?_⟩
        by_cases endAt : j=k
        · subst j; exact ⟨fun h => by omega,fun h => (last h).elim⟩
        · exact prior j (by omega)
  obtain ⟨s,smallS,hs⟩ := initialSegment L
  have value : record L u = s := by
    unfold record
    rw [total_congr L (originHit L u) (fun j => (decide (j<s)).toNat) (fun j hj => ?_),
      total_one_prefix, Nat.min_eq_right smallS]
    unfold originHit
    by_cases lt : j<s
    · exact congrArg Bool.toNat ((decide_eq_true ((hs j hj).mp lt)).trans (decide_eq_true lt).symm)
    · exact congrArg Bool.toNat ((decide_eq_false (fun h => lt ((hs j hj).mpr h))).trans (decide_eq_false lt).symm)
  rw [value, ← show d-1<s ↔ reached (ring L u) L d by simpa [show d-1+1=d by omega] using hs (d-1) (by omega)]
  omega


/-- Exact re-rooting: summing all translated physical pivot events over the
fair seed cube gives the sum of the numerical records of one origin flip. -/
theorem recenter_mean (L : Nat) (x : Bits) :
    sumx (2*L+2) x (fun u => total L (hit L u)) =
      sumx (2*L+2) x (record L) := by
  unfold record
  rw [sum_total,sum_total]
  apply total_congr
  intro j _
  rw [CubeBoundary.sumx_congr _ _ (fun u => hit_rotate L u j)]
  exact CubeBoundary.sumx_rotate (2*L+2) (j+1) x (fun u => originHit L u j) (by omega)

/-- The finite entropy of the physical two-column trace, bounded by its
compulsory western information and the mean maximum leftward reach of
one single-site perturbation, in an exact product of natural numbers. -/
theorem entropy_origin_record (L : Nat) :
    let n := 2*L+2
    let x : Bits := fun _ => false
    let T := tab n x (label L)
    2^(n*2^n) ≤
      2^(2^n*(L+2) + sumx n x (record L)) *
      factors (4^(L+1)) (fun i => (T.fibre i).mass ^ (T.fibre i).mass) := by
  dsimp only
  have bound := PhysicalEntropy.entropy_reach L
  dsimp only at bound
  rwa [recenter_mean] at bound

end Ruliology.CellularAutomata.Rule30FlipReachEntropy.OriginMean

end

section

/-! The natural-number part of the deficit identity: directed edges inside the word fibres plus
the summed single-flip records equal L times the cube size. -/
namespace Ruliology.CellularAutomata.Rule30FlipReachEntropy.EastDependence
open CubeBoundary (tab sumx total)
open PhysicalEntropy (label)

def inside (L : Nat) : Nat :=
  total (4^(L+1)) (fun i => ((tab (2*L+2) (fun _ => false) (label L)).fibre i).edges)

/-- Every directed flip internal to a physical word fibre is an eastern bit.
The complement among eastern bits counts the single-flip mean west record. -/
theorem inside_record (L : Nat) :
    inside L + sumx (2*L+2) (fun _ => false) (OriginMean.record L) =
      L * 2^(2*L+2) := by
  let n := 2*L+2
  let x : PhysicalEntropy.Bits := fun _ => false
  have partition := CubeBoundary.Table.edge_partition (4^(L+1)) (tab n x (label L))
    (CubeBoundary.tab_covered n x (label L) _ (fun _ => PhysicalEntropy.encode_lt ..))
  rw [CubeBoundary.changes_tab, CubeBoundary.sumx_congr n x (fun u => PhysicalEntropy.pivotal_total L u),
      CubeBoundary.sumx_add n x (fun _ => L+2) (fun u => total L (PhysicalEntropy.hit L u)),
      CubeBoundary.sumx_const, OriginMean.recenter_mean] at partition
  change inside L + (2^n*(L+2) + sumx n x (OriginMean.record L)) = n*2^n at partition
  rw [show n = (L+2)+L by dsimp [n]; omega, Nat.add_mul] at partition
  dsimp [n,x] at partition ⊢
  rw [Nat.mul_comm (2^((L+2)+L)) (L+2)] at partition
  rw [show (L+2)+L=2*L+2 by omega] at partition
  omega

end Ruliology.CellularAutomata.Rule30FlipReachEntropy.EastDependence

end

section

/-! Every first arrival pairs two otherwise identical western observation
pasts with opposite next target colours. Thus any prediction costs at
least half the mass of each single-site first-arrival event. -/
namespace Ruliology.CellularAutomata.Rule30FlipReachEntropy.FirstHitLower
open FlipRecord (Row flip shifted reached confined_left flip_shift shift_evol)
open Ruliology.CellularAutomata.Rule30Realization (evol)

/-- First time the historical record of a flip at zero reaches depth j. -/
def arrival (x : Row) (t j : Nat) : Prop := reached x (t+1) j ∧ ¬reached x t j

/-- The predictor can see the whole closed western half-line. -/
def past (x : Row) (t : Nat) (s : Fin (t+1)) (p : {p : Int // p≤0}) :=
  evol x s.val p.val

def misses (x : Row) (t : Nat) (F : (Fin (t+1) → {p : Int // p≤0} → Bool) → Bool) :=
  (decide (F (past x t) ≠ evol x (t+1) 0)).toNat

/-- On a physical first arrival from j>0, both orientations have the
same western history through t and opposite target colours at t+1. -/
theorem first_contact {x : Row} {t j : Nat} (pos : 0<j) (a : arrival (shifted x j) t j) :
    past (flip x j) t = past x t ∧ evol (flip x j) (t+1) 0 ≠ evol x (t+1) 0 := by
  have start : ∀ q : Int, q≤0 → flip x j q = x q := by
    intro q hq; simp [FlipRecord.flip,show q≠(j:Int) by omega]
  have prev : ∀ s ≤ t, ∀ p : Int, p≤0 → evol (flip x j) s p = evol x s p := by
    intro s hs p hp
    apply Classical.byContradiction
    intro diff
    apply a.2
    refine ⟨s,hs,p-(j:Int),by omega,?_⟩
    simpa only [flip_shift,shift_evol,Int.sub_add_cancel] using diff
  refine ⟨?_,?_⟩
  · funext s p; exact prev s.val (by omega) p.val p.property
  · intro latest
    have centre : ∀ s ≤ t+1, evol (flip x j) s 0 = evol x s 0 := by
      intro s hs
      by_cases earlier : s≤t
      · exact prev s earlier 0 (by omega)
      · rwa [show s=t+1 by omega]
    obtain ⟨s,hs,p,hp,ne⟩ := a.1
    apply ne
    rw [flip_shift,shift_evol,shift_evol]
    exact confined_left start centre s hs (p+j) (by omega)

/-- One forecast error, exactly, on the two equiprobable completions of a
coordinate when a first arrival occurs. This holds for every past-only rule. -/
theorem paired_errors {x : Row} {t j : Nat} (pos : 0<j)
    (F : (Fin (t+1) → {p : Int // p≤0} → Bool) → Bool)
    (h : arrival (shifted x j) t j) :
    misses x t F + misses (flip x j) t F = 1 := by
  obtain ⟨old,diff⟩ := first_contact pos h
  unfold misses
  rw [old]
  cases a : F (past x t) <;> cases b : evol x (t+1) 0 <;>
    cases c : evol (flip x j) (t+1) 0 <;> simp_all

/-- The arrival event has both orientations together. -/
theorem arrival_involution (x : Row) (t j : Nat) (pos : 0<j) :
    arrival (shifted (flip x j) j) t j ↔ arrival (shifted x j) t j := by
  have flip_twice : flip (flip x j) j = x := by
    funext p; by_cases h : p=(j:Int) <;> simp [FlipRecord.flip,h]
  simp only [arrival,←FlipRecord.eastern_pivotal_iff _ _ _ pos,flip_twice]
  simp only [ne_comm]

/-- A record reaching depth j+1 by tick t+1 already reached depth j
by tick t. Radius one prevents skipping an intermediate depth. -/
theorem previous_depth {x : Row} {t j : Nat} (h : reached x (t+1) (j+1)) :
    reached x t j := by
  obtain ⟨s,hs,p,hp,diff⟩ := h
  cases s with
  | zero =>
    change flip x 0 p ≠ x p at diff
    have hp0 : p≠0 := by omega
    simp [FlipRecord.flip,hp0] at diff
  | succ s =>
    apply Classical.byContradiction
    intro no
    have same (q : Int) (hq : q≤-(j:Int)) : evol (flip x 0) s q=evol x s q := by
      apply Classical.byContradiction
      exact fun ne => no ⟨s,by omega,q,hq,ne⟩
    exact diff (by simp only [evol,same (p-1) (by omega),same p (by omega),same (p+1) (by omega)])

/-- Distinct westward thresholds cannot have the same first tick. -/
theorem one_gain {x : Row} {t j k : Nat} (hj : arrival x t j) (hk : arrival x t k) : j=k := by
  have ordered {a b : Nat} (small : a<b) (ha : arrival x t a) (hb : arrival x t b) : False := by
    have bump : reached x (t+1) (a+1) := by
      obtain ⟨s,hs,p,hp,ne⟩ := hb.1
      exact ⟨s,hs,p,by omega,ne⟩
    exact ha.2 (previous_depth bump)
  by_cases eq : j=k
  · exact eq
  · by_cases lt : j<k
    · exact (ordered lt hj hk).elim
    · exact (ordered (by omega : k<j) hk hj).elim


private theorem flip_comm (u : CubeBoundary.Row) (k j : Nat) (b : Bool) (h : k≠j) :
    CubeBoundary.write (CubeBoundary.flipBit u j) k b =
      CubeBoundary.flipBit (CubeBoundary.write u k b) j := by
  funext q
  by_cases a : q=k
  · subst q; simp [CubeBoundary.write,CubeBoundary.flipBit,h]
  · by_cases d : q=j
    · subst q; simp [CubeBoundary.write,CubeBoundary.flipBit,Ne.symm h]
    · simp [CubeBoundary.write,CubeBoundary.flipBit,a,d]

private theorem exterior_flip (n j : Nat) (hj : n≤j) (u : CubeBoundary.Row)
    (f : CubeBoundary.Row → Nat) :
    CubeBoundary.sumx n u (fun v => f (CubeBoundary.flipBit v j)) =
      CubeBoundary.sumx n (CubeBoundary.flipBit u j) f := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    simp only [CubeBoundary.sumx,ih (by omega),flip_comm _ n j _ (by omega)]

theorem sum_flip (n j : Nat) (hj : j<n) (u : CubeBoundary.Row)
    (f : CubeBoundary.Row → Nat) :
    CubeBoundary.sumx n u (fun v => f (CubeBoundary.flipBit v j)) = CubeBoundary.sumx n u f := by
  induction n generalizing u with
  | zero => omega
  | succ n ih =>
    by_cases low : j<n
    · simp only [CubeBoundary.sumx,ih low]
    · have eq : j=n := by omega
      subst j
      simp only [CubeBoundary.sumx,exterior_flip _ _ (Nat.le_refl n),CubeBoundary.flip_write_same,Bool.not_false,Bool.not_true]
      omega

/-- Assign sites 0,…,m−1 freely, holding the full exterior at base. -/
def window (base : Row) (m : Nat) (v : CubeBoundary.Row) (p : Int) : Bool :=
  if 0≤p ∧ p<(m:Int) then v p.toNat else base p

private theorem flip_window (base : Row) {m j : Nat} (hj : j<m) (u : CubeBoundary.Row) :
    window base m (CubeBoundary.flipBit u j) = FlipRecord.flip (window base m u) j := by
  funext p
  by_cases pos : 0≤p ∧ p<(m:Int)
  · by_cases target : p=(j:Int)
    · subst p; simp [window,CubeBoundary.flipBit,CubeBoundary.write,FlipRecord.flip,hj]
    · simp [window,CubeBoundary.flipBit,CubeBoundary.write,FlipRecord.flip,pos,target,
        show p.toNat≠j by omega]
  · have h : p ≠ (j:Int) := by omega
    simp [window,FlipRecord.flip,pos,h]

noncomputable def occurred (x : Row) (t j : Nat) : Nat := by
  classical
  exact if arrival (shifted x j) t j then 1 else 0

/-- Exact integer comparison on each finite box, at arbitrary fixed exterior.
The target's entire western past is available. Use m=n+1 to include every
positive site from which a first hit can reach the target by tick n. -/
theorem finite_forecast_bound (base : Row) (m t j : Nat) (pos : 0<j) (hj : j<m)
    (x : CubeBoundary.Row) (F : (Fin (t+1) → {p : Int // p≤0} → Bool) → Bool) :
    CubeBoundary.sumx m x (fun u => occurred (window base m u) t j) ≤
      2*CubeBoundary.sumx m x (fun u => misses (window base m u) t F) := by
  classical
  let e := fun u => misses (window base m u) t F
  have h (u : CubeBoundary.Row) : occurred (window base m u) t j ≤ e u + e (CubeBoundary.flipBit u j) := by
    dsimp only [e]
    rw [flip_window base hj]
    by_cases hit : arrival (shifted (window base m u) j) t j
    · rw [paired_errors pos F hit]
      simp [occurred,hit]
    · simp [occurred,hit]
  have total := CubeBoundary.sumx_le m x h
  rw [CubeBoundary.sumx_add,sum_flip m j hj x e] at total
  change CubeBoundary.sumx m x _ ≤ 2*CubeBoundary.sumx m x e
  omega

/-- A finite list of candidate sources costs at most one copy of the error
bound per source. Choosing a narrow band is legitimate without assuming
independence between the different first arrivals. -/
theorem band_forecast_bound (base : Row) (m t k : Nat) (x : CubeBoundary.Row)
    (F : (Fin (t+1) → {p : Int // p≤0} → Bool) → Bool) (source : Nat → Nat)
    (valid : ∀ i<k, 0<source i ∧ source i<m) :
    CubeBoundary.total k (fun i => CubeBoundary.sumx m x
        (fun u => occurred (window base m u) t (source i))) ≤
      k*(2*CubeBoundary.sumx m x (fun u => misses (window base m u) t F)) := by
  induction k with
  | zero => simp [CubeBoundary.total]
  | succ k ih =>
    rw [CubeBoundary.total,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => valid i (by omega)))
      (finite_forecast_bound base m t (source k) (valid k (by omega)).1 (valid k (by omega)).2 x F)

/-- Sum over every positive source in causal range at tick t+1. -/
theorem all_sources_forecast_bound (base : Row) (t : Nat) (x : CubeBoundary.Row)
    (F : (Fin (t+1) → {p : Int // p≤0} → Bool) → Bool) :
    CubeBoundary.total (t+1) (fun i => CubeBoundary.sumx (t+2) x
        (fun u => occurred (window base (t+2) u) t (i+1))) ≤
      (t+1)*(2*CubeBoundary.sumx (t+2) x (fun u => misses (window base (t+2) u) t F)) :=
  band_forecast_bound base (t+2) t (t+1) x F (fun i => i+1) (fun _ _ => ⟨by omega,by omega⟩)

noncomputable def crossed (x : Row) (t j : Nat) : Nat := by
  classical
  exact if reached x t j then 1 else 0

noncomputable def firstCrossing (x : Row) (t j : Nat) : Nat := by
  classical
  exact if arrival x t j then 1 else 0

/-- Pathwise tail sums: an increase of the record counts exactly the new
thresholds. Choose all causally accessible depths or any nominated band. -/
theorem count_gains (x : Row) (t k : Nat) (depth : Nat → Nat) :
    CubeBoundary.total k (fun i => crossed x (t+1) (depth i)) =
      CubeBoundary.total k (fun i => crossed x t (depth i)) +
      CubeBoundary.total k (fun i => firstCrossing x t (depth i)) := by
  classical
  have monotone {j : Nat} (h : reached x t j) : reached x (t+1) j := by
    obtain ⟨s,hs,p,hp,ne⟩ := h
    exact ⟨s,by omega,p,hp,ne⟩
  have split (j : Nat) : crossed x (t+1) j = crossed x t j + firstCrossing x t j := by
    by_cases old : reached x t j
    · simp [crossed,firstCrossing,arrival,old,monotone old]
    · by_cases new : reached x (t+1) j <;> simp [crossed,firstCrossing,arrival,old,new]
  induction k with
  | zero => rfl
  | succ k ih => simp only [CubeBoundary.total,ih,split (depth k)]; omega

end Ruliology.CellularAutomata.Rule30FlipReachEntropy.FirstHitLower

end

section

/-! A first-arrival lower bound for the same one-origin finite fair cone
as the entropy upper bound. Recentring takes place after averaging over
the backgrounds; the flipped perturbation itself is never periodized. -/
namespace Ruliology.CellularAutomata.Rule30FlipReachEntropy.FirstHitMean
open FirstHitLower (arrival past misses occurred crossed firstCrossing)
open PhysicalEntropy (row coordinate)
open OriginMean (ring)
open FlipRecord (shifted reached)
open CubeBoundary (sumx total)
abbrev Bits := CubeBoundary.Row

private theorem source_errors (t j : Nat) (x : Bits) (hj : 0<j) (small : j≤t+1)
    (F : (Fin (t+1) → {p : Int // p≤0} → Bool) → Bool) :
    let L := t+1
    sumx (2*L+2) x (fun u => occurred (row L u) t j) ≤
      2*sumx (2*L+2) x (fun u => misses (row L u) t F) := by
  dsimp only
  let L := t+1
  let k := L+1+j
  let E := fun u => misses (row L u) t F
  have hk : k<2*L+2 := by dsimp [k,L]; omega
  have site : coordinate L k=(j:Int) := by dsimp [coordinate,k]; omega
  have bound (u : Bits) : occurred (row L u) t j ≤ E u + E (CubeBoundary.flipBit u k) := by
    classical
    dsimp only [E]
    rw [PhysicalEntropy.row_switch _ _ hk,site]
    by_cases hit : arrival (shifted (row L u) j) t j
    · rw [FirstHitLower.paired_errors hj F hit]; simp [occurred,hit]
    · simp [occurred,hit]
  have h := CubeBoundary.sumx_le (2*L+2) x bound
  rw [CubeBoundary.sumx_add,FirstHitLower.sum_flip _ k hk x E] at h
  change sumx (2*L+2) x (fun u => occurred (row L u) t j) ≤ 2*sumx (2*L+2) x E
  omega

private theorem recenter_one (t j : Nat) (x : Bits) (hj : 0<j) :
    let L := t+1
    sumx (2*L+2) x (fun u => occurred (row L u) t j) =
      sumx (2*L+2) x (fun u => firstCrossing (ring L u) t j) := by
  dsimp only
  let L := t+1
  let n := 2*L+2
  have connect (u : Bits) (s : Nat) (hs : s≤L) :
      reached (shifted (row L u) j) s j ↔ reached (shifted (ring L u) j) s j := by
    apply OriginMean.threshold_window s j hj
    intro p pl ph
    apply OriginMean.ring_inside L u (p+j) <;> omega
  have eq (u : Bits) : occurred (row L u) t j =
      firstCrossing (ring L (CubeBoundary.rot n j u)) t j := by
    classical
    have reach := connect u (t+1) (Nat.le_refl L)
    have prior := connect u t (by dsimp [L]; omega)
    rw [OriginMean.ring_rotate] at reach prior
    unfold occurred firstCrossing arrival
    simp only [reach,prior]
    congr 1
  exact (CubeBoundary.sumx_congr n x eq).trans
    (CubeBoundary.sumx_rotate n j x (fun u => firstCrossing (ring L u) t j) (by dsimp [n]; omega))

/-- Count first arrivals of one origin flip in a candidate band and compare
with the total number of mistakes on the physical finite fair input cube. -/
theorem origin_band_forecast (t k : Nat) (x : Bits) (source : Nat → Nat)
    (valid : ∀ i<k, 0<source i ∧ source i≤t+1)
    (F : (Fin (t+1) → {p : Int // p≤0} → Bool) → Bool) :
    let L := t+1
    sumx (2*L+2) x (fun u => total k (fun i => firstCrossing (ring L u) t (source i))) ≤
      k*(2*sumx (2*L+2) x (fun u => misses (row L u) t F)) := by
  dsimp only
  induction k with
  | zero => simp [total,CubeBoundary.sumx_const]
  | succ k ih =>
    have last := valid k (by omega)
    have endBit := source_errors t (source k) x last.1 last.2 F
    dsimp only at endBit
    rw [recenter_one t (source k) x last.1] at endBit
    rw [Nat.succ_mul k (2*sumx (2*(t+1)+2) x (fun u => misses (row (t+1) u) t F))]
    simp only [total,CubeBoundary.sumx_add]
    exact Nat.add_le_add (ih (fun i hi => valid i (by omega))) endBit

/-- Historical record at the previous tick, on the same uniform ring as
the current-tick record. Each marginal uses its ordinary fair-cone law. -/
noncomputable def previous (t : Nat) (u : Bits) :=
  total (t+1) (fun i => crossed (ring (t+1) u) t (i+1))

private theorem totals_eq (k : Nat) (f g : Nat → Nat) (eq : ∀ i, f i=g i) :
    total k f = total k g := by rw [show f=g from funext eq]

/-- The aggregate gain of the ordinary origin flip, as a natural-number
inequality on the same fair cube counting the physical forecast errors.
Here L=t+1 is the number of past ticks. -/
theorem origin_record_forecast (t : Nat) (x : Bits)
    (F : (Fin (t+1) → {p : Int // p≤0} → Bool) → Bool) :
    let L := t+1
    sumx (2*L+2) x (OriginMean.record L) ≤
      sumx (2*L+2) x (previous t) +
      L*(2*sumx (2*L+2) x (fun u => misses (row L u) t F)) := by
  dsimp only
  let L := t+1
  have partition (u : Bits) : OriginMean.record L u =
      previous t u + total L (fun i => firstCrossing (ring L u) t (i+1)) := by
    classical
    have h : OriginMean.record L u = total L (fun i => crossed (ring L u) L (i+1)) := by
      apply totals_eq
      intro i
      by_cases hit : reached (ring L u) L (i+1) <;> simp [OriginMean.originHit,crossed,hit]
    exact h.trans (FirstHitLower.count_gains (ring L u) t L (fun i => i+1))
  rw [CubeBoundary.sumx_congr (2*L+2) x partition,CubeBoundary.sumx_add]
  apply Nat.add_le_add_left
  apply origin_band_forecast t L x (fun i => i+1) _ F
  intro i hi
  exact ⟨by omega,by dsimp [L] at hi; omega⟩

end Ruliology.CellularAutomata.Rule30FlipReachEntropy.FirstHitMean

end

section

/-! A quantitative deficit comparison on the true fair physical cube:
at least 2^L of the two-eastern-input faces split three to one. -/
namespace Ruliology.CellularAutomata.Rule30FlipReachEntropy.CornerPhysicalCount
noncomputable section
open CornerPhysical (N W won zero observe)
open CubeBoundary (sumx total tab)
open CornerDeficit (triples)

theorem winner_mass (L : Nat) (hL : 2≤L) :
    sumx (2*L) zero (won L)=2^L := CornerGateCore.winner_mass L hL

/-- At least 2^L winning faces in the physical adjacent-column table.
Each has size three in exactly one actual word fibre. -/
theorem physical_triples (L : Nat) (hL : 2≤L) :
    2^L ≤ total (W L) (fun i => triples ((tab (N L) zero (observe L)).fibre i)) := by
  rw [←winner_mass L hL]
  exact CornerPhysical.events_le_triples L hL

/-- Combine the sharp phase-space face count with the integer table
deficit. Both multiplicities and directed pivot counts below are the
ordinary unrotated physical values. -/
theorem physical_deficit (L : Nat) :
    let C := tab (N L) zero (PhysicalEntropy.label L)
    let q := total (W L) (fun i => triples ((tab (N L) zero (observe L)).fibre i))
    2^((N L)*2^(N L)-C.changes) * 27^q ≤
      CubeBoundary.factors (W L) (fun i => (C.fibre i).mass^(C.fibre i).mass)*16^q := by
  dsimp only
  let n := N L
  let A := tab n zero (observe L)
  let C := tab n zero (PhysicalEntropy.label L)
  have cover : A.covered (W L) := CubeBoundary.tab_covered _ _ _ _ (fun _ => PhysicalEntropy.encode_lt ..)
  have edges := CubeBoundary.Table.edge_partition (W L) A cover
  have changes : A.changes=C.changes := CornerOrder.changes_order (2*L) zero (PhysicalEntropy.label L)
  have mass (i : Nat) : (A.fibre i).mass=(C.fibre i).mass :=
    CornerOrder.mass_order (2*L) zero (PhysicalEntropy.label L) i
  have exp : (N L)*2^(N L)-C.changes = total (W L) (fun i => (A.fibre i).edges) := by
    change total (W L) (fun i => (A.fibre i).edges) + A.changes = (N L)*2^(N L) at edges
    rw [changes] at edges
    omega
  have raw := CornerDeficit.word_deficit A (W L)
  simp only [mass] at raw
  rw [exp]
  exact raw


private theorem reduce_exponent (a m k q : Nat) (hk : k≤q)
    (full : a*27^q ≤ m*16^q) : a*27^k ≤ m*16^k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.pow_add,Nat.pow_add,←Nat.mul_assoc,←Nat.mul_assoc] at full
  have extra : 16^j ≤ 27^j := Nat.pow_le_pow_left (by decide : 16≤27) j
  have bound := Nat.le_trans (Nat.mul_le_mul_left (a*27^k) extra) full
  exact Nat.le_of_mul_le_mul_right bound (Nat.pow_pos (by decide : 0<16))

/-- Quantitative strict deficit, entirely in natural numbers, for every
physical adjacent pair of length L+1 with L ≥ 2. -/
theorem physical_product (L : Nat) (hL : 2≤L) :
    let T := tab (N L) zero (PhysicalEntropy.label L)
    2^(total (W L) (fun i => (T.fibre i).edges)) * 27^(2^L) ≤
      CubeBoundary.factors (W L) (fun i => (T.fibre i).mass^(T.fibre i).mass) * 16^(2^L) := by
  dsimp only
  let T := tab (N L) zero (PhysicalEntropy.label L)
  have covered : T.covered (W L) := CubeBoundary.tab_covered _ _ _ _ (fun _ => PhysicalEntropy.encode_lt ..)
  have partition := CubeBoundary.Table.edge_partition (W L) T covered
  have exp : total (W L) (fun i => (T.fibre i).edges)=(N L)*2^(N L)-T.changes := by
    change total (W L) (fun i => (T.fibre i).edges) + T.changes = (N L)*2^(N L) at partition
    omega
  rw [exp]
  exact reduce_exponent _ _ _ _ (physical_triples L hL) (physical_deficit L)

end
end Ruliology.CellularAutomata.Rule30FlipReachEntropy.CornerPhysicalCount

end

section

/-! Exact controls of the strict bound. At L=1 the entropy and record
coincide; at L=2 the integer product attains the universal factor 27/16
on all four certified faces. The kernel evaluates the physical table. -/
namespace Ruliology.CellularAutomata.Rule30FlipReachEntropy.CornerSharp
open CubeBoundary (tab total factors)

def table (L : Nat) := tab (2*L+2) (fun _ => false) (PhysicalEntropy.label L)
def internal (L : Nat) := total (4^(L+1)) (fun i => ((table L).fibre i).edges)
def massProduct (L : Nat) := factors (4^(L+1)) (fun i => ((table L).fibre i).mass ^ ((table L).fibre i).mass)

set_option maxRecDepth 10000 in
theorem product_one : 2^(internal 1) = massProduct 1 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem product_two : 2^(internal 2) * 27^((2:Nat)^2) = massProduct 2 * 16^((2:Nat)^2) := by decide

end Ruliology.CellularAutomata.Rule30FlipReachEntropy.CornerSharp

end

section

/-! The westward record of one flipped cell never passes the kit's
recruitment frontier (`Rule30HealingBound`). The frontier reads one cell a
tick and climbs a diagonal on each black read, so a record of depth j by
tick L permits at most L − j black reads among the first L. -/
namespace Ruliology.CellularAutomata.Rule30FlipReachEntropy.HealingRecord

open Rule30Realization (evol)
open FlipRecord (Row flip reached)
open Rule30HealingBound (IsR30Z K recruitCount front_ge front_pos_nonincreasing
  K_eq_sub_one_add_recruitCount)

theorem evol_isR30 (x : Row) : IsR30Z (evol x) := by
  intro t p
  rfl

theorem start_agree (x : Row) : ∀ p : Int, p ≤ -1 → evol (flip x 0) 0 p = evol x 0 p := by
  intro p hp
  show flip x 0 p = x p
  simp [FlipRecord.flip, show p ≠ 0 by omega]

/-- The frontier's spatial position never moves east. -/
theorem front_mono (E : Nat → Int → Bool) {s : Nat} :
    ∀ L : Nat, s ≤ L → K E L - (L : Int) ≤ K E s - (s : Int)
  | 0, h => by
    have : s = 0 := by omega
    subst this
    exact Int.le_refl _
  | L + 1, h => by
    by_cases hs : s = L + 1
    · subst hs
      exact Int.le_refl _
    · have ih := front_mono E (s := s) L (by omega)
      have step := front_pos_nonincreasing E L
      omega

/-- **Record below the frontier.** If one flip at the origin has been seen
at or west of −j by tick L, then j plus the number of black cells read by
the background's recruitment frontier in its first L ticks is at most L. -/
theorem reach_le_frontier (x : Row) (L j : Nat) (h : reached x L j) :
    j + recruitCount (evol x) L ≤ L := by
  obtain ⟨t, ht, p, hp, ne⟩ := h
  have hf := front_ge (evol_isR30 x) (evol_isR30 (flip x 0)) (start_agree x) t p ne
  have hm := front_mono (evol x) L ht
  have hk := K_eq_sub_one_add_recruitCount (evol x) L
  omega

/-- The same frontier caps every eastern half-line change, not only one flip:
a difference seen at site p by tick L satisfies −p + B ≤ L. -/
theorem halfline_le_frontier (x y : Row) (agree : ∀ p : Int, p ≤ -1 → y p = x p)
    (L t : Nat) (ht : t ≤ L) (p : Int) (ne : evol y t p ≠ evol x t p) :
    -p + (recruitCount (evol x) L : Int) ≤ (L : Int) := by
  have hf := front_ge (evol_isR30 x) (evol_isR30 y) (by intro q hq; exact agree q hq) t p ne
  have hm := front_mono (evol x) L ht
  have hk := K_eq_sub_one_add_recruitCount (evol x) L
  omega

end Ruliology.CellularAutomata.Rule30FlipReachEntropy.HealingRecord

end

section

/-! Several eastern sources can first reach the target on the same tick.
Each first arrival pairs two inputs with one forecast error between them
(`FirstHitLower.paired_errors`). Counting every error once for each arrival
it serves and applying Cauchy–Schwarz gives, for any predictor of the target
from its western past and any finite list of sources,

  (Σ D)² + 2·(Σ miss)·(Σ D) ≤ 4·(Σ miss)·(Σ D²),

where D counts the listed sources first arriving on an input. With one
source this is `FirstHitLower.finite_forecast_bound`. -/
namespace Ruliology.CellularAutomata.Rule30FlipReachEntropy.ArrivalMultiplicity

open FlipRecord (Row flip shifted)
open FirstHitLower (arrival misses occurred window paired_errors arrival_involution sum_flip)
open CubeBoundary (sumx total flipBit write)

/-- Upstream `flip_window` is private; the same three-line proof. -/
theorem flip_window (base : Row) {m j : Nat} (hj : j<m) (u : CubeBoundary.Row) :
    window base m (flipBit u j) = flip (window base m u) j := by
  funext p
  by_cases pos : 0≤p ∧ p<(m:Int)
  · by_cases target : p=(j:Int)
    · subst p; simp [window,flipBit,write,FlipRecord.flip,hj]
    · simp [window,flipBit,write,FlipRecord.flip,pos,target,
        show p.toNat≠j by omega]
  · have h : p ≠ (j:Int) := by omega
    simp [window,FlipRecord.flip,pos,h]

theorem occurred_le (x : Row) (t j : Nat) : occurred x t j ≤ 1 := by
  classical
  by_cases h : arrival (shifted x j) t j <;> simp [occurred, h]

theorem misses_le (x : Row) (t : Nat) (F : (Fin (t+1) → {p : Int // p≤0} → Bool) → Bool) :
    misses x t F ≤ 1 := by
  unfold misses
  exact Bool.toNat_le _

theorem sumx_mul (n : Nat) (x : CubeBoundary.Row) (c : Nat) (f : CubeBoundary.Row → Nat) :
    sumx n x (fun u => c * f u) = c * sumx n x f := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [sumx, ih, Nat.mul_add]

theorem sumx_total (n : Nat) (x : CubeBoundary.Row) (k : Nat) (f : Nat → CubeBoundary.Row → Nat) :
    sumx n x (fun u => total k (fun i => f i u)) = total k (fun i => sumx n x (f i)) := by
  induction k with
  | zero =>
    show sumx n x (fun _ => 0) = 0
    rw [CubeBoundary.sumx_const]; simp
  | succ k ih =>
    show sumx n x (fun u => total k (fun i => f i u) + f k u) = total k (fun i => sumx n x (f i)) + sumx n x (f k)
    rw [CubeBoundary.sumx_add, ih]

theorem total_mul (k c : Nat) (f : Nat → Nat) : total k f * c = total k (fun i => f i * c) := by
  induction k with
  | zero => simp [total]
  | succ k ih => simp only [total, Nat.add_mul, ih]

theorem total_le (k : Nat) (f : Nat → Nat) (h : ∀ i, f i ≤ 1) : total k f ≤ k := by
  induction k with
  | zero => simp [total]
  | succ k ih => simp only [total]; have := h k; omega

/-- One source: twice the errors it pairs equal its arrival count. -/
theorem pair_sum (base : Row) (m t j : Nat) (pos : 0<j) (hj : j<m) (x : CubeBoundary.Row)
    (F : (Fin (t+1) → {p : Int // p≤0} → Bool) → Bool) :
    2 * sumx m x (fun u => occurred (window base m u) t j * misses (window base m u) t F) =
      sumx m x (fun u => occurred (window base m u) t j) := by
  classical
  have inv : ∀ u, occurred (window base m (flipBit u j)) t j = occurred (window base m u) t j := by
    intro u
    rw [flip_window base hj]
    by_cases hit : arrival (shifted (window base m u) j) t j
    · have hit' : arrival (shifted (flip (window base m u) j) j) t j :=
        (arrival_involution _ t j pos).mpr hit
      simp [occurred, hit, hit']
    · have hit' : ¬ arrival (shifted (flip (window base m u) j) j) t j :=
        fun h => hit ((arrival_involution _ t j pos).mp h)
      simp [occurred, hit, hit']
  have pt : ∀ u, occurred (window base m u) t j * misses (window base m u) t F +
      occurred (window base m u) t j * misses (window base m (flipBit u j)) t F =
      occurred (window base m u) t j := by
    intro u
    rw [flip_window base hj]
    by_cases hit : arrival (shifted (window base m u) j) t j
    · have pe := paired_errors pos F hit
      simp only [occurred, hit, ite_true, Nat.one_mul]
      exact pe
    · simp [occurred, hit]
  have swap : sumx m x (fun u => occurred (window base m u) t j * misses (window base m (flipBit u j)) t F) =
      sumx m x (fun u => occurred (window base m u) t j * misses (window base m u) t F) := by
    rw [← sum_flip m j hj x (fun u => occurred (window base m u) t j * misses (window base m u) t F)]
    apply CubeBoundary.sumx_congr
    intro u
    rw [inv u]
  have tot := CubeBoundary.sumx_congr m x pt
  rw [CubeBoundary.sumx_add, swap] at tot
  omega

/-- Pointwise inequality behind Cauchy–Schwarz for a zero-one weight. -/
theorem point_cs (p q d e : Nat) (he : e ≤ 1) :
    2 * p * q * (d * e) ≤ p * p * e + q * q * (d * d * e) := by
  rcases Nat.lt_or_ge e 1 with h0 | h1
  · have : e = 0 := by omega
    subst this; simp
  · have : e = 1 := by omega
    subst this
    simp only [Nat.mul_one]
    -- 2·p·(q·d) ≤ p·p + (q·d)·(q·d)
    have key : ∀ a b : Nat, 2 * a * b ≤ a * a + b * b := by
      intro a b
      rcases Nat.le_total a b with hab | hab
      · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
        simp only [Nat.mul_add, Nat.add_mul, Nat.two_mul, Nat.mul_comm c a]
        omega
      · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
        simp only [Nat.mul_add, Nat.add_mul, Nat.two_mul, Nat.mul_comm c b]
        omega
    have := key p (q * d)
    calc 2 * p * q * d = 2 * p * (q * d) := by simp only [Nat.mul_assoc]
      _ ≤ p * p + q * d * (q * d) := this
      _ = p * p + q * q * (d * d) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm d q d]

/-- Cauchy–Schwarz on the cube for a zero-one weight e and a bounded d. -/
theorem cube_cs (n : Nat) (x : CubeBoundary.Row) (d e : CubeBoundary.Row → Nat) (K : Nat)
    (he : ∀ u, e u ≤ 1) (hd : ∀ u, d u ≤ K) :
    sumx n x (fun u => d u * e u) * sumx n x (fun u => d u * e u) ≤
      sumx n x e * sumx n x (fun u => d u * d u * e u) := by
  have gen : ∀ p q : Nat, 2 * p * q * sumx n x (fun u => d u * e u) ≤
      p * p * sumx n x e + q * q * sumx n x (fun u => d u * d u * e u) := by
    intro p q
    rw [← sumx_mul, ← sumx_mul, ← sumx_mul, ← CubeBoundary.sumx_add]
    exact CubeBoundary.sumx_le n x (fun u => point_cs p q (d u) (e u) (he u))
  have h := gen (sumx n x (fun u => d u * e u)) (sumx n x e)
  rcases Nat.eq_zero_or_pos (sumx n x e) with h0 | hpos
  · have small : sumx n x (fun u => d u * e u) ≤ sumx n x (fun u => K * e u) :=
      CubeBoundary.sumx_le n x (fun u => Nat.mul_le_mul_right (e u) (hd u))
    rw [sumx_mul, h0, Nat.mul_zero] at small
    have z : sumx n x (fun u => d u * e u) = 0 := by omega
    rw [z]; simp
  · -- h : 2·S1·S0·S1 ≤ S1·S1·S0 + S0·S0·S2, so S0·(S1·S1) ≤ S0·(S0·S2)
    have h' : sumx n x e * (sumx n x (fun u => d u * e u) * sumx n x (fun u => d u * e u)) ≤
        sumx n x e * (sumx n x e * sumx n x (fun u => d u * d u * e u)) := by
      have e1 : 2 * sumx n x (fun u => d u * e u) * sumx n x e * sumx n x (fun u => d u * e u) =
          2 * (sumx n x e * (sumx n x (fun u => d u * e u) * sumx n x (fun u => d u * e u))) := by
        simp only [Nat.mul_comm, Nat.mul_left_comm]
      have e2 : sumx n x (fun u => d u * e u) * sumx n x (fun u => d u * e u) * sumx n x e =
          sumx n x e * (sumx n x (fun u => d u * e u) * sumx n x (fun u => d u * e u)) := by
        simp only [Nat.mul_comm]
      have e3 : sumx n x e * sumx n x e * sumx n x (fun u => d u * d u * e u) =
          sumx n x e * (sumx n x e * sumx n x (fun u => d u * d u * e u)) := by
        simp only [Nat.mul_assoc]
      rw [e1, e2, e3] at h
      omega
    exact Nat.le_of_mul_le_mul_left h' hpos

theorem total_congr (k : Nat) (f g : Nat → Nat) (h : ∀ i, i < k → f i = g i) :
    total k f = total k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [total]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem two_total (k : Nat) (f : Nat → Nat) : 2 * total k f = total k (fun i => 2 * f i) := by
  induction k with
  | zero => simp [total]
  | succ k ih => simp only [total, Nat.mul_add, ih]

/-- **Multiplicity forecast bound.** For every exterior, every predictor of
the target from its whole western past and every list of k valid eastern
sources, with D the number of listed sources first arriving at tick t+1 and
e the predictor's error indicator, summed over the free cube:
(ΣD)² + 2·(Σe)·(ΣD) ≤ 4·(Σe)·(ΣD²). -/
theorem multiplicity_forecast_bound (base : Row) (m t k : Nat) (x : CubeBoundary.Row)
    (F : (Fin (t+1) → {p : Int // p≤0} → Bool) → Bool) (source : Nat → Nat)
    (valid : ∀ i<k, 0<source i ∧ source i<m) :
    sumx m x (fun u => total k (fun i => occurred (window base m u) t (source i))) *
        sumx m x (fun u => total k (fun i => occurred (window base m u) t (source i))) +
      2 * sumx m x (fun u => misses (window base m u) t F) *
        sumx m x (fun u => total k (fun i => occurred (window base m u) t (source i))) ≤
      4 * sumx m x (fun u => misses (window base m u) t F) *
        sumx m x (fun u => total k (fun i => occurred (window base m u) t (source i)) *
          total k (fun i => occurred (window base m u) t (source i))) := by
  -- names for the four sums
  have hD : ∀ u, total k (fun i => occurred (window base m u) t (source i)) ≤ k :=
    fun u => total_le k _ (fun i => occurred_le _ t _)
  have he : ∀ u, misses (window base m u) t F ≤ 1 := fun u => misses_le _ t F
  -- 2·Σ D·e = Σ D
  have half : 2 * sumx m x (fun u => total k (fun i => occurred (window base m u) t (source i)) *
      misses (window base m u) t F) =
      sumx m x (fun u => total k (fun i => occurred (window base m u) t (source i))) := by
    have step1 : sumx m x (fun u => total k (fun i => occurred (window base m u) t (source i)) *
        misses (window base m u) t F) =
        total k (fun i => sumx m x (fun u => occurred (window base m u) t (source i) *
          misses (window base m u) t F)) := by
      rw [← sumx_total]
      apply CubeBoundary.sumx_congr
      intro u
      rw [total_mul]
    rw [step1, two_total, sumx_total]
    apply total_congr
    intro i hi
    exact pair_sum base m t (source i) (valid i hi).1 (valid i hi).2 x F
  -- Σ D²e + Σ D ≤ Σ D·e + Σ D²
  have shift : sumx m x (fun u => total k (fun i => occurred (window base m u) t (source i)) *
        total k (fun i => occurred (window base m u) t (source i)) * misses (window base m u) t F) +
      sumx m x (fun u => total k (fun i => occurred (window base m u) t (source i))) ≤
      sumx m x (fun u => total k (fun i => occurred (window base m u) t (source i)) *
        misses (window base m u) t F) +
      sumx m x (fun u => total k (fun i => occurred (window base m u) t (source i)) *
        total k (fun i => occurred (window base m u) t (source i))) := by
    rw [← CubeBoundary.sumx_add, ← CubeBoundary.sumx_add]
    apply CubeBoundary.sumx_le
    intro u
    have hu := he u
    rcases Nat.lt_or_ge (misses (window base m u) t F) 1 with h0 | h1
    · have z : misses (window base m u) t F = 0 := by omega
      rw [z]
      simp only [Nat.mul_zero, Nat.zero_add]
      exact Nat.le_mul_self _
    · have o : misses (window base m u) t F = 1 := by omega
      rw [o]
      simp only [Nat.mul_one]
      omega
  have cs := cube_cs m x (fun u => total k (fun i => occurred (window base m u) t (source i)))
    (fun u => misses (window base m u) t F) k he hD
  -- abbreviations as plain numbers for the final arithmetic
  generalize hS0 : sumx m x (fun u => misses (window base m u) t F) = S0 at *
  generalize hS1 : sumx m x (fun u => total k (fun i => occurred (window base m u) t (source i)) *
      misses (window base m u) t F) = S1 at *
  generalize hS2 : sumx m x (fun u => total k (fun i => occurred (window base m u) t (source i)) *
      total k (fun i => occurred (window base m u) t (source i)) * misses (window base m u) t F) = S2 at *
  generalize hSD : sumx m x (fun u => total k (fun i => occurred (window base m u) t (source i))) = SD at *
  generalize hSDD : sumx m x (fun u => total k (fun i => occurred (window base m u) t (source i)) *
      total k (fun i => occurred (window base m u) t (source i))) = SDD at *
  -- now: half : 2*S1 = SD; shift : S2 + SD ≤ S1 + SDD; cs : S1*S1 ≤ S0*S2
  subst half
  have a1 : 2 * S1 * (2 * S1) = 4 * (S1 * S1) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have a2 : 2 * S0 * (2 * S1) = 4 * (S0 * S1) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have a3 : 4 * S0 * SDD = 4 * (S0 * SDD) := by simp only [Nat.mul_assoc]
  have b1 : S2 + S1 ≤ SDD := by omega
  have b2 : S0 * S2 + S0 * S1 ≤ S0 * SDD := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left S0 b1
  rw [a1, a2, a3]
  omega

end Ruliology.CellularAutomata.Rule30FlipReachEntropy.ArrivalMultiplicity

end
