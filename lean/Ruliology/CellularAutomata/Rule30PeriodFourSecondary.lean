module

public import Ruliology.CellularAutomata.Rule30PeriodFourLockTower

/-!
# Primitive eight-tick secondary wall clock in the period-4 ether-lock tower

Partitions the 109 phase-tagged `Rule30Ether.wallStates` into eight deterministic one-step classes
(`lift_table`, `lift_step`) emitting the primitive period-8 word `01010000` (`dial_minimal`). At
every rung `d : Nat` of `Rule30PeriodFourLockTower`, entry at tick `T` forces the first wall cell
`depthAt j d + 1` to follow `dial` with least period `8` across every right-tail continuation
(`clock_of_frame`, `tower_secondary_clock`, `transfer_clock`), supplying the positive-column
periodicity disjunct of `Rule30Ether.Lock`. Also certifies all-tail entry and period-8 locking for
the delayed twelve-bit seeds `73` (`0001`), `29` (`0011`), and `1149` (`0111`) (`named_all_tail`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodFourSecondary

open Rule30Jen Rule30Ether Rule30StripCertificates Rule30PeriodFourLockTower

def codes : List (List Nat) :=
  [[106, 618, 1642, 2666, 3690, 4202, 4714, 5738, 6762, 7786],
   [171, 939, 1963, 2987, 4267, 5035, 6059, 6315, 7083, 8107],
   [168, 424, 1192, 2216, 3496, 4264, 4520, 5288, 6312, 6568, 7336],
   [429, 685, 1197, 1965, 3501, 3757, 4013, 4525, 4781, 5293, 6061, 6573, 6829, 7597, 8109],
   [164, 676, 1188, 1700, 2212, 2724, 3748, 4004, 4260, 4772, 5284, 5796, 6052, 6308, 6820, 7844, 8100],
   [190, 446, 702, 1726, 2750, 3518, 4030, 4286, 4542, 4798, 5822, 6078, 6590, 6846, 7614, 7870, 8126],
   [130, 386, 642, 1154, 1666, 2690, 3714, 4226, 4482, 4738, 5250, 5762, 6530, 6786, 7810],
   [454, 710, 1734, 2758, 3782, 4038, 4550, 4806, 5830, 6086, 6598, 6854, 7878, 8134]]

def layer (r : Nat) : List (List Bool) :=
  ((codes.getD (r % 8) []).map fun z => seg z.testBit 13)

def dial (r : Nat) : Bool := decide (r % 8 = 1 ∨ r % 8 = 3)

theorem lift_table : (∀ r : Fin 8, ∀ v ∈ layer r.val,
    ((r.val+2)%4, v) ∈ wallStates ∧ v.headD false = dial r.val ∧
      ∀ x : Bool, wallStep ((r.val+2)%4) v x ∈ layer (r.val+1)) ∧
    (∀ e ∈ wallStates, ∃ r : Fin 8, (r.val+2)%4 = e.1 ∧ e.2 ∈ layer r.val) := by
  decide +kernel

theorem layer_mod {a b : Nat} (h : a%8 = b%8) : layer a = layer b := by simp only [layer, h]

theorem lift_step {r : Nat} {v : List Bool} (hv : v ∈ layer r) :
    ((r+2)%4, v) ∈ wallStates ∧ v.headD false = dial r ∧
    ∀ x, wallStep ((r+2)%4) v x ∈ layer (r+1) := by
  let s : Fin 8 := ⟨r%8, Nat.mod_lt _ (by decide)⟩
  have h := lift_table.1 s v (by simpa [s, layer] using hv)
  have h4 : (s.val+2)%4 = (r+2)%4 := by dsimp [s]; omega
  have h8 := layer_mod (a := s.val+1) (b := r+1) (by dsimp [s]; omega)
  rwa [h4, h8, show dial s.val = dial r by simp [s,dial]] at h

theorem clock_of_frame {w : List Bool} {j s : Nat} (al : aligned w j s = true)
    (d T r : Nat) (R : Nat → Bool) (phase : (r+2)%4 = (T+s)%4)
    {v : List Bool} (hv : v ∈ layer r)
    (entry : winDrv w (widthAt j d) R T = frameAt j d (T+s) v) (n : Nat) :
    drv (wordAt w) R (T+n) (depthAt j d + 1) = dial (r+n) := by
  have frames (k : Nat) : ∃ u ∈ layer (r+k),
      winDrv w (widthAt j d) R (T+k) = frameAt j d (T+k+s) u := by
    induction k with
    | zero => exact ⟨v, hv, entry⟩
    | succ k ih =>
      obtain ⟨u, hu, frame⟩ := ih
      obtain ⟨inWall, _, next⟩ := lift_step hu
      have alignPhase : (r+k+2)%4 = (T+k+s)%4 := by omega
      rw [alignPhase] at inWall next
      let x := drv (wordAt w) R (T+k) (widthAt j d + 1)
      refine ⟨wallStep ((T+k+s)%4) u x, next x, ?_⟩
      have driver : wordAt w (T+k) = ether j ((T+k+s)%4) := by
        rw [← aligned_spec al]; exact ether_congr rfl (by omega)
      rw [Nat.add_succ, winDrv_step1, frame, driver, step1_frameAt j d _ u inWall]
      rw [show T+k+1+s = T+k+s+1 by omega]
  obtain ⟨u, hu, frame⟩ := frames n
  let D := depthAt j d
  let F := drv (wordAt w) R
  have cut : rowOf F (T+n) D 13 = u := by
    have h := congrArg (List.drop D) frame
    rw [frameAt_ether] at h
    change (seg (fun i => F (T+n) (0+i+1)) (widthAt j d)).drop D = _ at h
    rw [show widthAt j d = D+13 by dsimp [D, depthAt, widthAt]; omega, seg_join,
      List.drop_left' (length_seg _ _), List.drop_left' (by rw [etherRow, length_seg])] at h
    simpa only [rowOf, Nat.zero_add] using h
  have read := congrArg (fun u : List Bool => u.headD false) cut
  exact read.trans (lift_step hu).2.1

theorem tower_secondary_clock {w : List Bool} {j s : Nat} (al : aligned w j s = true)
    (d T : Nat) (R : Nat → Bool)
    (en : InEtherWallAt j s d (T%4) (winDrv w (widthAt j d) R T)) :
    ∃ r : Fin 8, ∀ n, drv (wordAt w) R (T+n) (depthAt j d+1) = dial (r.val+n) := by
  obtain ⟨v, hv, entry⟩ := (inEtherWallAt_phase_mod j s d T _).1 en
  obtain ⟨r, phase, h⟩ := lift_table.2 ((T+s)%4,v) hv
  exact ⟨r, clock_of_frame al d T r.val R phase h entry⟩

theorem dial_minimal (r k : Nat) (per : ∀ n, dial (r+n+k) = dial (r+n)) : 8 ∣ k := by
  have finite : ∀ a b : Fin 8, (∀ i : Fin 8, dial (a.val+i.val+b.val) = dial (a.val+i.val)) →
      b.val = 0 := by decide
  have h := finite ⟨r%8, Nat.mod_lt _ (by decide)⟩ ⟨k%8, Nat.mod_lt _ (by decide)⟩ (by
    intro i
    change dial (r%8+i.val+k%8) = dial (r%8+i.val)
    have h1 : (r%8+i.val+k%8)%8 = (r+i.val+k)%8 := by omega
    have h2 : (r%8+i.val)%8 = (r+i.val)%8 := by omega
    simpa only [dial, h1, h2] using per i.val)
  exact Nat.dvd_of_mod_eq_zero h

def seed (m : Nat) (p : Nat) : Bool := m.testBit (p-1)
def east (b : Bool) (x : Nat) : Nat := ((x <<< 1) ||| b.toNat) ^^^ (x ||| (x >>> 1))
def run (w : List Bool) (m : Nat) : Nat → Nat
  | 0 => m
  | n+1 => east (wordAt w n) (run w m n)

theorem packed_right (w : List Bool) (m : Nat) : ∀ t i,
    (run w m t).testBit i = drv (wordAt w) (seed m) t (i+1) := by
  intro t
  induction t with
  | zero => intro i; simp [run, drv, seed]
  | succ t ih =>
    intro i
    rw [run, east, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or,
      Nat.testBit_shiftLeft, Nat.testBit_bool_toNat, Nat.testBit_shiftRight]
    change _ = rule (drv (wordAt w) (seed m) t i) (drv (wordAt w) (seed m) t (i+1))
      (drv (wordAt w) (seed m) t (i+1+1))
    cases i with
    | zero => simp [rule, ih, drv_col0]
    | succ i => simp [rule, ih, Nat.add_comm 1 (i+1)]

theorem win_packed (w : List Bool) (m t W : Nat) :
    winDrv w W (seed m) t = seg (run w m t).testBit W := by
  unfold winDrv rowOf
  apply Rule30Ether.seg_congr
  intro i _
  simpa using (packed_right w m t i).symm

def Matches (R : Nat → Bool) (m W : Nat) := ∀ i, i < W → R (i+1) = m.testBit i

def Captured (w : List Bool) (j s T r : Nat) (R : Nat → Bool) : Prop :=
  InEtherWallAt j s 0 (T%4) (winDrv w (widthAt j 0) R T) ∧
    ∀ n, drv (wordAt w) R (T+n) (depthAt j 0+1) = dial (r+n)

theorem transfer_clock {w : List Bool} {j s : Nat} (al : aligned w j s = true)
    (m T r z : Nat) (R : Nat → Bool)
    (pre : Matches R m (widthAt j 0+T)) (phase : (r+2)%4 = (T+s)%4)
    (wall : seg z.testBit 13 ∈ layer r)
    (entry : seg (run w m T).testBit (widthAt j 0) = frameAt j 0 (T+s) (seg z.testBit 13)) :
    Captured w j s T r R := by
  have same := winDrv_prefix_congr w (seed m) R T 0 (widthAt j 0)
    (fun i hi => by simpa [seed] using pre i (by omega))
  change winDrv w _ R T = winDrv w _ (seed m) T at same
  have frame := same.trans ((win_packed w m T (widthAt j 0)).trans entry)
  have native := (lift_step wall).1
  rw [phase] at native
  exact ⟨(inEtherWallAt_phase_mod j s 0 T _).2 ⟨_, native, frame⟩,
    clock_of_frame al 0 T r R phase wall frame⟩

theorem named_all_tail :
    (∀ R, Matches R 73 371 → Captured w0001 6 0 355 5 R) ∧
    (∀ R, Matches R 29 347 → Captured w0011 1 3 333 2 R) ∧
    (∀ R, Matches R 1149 369 → Captured w0111 2 2 356 4 R) := by
  refine ⟨fun R h => ?_, fun R h => ?_, fun R h => ?_⟩
  · exact transfer_clock (w := w0001) (j := 6) (s := 0) (by decide)
      73 355 5 1726 R h (by decide) (by decide) (by decide +kernel)
  · exact transfer_clock (w := w0011) (j := 1) (s := 3) (by decide)
      29 333 2 424 R h (by decide) (by decide) (by decide +kernel)
  · exact transfer_clock (w := w0111) (j := 2) (s := 2) (by decide)
      1149 356 4 5284 R h (by decide) (by decide) (by decide +kernel)

end Ruliology.CellularAutomata.Rule30PeriodFourSecondary
