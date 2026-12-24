module

public import Ruliology.CellularAutomata.Rule30ForcingSets
public import Ruliology.CellularAutomata.Rule30Certificates.SparseRay

/-!
# Sparse forcing on adjacent right rays

For every starting row, 180 + 8n white readings on the rays from a and a+1
force the 267471 + 87867n initial cells from a white. All their light cones
stay in this interval. The same cost on a single ray gives 267471 + 87866n.
On both sides of a singleton, adding its center gives 361 + 16n readings
for agreement on the initial interval and the triangle above it.

After the 22 readings of `ShortRay.short_ray`, 27 steps use three to seven
readings each. Later steps use eight. If a first black lies j sites from the
right end, the reading h ticks back sees wheel j − 2h. Shifted masks check
the four strips in all sixteen phases. The short steps use the settling
time of just the required prefix. The long steps use the uniform bound.

This uses the four strips and deadlines of `Rule30FourLeftSides` and
`Rule30FourFronts`, and the cut and pinning argument of `Rule30ForcingSets`.
It gives upper bounds for lists. The sharp consecutive-window result concerns
a different geometry.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace Ruliology.CellularAutomata.Rule30SparseForcing
open Rule30Realization Rule30FiniteDiagonals Rule30AgedLeftDiagonals
open Rule30UniversalLeftSide (rowAt)
open Rule30ZeroBoundaryBarriers (evol_local)
open Rule30FourLeftSides (Sp Sp_mod A0 A1 B0 B1 A0_return A1_return B0_return B1_return)
open Rule30FourFrontsBase Rule30FourFronts Rule30ForcingSets

/-! ## Offsets back from the end of a diagonal -/

def taps : List Nat := [0,1,3,4,5,8,9,10]

def pilot : List Nat := [0,1,3,4,6,8,9]

/-- A bit at position j witnesses an observation on wheel j - 2*h.
Phase r is the phase ten ticks before the end. -/
def hits (v r : Nat) : List Nat → Nat
  | [] => 0
  | h :: hs => (rowAt 87867 v ((r + (10-h)) % 16) <<< (2*h)) ||| hits v r hs

theorem hits_spec {v r j : Nat} {hs : List Nat} (hb : (hits v r hs).testBit j = true) :
    ∃ h ∈ hs, 2*h ≤ j ∧ Sp v (j-2*h) ((r+(10-h)) % 16) = true := by
  induction hs with
  | nil => simp [hits] at hb
  | cons h hs ih =>
    rw [hits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hb
    rcases hb with hbit | rest
    · obtain ⟨hle, hk⟩ := Bool.and_eq_true_iff.mp hbit
      exact ⟨h, List.mem_cons_self, of_decide_eq_true hle, hk⟩
    · obtain ⟨u, hu, hle, hk⟩ := ih rest
      exact ⟨u, List.mem_cons_of_mem _ hu, hle, hk⟩

/-- For a strip, all sixteen phases cover every offset below n. -/
abbrev Full (v n : Nat) (hs : List Nat) : Prop :=
  (∀ h ∈ hs, h ≤ 10) ∧ ∀ r, r < 16 → hits v r hs % 2^n = 2^n - 1

theorem fullA0 : Full A0 87867 taps := by
  unfold Full
  constructor
  · intro h he; simp [taps] at he; omega
  · decide +kernel

theorem fullA1 : Full A1 87867 taps := by
  unfold Full
  constructor
  · intro h he; simp [taps] at he; omega
  · decide +kernel

theorem fullB0 : Full B0 87867 taps := by
  unfold Full
  constructor
  · intro h he; simp [taps] at he; omega
  · decide +kernel

theorem fullB1 : Full B1 87867 taps := by
  unfold Full
  constructor
  · intro h he; simp [taps] at he; omega
  · decide +kernel

theorem lowA0 : Full A0 53208 pilot := by
  unfold Full
  constructor
  · intro h he; simp [pilot] at he; omega
  · decide +kernel

theorem lowA1 : Full A1 53208 pilot := by
  unfold Full
  constructor
  · intro h he; simp [pilot] at he; omega
  · decide +kernel

theorem lowB0 : Full B0 53208 pilot := by
  unfold Full
  constructor
  · intro h he; simp [pilot] at he; omega
  · decide +kernel

theorem lowB1 : Full B1 53208 pilot := by
  unfold Full
  constructor
  · intro h he; simp [pilot] at he; omega
  · decide +kernel

/-- A schedule for the common prefix, with its coverage on all four strips. -/
abbrev PilotCoverage (n : Nat) (hs : List Nat) : Prop :=
  n ≤ 53208 ∧ Full A0 n hs ∧ Full A1 n hs ∧ Full B0 n hs ∧ Full B1 n hs

theorem pilot3 : PilotCoverage 35 [0,1,2] := by decide +kernel

theorem pilot4 : PilotCoverage 235 [0,1,3,4] := by decide +kernel

theorem pilot5 : PilotCoverage 721 [0,1,2,4,5] := by decide +kernel

theorem pilot6 : PilotCoverage 948 [0,1,3,4,6,7] := by decide +kernel

theorem pilot7 : PilotCoverage 53208 pilot :=
  ⟨by decide, lowA0, lowA1, lowB0, lowB1⟩

theorem hit_phase {hs : List Nat} {v j n : Nat} (hf : Full v n hs) (hr : rowAt 87867 v 16 = v)
    (hj : j < n) (u : Nat) :
    ∃ h ∈ hs, 2*h ≤ j ∧ Sp v (j-2*h) (u+(10-h)) = true := by
  have e := congrArg (fun y : Nat => y.testBit j) (hf.2 (u%16) (Nat.mod_lt _ (by decide)))
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hj, decide_true,
    Bool.true_and] at e
  obtain ⟨h, he, hle, bit⟩ := hits_spec e
  refine ⟨h, he, hle, ?_⟩
  rw [Sp_mod hr, ← Nat.mod_add_mod]
  exact bit

def Detect (hs : List Nat) (k T : Nat) : Prop :=
  ∀ (x : Int → Bool) (lo : Int), (∀ i, i < lo → x i = false) → x lo = true →
    ∀ j, j < k → ∃ h ∈ hs, 2*h ≤ j ∧ Ld x lo (j-2*h) (T-h) = true

theorem hit_of_strip {hs : List Nat} {n v s T j d K : Nat} {a : Nat → Nat → Bool}
    (hf : Full v n hs) (hr : rowAt 87867 v 16 = v) (strip : OnStrip a v s d K)
    (time : d + s + 10 ≤ T) (hj : j ≤ K) (hj' : j < n) :
    ∃ h ∈ hs, 2*h ≤ j ∧ a (j-2*h) (T-h) = true := by
  obtain ⟨h, he, hle, bit⟩ := hit_phase hf hr hj' (T-s-10)
  have := hf.1 h he
  refine ⟨h, he, hle, ?_⟩
  rw [show T-h = T-s-10+(10-h)+s by omega, strip _ (by omega) _ (by omega)]
  exact bit

theorem late {k T : Nat} (hk : k ≤ 87867) (ht : 177585 ≤ T) : Detect taps k T := by
  intro x lo hleft hlo j hj
  obtain ⟨s, hs, h⟩ := forced_front_four_left_side hleft hlo
  rcases h with h | h | h | h
  · exact hit_of_strip fullA0 A0_return h (by omega) (by omega) (by omega)
  · exact hit_of_strip fullA1 A1_return h (by omega) (by omega) (by omega)
  · exact hit_of_strip fullB0 B0_return h (by omega) (by omega) (by omega)
  · exact hit_of_strip fullB1 B1_return h (by omega) (by omega) (by omega)

theorem through {v s d : Nat} {w : Nat → Nat} {a : Nat → Nat → Bool}
    (h : AlignedFrom a v s (F w) 87866) (hd : d ≤ 87866) :
    OnStrip a v s (F w d) d :=
  onStrip_of_alignedFrom (F := F w) (fun _ hj => F_mono w hj)
    (fun j hj => h j (Nat.le_trans hj hd))

theorem early {hs : List Nat} {k T n : Nat}
    (ha : Full A0 n hs) (hb : Full A1 n hs) (hc : Full B0 n hs) (hd' : Full B1 n hs)
    (kn : k ≤ n) (hk : k ≤ 53208) (ht : F wdA0 (k-1) + 25 ≤ T) :
    Detect hs k T := by
  intro x lo hleft hlo j hj
  obtain ⟨s, hs, h⟩ := forced_front_four (Ld_recurrence (anchor := lo) hleft)
    (by simpa [Ld, evol] using hlo)
  have e1 : F wdA0 (k-1) = F wdA1 (k-1) :=
    F_congr _ (fun i hi => wA1_eq_A0 i (by omega))
  have e2 : F wdA0 (k-1) = F wdB0 (k-1) :=
    F_congr _ (fun i hi => wB0_eq_A0 i (by omega))
  have e3 : F wdB0 (k-1) = F wdB1 (k-1) :=
    F_congr _ (fun i hi => wB1_eq_B0 i (by omega))
  have hd : k-1 ≤ 87866 := by omega
  rcases h with h | h | h | h
  · exact hit_of_strip ha A0_return (through h hd) (by omega) (by omega) (by omega)
  · exact hit_of_strip hb A1_return (through h hd) (by omega) (by omega) (by omega)
  · exact hit_of_strip hc B0_return (through h hd) (by omega) (by omega) (by omega)
  · exact hit_of_strip hd' B1_return (through h hd) (by omega) (by omega) (by omega)

/-! ## Extend an initial white interval

The cell sampled at time T-h has its cone entirely inside the enlarged
interval. Cutting the row just before the interval therefore preserves it.
-/

def lastSamples (hs : List Nat) (p : Int) (T : Nat) : List (Nat × Int) :=
  hs.map (fun h => (T-h, p+((T-h : Nat) : Int)))

theorem sample_step {hs : List Nat} {a p : Int} {L k T : Nat} (hd : Detect hs k T)
    (hp : a ≤ p) (time : ∀ h ∈ hs, h ≤ T) (hend : p + 2*(T : Int) + 1 = a + (L : Int) + k)
    {x : Int → Bool} (old : ∀ i, a ≤ i → i < a + L → x i = false)
    (white : WhiteAt x (lastSamples hs p T)) :
    ∀ i, a ≤ i → i < a + ((L+k : Nat) : Int) → x i = false := by
  intro i left right
  by_cases earlier : i < a + L
  · exact old i left earlier
  cases hxi : x i with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨lo, l₁, l₂, hblack, before⟩ :=
      exists_leftmost k i (a := a + L) (by omega) (by omega) hxi
    have blank : ∀ q, q < lo → cut x a q = false := by
      intro q hq
      by_cases h : q < a
      · exact cut_left h
      rw [cut_right (by omega)]
      by_cases h' : q < a + L
      · exact old q (by omega) h'
      exact before q (by omega) hq
    have dark : cut x a lo = true := (cut_right (by omega)).trans hblack
    let j := (p + 2*(T : Int) - lo).toNat
    have hj : j < k := by unfold j; omega
    obtain ⟨h, mem, le, bit⟩ := hd (cut x a) lo blank dark j hj
    have hv : evol x (T-h) (p+((T-h : Nat) : Int)) = false :=
      white _ (List.mem_map.mpr ⟨h, mem, rfl⟩)
    have ht := time h mem
    unfold Ld at bit
    rw [show lo - ((T-h : Nat) : Int) + ((j-2*h : Nat) : Int) =
       p + ((T-h : Nat) : Int) by unfold j; omega] at bit
    have eq := evol_local (a := a) (b := a + (L : Int) + k)
      (x := x) (x' := cut x a) (fun _ he _ => cut_right he)
      (T-h) (p + ((T-h : Nat) : Int)) (by omega) (by omega)
    rw [eq, hv] at bit
    cases bit

/-- A list of the given size reads only this interval. Its rays start
between a and a+w, inclusive. -/
def Budget (a : Int) (L m w : Nat) : Prop :=
  ∃ C : List (Nat × Int), C.length = m ∧ Forces C a L ∧ ReadsWithin C a L ∧
    ∀ c ∈ C, c.2 - c.1 ≤ a + w

theorem add_samples {hs : List Nat} {a : Int} {L m k T w : Nat}
    (start : Budget a L m w) (hd : Detect hs k T)
    (time : ∀ h ∈ hs, h ≤ T) (fit : 2*T+1 ≤ L+k) (ray : L+k ≤ 2*T+1+w) :
    Budget a (L+k) (m+hs.length) w := by
  obtain ⟨C, len, forced, reads, rays⟩ := start
  let p := a + (L : Int) + k - 1 - 2*T
  have hp : a ≤ p := by unfold p; omega
  have he : p + 2*(T : Int) + 1 = a + (L : Int) + k := by unfold p; omega
  refine ⟨C ++ lastSamples hs p T, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, len]
    simp [lastSamples]
  · intro x hx
    obtain ⟨h₁, h₂⟩ := whiteAt_append.mp hx
    exact sample_step hd hp time he (forced x h₁) h₂
  · intro c hc
    rcases List.mem_append.mp hc with h | h
    · have := reads c h
      omega
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h
      dsimp
      omega
  · intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact rays c h
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h
      dsimp
      omega

theorem pilot_step {a : Int} {L m k A n : Nat} {hs : List Nat} (start : Budget a L m 0)
    (coverage : PilotCoverage n hs) (hk : k ≤ n) (front : F wdA0 (k-1) = A)
    (fit : 2*(A+25)+1 ≤ L+k) (odd : (L+k)%2 = 1) :
    Budget a (L+k) (m+hs.length) 0 := by
  obtain ⟨hn, ha, hb, hc, hd⟩ := coverage
  exact add_samples (T := (L+k)/2) start (early ha hb hc hd hk (Nat.le_trans hk hn) (by omega))
    (fun h hh => Nat.le_trans (ha.1 h hh) (by omega)) (by omega) (by omega)

theorem late_chain {a : Int} {L m : Nat} (start : Budget a L m 0)
    (large : 267305 ≤ L) (odd : L%2 = 1) (w : Nat) (hw : w ≤ 1) (n : Nat) :
    Budget a (L+(87866+w)*n) (m+8*n) w := by
  induction n with
  | zero =>
    obtain ⟨C, len, hf, hr, hs⟩ := start
    refine ⟨C, len, hf, hr, ?_⟩
    intro c hc
    have := hs c hc
    omega
  | succ n ih =>
    rw [Nat.mul_succ, Nat.mul_succ, ← Nat.add_assoc L, ← Nat.add_assoc m]
    apply add_samples (hs := taps) (T := (L+(87866+w)*n+(87866+w)-1)/2) ih
    · exact late (by omega) (by omega)
    · intro h hh; have := fullA0.1 h hh; omega
    · omega
    · by_cases w0 : w = 0
      · subst w
        omega
      · omega

/-! ## Intermediate deadlines

For the first 53,208 offsets the four profiles agree. Use the Kit's
kernel-verified walk from wheel 400, or direct reduction on short prefixes.
-/

private theorem at33 : F wdA0 33 = 46 := by decide +kernel

private theorem at59 : F wdA0 59 = 104 := by decide +kernel

private theorem at75 : F wdA0 75 = 142 := by decide +kernel

private theorem at101 : F wdA0 101 = 193 := by decide +kernel

private theorem at135 : F wdA0 135 = 262 := by decide +kernel

private theorem at189 : F wdA0 189 = 357 := by decide +kernel

private theorem at233 : F wdA0 233 = 437 := by decide +kernel

private theorem at323 : F wdA0 323 = 636 := by decide +kernel

private theorem at437 : F wdA0 437 = 853 :=
  F_of_S (b := 857) (frun_chain wdA0 0 400 37 (0,1) (783,784) (853,857) a_low
    (seg_black (v := A0) (h := 0) (g := 4) (d := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at591 : F wdA0 591 = 1151 :=
  F_of_S (b := 1153) (frun_chain wdA0 0 400 191 (0,1) (783,784) (1151,1153) a_low
    (seg_black (v := A0) (h := 0) (g := 22) (d := 14)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at719 : F wdA0 719 = 1427 :=
  F_of_S (b := 1428) (frun_chain wdA0 0 400 319 (0,1) (783,784) (1427,1428) a_low
    (seg_black (v := A0) (h := 0) (g := 40) (d := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at947 : F wdA0 947 = 1872 :=
  F_of_S (b := 1874) (frun_chain wdA0 0 400 547 (0,1) (783,784) (1872,1874) a_low
    (seg_black (v := A0) (h := 0) (g := 67) (d := 15)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at1309 : F wdA0 1309 = 2640 :=
  F_of_S (b := 2641) (frun_chain wdA0 0 400 909 (0,1) (783,784) (2640,2641) a_low
    (seg_black (v := A0) (h := 0) (g := 115) (d := 15)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at1767 : F wdA0 1767 = 3523 :=
  F_of_S (b := 3524) (frun_chain wdA0 0 400 1367 (0,1) (783,784) (3523,3524) a_low
    (seg_black (v := A0) (h := 0) (g := 171) (d := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at2399 : F wdA0 2399 = 4723 :=
  F_of_S (b := 4732) (frun_chain wdA0 0 400 1999 (0,1) (783,784) (4723,4732) a_low
    (seg_black (v := A0) (h := 0) (g := 246) (d := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at3205 : F wdA0 3205 = 6325 :=
  F_of_S (b := 6328) (frun_chain wdA0 0 400 2805 (0,1) (783,784) (6325,6328) a_low
    (seg_black (v := A0) (h := 0) (g := 346) (d := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at4253 : F wdA0 4253 = 8454 :=
  F_of_S (b := 8455) (frun_chain wdA0 0 400 3853 (0,1) (783,784) (8454,8455) a_low
    (seg_black (v := A0) (h := 0) (g := 479) (d := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at5645 : F wdA0 5645 = 11275 :=
  F_of_S (b := 11276) (frun_chain wdA0 0 400 5245 (0,1) (783,784) (11275,11276) a_low
    (seg_black (v := A0) (h := 0) (g := 655) (d := 10)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at7433 : F wdA0 7433 = 14994 :=
  F_of_S (b := 14995) (frun_chain wdA0 0 400 7033 (0,1) (783,784) (14994,14995) a_low
    (seg_black (v := A0) (h := 0) (g := 888) (d := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at9869 : F wdA0 9869 = 19922 :=
  F_of_S (b := 19929) (frun_chain wdA0 0 400 9469 (0,1) (783,784) (19922,19929) a_low
    (seg_black (v := A0) (h := 0) (g := 1196) (d := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at13099 : F wdA0 13099 = 26479 :=
  F_of_S (b := 26486) (frun_chain wdA0 0 400 12699 (0,1) (783,784) (26479,26486) a_low
    (seg_black (v := A0) (h := 0) (g := 1605) (d := 14)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at17469 : F wdA0 17469 = 35214 :=
  F_of_S (b := 35216) (frun_chain wdA0 0 400 17069 (0,1) (783,784) (35214,35216) a_low
    (seg_black (v := A0) (h := 0) (g := 2151) (d := 13)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at23325 : F wdA0 23325 = 46877 :=
  F_of_S (b := 46879) (frun_chain wdA0 0 400 22925 (0,1) (783,784) (46877,46879) a_low
    (seg_black (v := A0) (h := 0) (g := 2880) (d := 12)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at30725 : F wdA0 30725 = 62240 :=
  F_of_S (b := 62241) (frun_chain wdA0 0 400 30325 (0,1) (783,784) (62240,62241) a_low
    (seg_black (v := A0) (h := 0) (g := 3840) (d := 15)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at41095 : F wdA0 41095 = 82785 :=
  F_of_S (b := 82788) (frun_chain wdA0 0 400 40695 (0,1) (783,784) (82785,82788) a_low
    (seg_black (v := A0) (h := 0) (g := 5125) (d := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at53207 : F wdA0 53207 = 107310 := F_low.1

private theorem at48635 : F wdA0 48635 = 98213 :=
  F_of_S (b := 98214) (frun_chain wdA0 0 400 48235 (0,1) (783,784) (98213,98214) a_low
    (seg_black (v := A0) (h := 0) (g := 6089) (d := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

theorem short_budget (a : Int) : Budget a 167 22 0 := by
  obtain ⟨l, f, r, onRay⟩ := ShortRay.short_ray a
  exact ⟨_, l, f, r, fun c hc => by rw [onRay c hc]; omega⟩

/-- The 27 extensions use 3, 4, 5, 6 and 7 readings for 1, 6, 4, 1 and 15 steps
respectively. Together with the starter this costs 22 + 3 + 24 + 20 + 6 + 105 = 180. -/
theorem base (a : Int) : Budget a 267471 180 0 := by
  have s0 := short_budget a
  have s1 : Budget a 201 25 0 :=
    pilot_step (k := 34) s0 pilot3 (by decide) at33 (by decide) (by decide)
  have s2 : Budget a 261 29 0 :=
    pilot_step (k := 60) s1 pilot4 (by decide) at59 (by decide) (by decide)
  have s3 : Budget a 337 33 0 :=
    pilot_step (k := 76) s2 pilot4 (by decide) at75 (by decide) (by decide)
  have s4 : Budget a 439 37 0 :=
    pilot_step (k := 102) s3 pilot4 (by decide) at101 (by decide) (by decide)
  have s5 : Budget a 575 41 0 :=
    pilot_step (k := 136) s4 pilot4 (by decide) at135 (by decide) (by decide)
  have s6 : Budget a 765 45 0 :=
    pilot_step (k := 190) s5 pilot4 (by decide) at189 (by decide) (by decide)
  have s7 : Budget a 999 49 0 :=
    pilot_step (k := 234) s6 pilot4 (by decide) at233 (by decide) (by decide)
  have s8 : Budget a 1323 54 0 :=
    pilot_step (k := 324) s7 pilot5 (by decide) at323 (by decide) (by decide)
  have s9 : Budget a 1761 59 0 :=
    pilot_step (k := 438) s8 pilot5 (by decide) at437 (by decide) (by decide)
  have s10 : Budget a 2353 64 0 :=
    pilot_step (k := 592) s9 pilot5 (by decide) at591 (by decide) (by decide)
  have s11 : Budget a 3073 69 0 :=
    pilot_step (k := 720) s10 pilot5 (by decide) at719 (by decide) (by decide)
  have s12 : Budget a 4021 75 0 :=
    pilot_step (k := 948) s11 pilot6 (by decide) at947 (by decide) (by decide)
  have s13 : Budget a 5331 82 0 :=
    pilot_step (k := 1310) s12 pilot7 (by decide) at1309 (by decide) (by decide)
  have s14 : Budget a 7099 89 0 :=
    pilot_step (k := 1768) s13 pilot7 (by decide) at1767 (by decide) (by decide)
  have s15 : Budget a 9499 96 0 :=
    pilot_step (k := 2400) s14 pilot7 (by decide) at2399 (by decide) (by decide)
  have s16 : Budget a 12705 103 0 :=
    pilot_step (k := 3206) s15 pilot7 (by decide) at3205 (by decide) (by decide)
  have s17 : Budget a 16959 110 0 :=
    pilot_step (k := 4254) s16 pilot7 (by decide) at4253 (by decide) (by decide)
  have s18 : Budget a 22605 117 0 :=
    pilot_step (k := 5646) s17 pilot7 (by decide) at5645 (by decide) (by decide)
  have s19 : Budget a 30039 124 0 :=
    pilot_step (k := 7434) s18 pilot7 (by decide) at7433 (by decide) (by decide)
  have s20 : Budget a 39909 131 0 :=
    pilot_step (k := 9870) s19 pilot7 (by decide) at9869 (by decide) (by decide)
  have s21 : Budget a 53009 138 0 :=
    pilot_step (k := 13100) s20 pilot7 (by decide) at13099 (by decide) (by decide)
  have s22 : Budget a 70479 145 0 :=
    pilot_step (k := 17470) s21 pilot7 (by decide) at17469 (by decide) (by decide)
  have s23 : Budget a 93805 152 0 :=
    pilot_step (k := 23326) s22 pilot7 (by decide) at23325 (by decide) (by decide)
  have s24 : Budget a 124531 159 0 :=
    pilot_step (k := 30726) s23 pilot7 (by decide) at30725 (by decide) (by decide)
  have s25 : Budget a 165627 166 0 :=
    pilot_step (k := 41096) s24 pilot7 (by decide) at41095 (by decide) (by decide)
  have s26 : Budget a 218835 173 0 :=
    pilot_step (k := 53208) s25 pilot7 (by decide) at53207 (by decide) (by decide)
  have s27 : Budget a 267471 180 0 :=
    pilot_step (k := 48636) s26 pilot7 (by decide) at48635 (by decide) (by decide)
  exact s27

/-! ## Forcing and pinning -/

/-- The two rays pass through a and a+1. Every observation reads inside
the interval it helps to force. -/
theorem sparse_forcing (a : Int) (n : Nat) :
    ∃ C : List (Nat × Int), C.length = 180 + 8 * n ∧
      Forces C a (267471+87867*n) ∧ ReadsWithin C a (267471+87867*n) ∧
      ∀ c ∈ C, c.2 - c.1 = a ∨ c.2 - c.1 = a+1 := by
  obtain ⟨C, len, hf, hr, rays⟩ :=
    late_chain (base a) (by decide) (by decide) 1 (by decide) n
  refine ⟨C, len, hf, hr, ?_⟩
  intro c hc
  have := rays c hc
  have := (hr c hc).1
  omega

/-- With a single ray one loses just one site per step. -/
theorem one_ray (a : Int) (n : Nat) :
    ∃ C : List (Nat × Int), C.length = 180 + 8 * n ∧
      Forces C a (267471+87866*n) ∧ ReadsWithin C a (267471+87866*n) ∧
      ∀ c ∈ C, c.2 - c.1 = a := by
  obtain ⟨C, len, hf, hr, rays⟩ :=
    late_chain (base a) (by decide) (by decide) 0 (by decide) n
  refine ⟨C, len, hf, hr, ?_⟩
  intro c hc
  have := rays c hc
  have := (hr c hc).1
  omega

/-- For any length, allowing the final observation to read past the end. -/
theorem every_length (a : Int) (M : Nat) :
    ∃ C : List (Nat × Int), C.length ≤ 180 + 8 * (M/87867) ∧ Forces C a M := by
  obtain ⟨C, len, hf, _⟩ := Rule30SparseForcing.sparse_forcing a (M/87867)
  exact ⟨C, by omega, forces_mono hf (by omega)⟩

/-- Apply the two disjoint side tests and observe the central bit. -/
theorem pinning (n : Nat) :
    ∃ C : List (Nat × Int), C.length = 361 + 16 * n ∧ PinsSeed C (267471+87867*n) := by
  obtain ⟨L, l, f, r, _⟩ := Rule30SparseForcing.sparse_forcing (-((267471+87867*n : Nat) : Int)) n
  obtain ⟨R, l', f', r', _⟩ := Rule30SparseForcing.sparse_forcing 1 n
  refine ⟨L ++ (0,0) :: R, ?_, pins_of_forces f r f' r'⟩
  rw [List.length_append, List.length_cons, l, l']
  omega

/-- Agreement on the sampled cells extends throughout the interior cone. -/
theorem triangle (n : Nat) :
    ∃ C : List (Nat × Int), C.length = 361 + 16 * n ∧
      ∀ x : Int → Bool, (∀ c ∈ C, evol x c.1 c.2 = Rule30Jen.cell c.1 c.2) →
      ∀ (t : Nat) (p : Int), -(267471+87867*(n : Int)) ≤ p-t →
        p+t ≤ 267471+87867*(n : Int) → evol x t p = Rule30Jen.cell t p := by
  obtain ⟨C, len, h⟩ := pinning n
  exact ⟨C, len, fun _ hx t p _ _ => pinned_triangle h hx t p (by omega) (by omega)⟩

/-- The 22 observations also give a necessary test, by locality. -/
theorem short_iff (p : Int) (x : Int → Bool) :
    WhiteAt x (ShortRay.sample p) ↔
      ∀ i, p ≤ i → i < p + 167 → x i = false := by
  constructor
  · exact ShortRay.forces_short p x
  · intro blank c hc
    have cone := (ShortRay.short_ray p).2.2.1 c hc
    apply Rule30LightCone.evol_eq_false_of_window_false
    intro i lo hi
    exact blank i (by omega) (by omega)

/-- The same row-independent list tests whiteness in both directions. -/
theorem sparse_iff (a : Int) (n : Nat) :
    ∃ C : List (Nat × Int), C.length = 180 + 8 * n ∧
      ReadsWithin C a (267471+87867*n) ∧
      (∀ c ∈ C, c.2 - c.1 = a ∨ c.2 - c.1 = a+1) ∧
      ∀ x : Int → Bool, WhiteAt x C ↔
        ∀ i, a ≤ i → i < a + ((267471+87867*n : Nat) : Int) → x i = false := by
  obtain ⟨C, len, hf, hr, rays⟩ := Rule30SparseForcing.sparse_forcing a n
  refine ⟨C, len, hr, rays, fun x => ⟨hf x, ?_⟩⟩
  intro blank c hc
  have cone := hr c hc
  apply Rule30LightCone.evol_eq_false_of_window_false
  intro i lo hi
  exact blank i (by omega) (by omega)

end Ruliology.CellularAutomata.Rule30SparseForcing
