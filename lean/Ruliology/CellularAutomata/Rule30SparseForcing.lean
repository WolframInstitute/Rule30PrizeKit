module

public import Ruliology.CellularAutomata.Rule30ForcingSets
public import Ruliology.CellularAutomata.Rule30Certificates.SparseRay

/-!
# Sparse forcing on adjacent right rays

For every starting row, 211 + 8n white readings on the rays from a and a+1
force the 267471 + 87867n initial cells from a white. All their light cones
stay in this interval. The same cost on a single ray gives 267471 + 87866n.
On both sides of a singleton, adding its center gives 423 + 16n readings
for agreement on the initial interval and the triangle above it.

After the 22 readings of `ShortRay.short_ray`, 27 steps use seven irregular
ages each, then each step uses eight. If a first black lies j sites from the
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

/-! ## Seven or eight offsets back from the end of a diagonal -/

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

theorem pilot_step {a : Int} {L m k A : Nat} (start : Budget a L m 0)
    (hk : k ≤ 53208) (front : F wdA0 (k-1) = A)
    (fit : 2*(A+25)+1 ≤ L+k) (odd : (L+k)%2 = 1) :
    Budget a (L+k) (m+7) 0 :=
  add_samples (T := (L+k)/2) start (early lowA0 lowA1 lowB0 lowB1 hk hk (by omega))
    (fun h hh => Nat.le_trans (lowA0.1 h hh) (by omega)) (by omega) (by omega)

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

private theorem at49 : F wdA0 49 = 82 := by decide +kernel

private theorem at63 : F wdA0 63 = 115 := by decide +kernel

private theorem at83 : F wdA0 83 = 157 := by decide +kernel

private theorem at109 : F wdA0 109 = 212 := by decide +kernel

private theorem at159 : F wdA0 159 = 290 := by decide +kernel

private theorem at209 : F wdA0 209 = 394 := by decide +kernel

private theorem at277 : F wdA0 277 = 536 := by decide +kernel

private theorem at367 : F wdA0 367 = 720 := by decide +kernel

private theorem at495 : F wdA0 495 = 968 :=
  F_of_S (b := 969) (frun_chain wdA0 0 400 95 (0,1) (783,784) (968,969) a_low
    (seg_black (v := A0) (h := 0) (g := 11) (d := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at659 : F wdA0 659 = 1297 :=
  F_of_S (b := 1299) (frun_chain wdA0 0 400 259 (0,1) (783,784) (1297,1299) a_low
    (seg_black (v := A0) (h := 0) (g := 32) (d := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at875 : F wdA0 875 = 1735 :=
  F_of_S (b := 1736) (frun_chain wdA0 0 400 475 (0,1) (783,784) (1735,1736) a_low
    (seg_black (v := A0) (h := 0) (g := 59) (d := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at1151 : F wdA0 1151 = 2308 :=
  F_of_S (b := 2314) (frun_chain wdA0 0 400 751 (0,1) (783,784) (2308,2314) a_low
    (seg_black (v := A0) (h := 0) (g := 95) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at1539 : F wdA0 1539 = 3082 :=
  F_of_S (b := 3083) (frun_chain wdA0 0 400 1139 (0,1) (783,784) (3082,3083) a_low
    (seg_black (v := A0) (h := 0) (g := 143) (d := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at2089 : F wdA0 2089 = 4124 :=
  F_of_S (b := 4125) (frun_chain wdA0 0 400 1689 (0,1) (783,784) (4124,4125) a_low
    (seg_black (v := A0) (h := 0) (g := 208) (d := 11)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at2801 : F wdA0 2801 = 5523 :=
  F_of_S (b := 5529) (frun_chain wdA0 0 400 2401 (0,1) (783,784) (5523,5529) a_low
    (seg_black (v := A0) (h := 0) (g := 296) (d := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at3743 : F wdA0 3743 = 7395 :=
  F_of_S (b := 7404) (frun_chain wdA0 0 400 3343 (0,1) (783,784) (7395,7404) a_low
    (seg_black (v := A0) (h := 0) (g := 413) (d := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at4947 : F wdA0 4947 = 9873 :=
  F_of_S (b := 9878) (frun_chain wdA0 0 400 4547 (0,1) (783,784) (9873,9878) a_low
    (seg_black (v := A0) (h := 0) (g := 568) (d := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at6537 : F wdA0 6537 = 13143 :=
  F_of_S (b := 13144) (frun_chain wdA0 0 400 6137 (0,1) (783,784) (13143,13144) a_low
    (seg_black (v := A0) (h := 0) (g := 772) (d := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at8649 : F wdA0 8649 = 17465 :=
  F_of_S (b := 17467) (frun_chain wdA0 0 400 8249 (0,1) (783,784) (17465,17467) a_low
    (seg_black (v := A0) (h := 0) (g := 1042) (d := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at11463 : F wdA0 11463 = 23198 :=
  F_of_S (b := 23201) (frun_chain wdA0 0 400 11063 (0,1) (783,784) (23198,23201) a_low
    (seg_black (v := A0) (h := 0) (g := 1400) (d := 13)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at15295 : F wdA0 15295 = 30846 :=
  F_of_S (b := 30847) (frun_chain wdA0 0 400 14895 (0,1) (783,784) (30846,30847) a_low
    (seg_black (v := A0) (h := 0) (g := 1878) (d := 13)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at20409 : F wdA0 20409 = 41052 :=
  F_of_S (b := 41054) (frun_chain wdA0 0 400 20009 (0,1) (783,784) (41052,41054) a_low
    (seg_black (v := A0) (h := 0) (g := 2516) (d := 11)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at21615 : F wdA0 21615 = 43451 :=
  F_of_S (b := 43452) (frun_chain wdA0 0 400 21215 (0,1) (783,784) (43451,43452) a_low
    (seg_black (v := A0) (h := 0) (g := 2666) (d := 10)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at26963 : F wdA0 26963 = 54533 :=
  F_of_S (b := 54535) (frun_chain wdA0 0 400 26563 (0,1) (783,784) (54533,54535) a_low
    (seg_black (v := A0) (h := 0) (g := 3359) (d := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at35865 : F wdA0 35865 = 72468 :=
  F_of_S (b := 72470) (frun_chain wdA0 0 400 35465 (0,1) (783,784) (72468,72470) a_low
    (seg_black (v := A0) (h := 0) (g := 4480) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at47659 : F wdA0 47659 = 96293 :=
  F_of_S (b := 96298) (frun_chain wdA0 0 400 47259 (0,1) (783,784) (96293,96298) a_low
    (seg_black (v := A0) (h := 0) (g := 5969) (d := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem at53207 : F wdA0 53207 = 107310 := F_low.1

theorem short_budget (a : Int) : Budget a 167 22 0 := by
  obtain ⟨l, f, r, onRay⟩ := ShortRay.short_ray a
  exact ⟨_, l, f, r, fun c hc => by rw [onRay c hc]; omega⟩

/-- Longer steps while the four strips agree. Each of these 27 extensions
uses seven readings. -/
theorem base (a : Int) : Budget a 267471 211 0 := by
  have s0 := short_budget a
  have s1 : Budget a 217 29 0 :=
    pilot_step (k := 50) s0 (by decide) at49 (by decide) (by decide)
  have s2 : Budget a 281 36 0 :=
    pilot_step (k := 64) s1 (by decide) at63 (by decide) (by decide)
  have s3 : Budget a 365 43 0 :=
    pilot_step (k := 84) s2 (by decide) at83 (by decide) (by decide)
  have s4 : Budget a 475 50 0 :=
    pilot_step (k := 110) s3 (by decide) at109 (by decide) (by decide)
  have s5 : Budget a 635 57 0 :=
    pilot_step (k := 160) s4 (by decide) at159 (by decide) (by decide)
  have s6 : Budget a 845 64 0 :=
    pilot_step (k := 210) s5 (by decide) at209 (by decide) (by decide)
  have s7 : Budget a 1123 71 0 :=
    pilot_step (k := 278) s6 (by decide) at277 (by decide) (by decide)
  have s8 : Budget a 1491 78 0 :=
    pilot_step (k := 368) s7 (by decide) at367 (by decide) (by decide)
  have s9 : Budget a 1987 85 0 :=
    pilot_step (k := 496) s8 (by decide) at495 (by decide) (by decide)
  have s10 : Budget a 2647 92 0 :=
    pilot_step (k := 660) s9 (by decide) at659 (by decide) (by decide)
  have s11 : Budget a 3523 99 0 :=
    pilot_step (k := 876) s10 (by decide) at875 (by decide) (by decide)
  have s12 : Budget a 4675 106 0 :=
    pilot_step (k := 1152) s11 (by decide) at1151 (by decide) (by decide)
  have s13 : Budget a 6215 113 0 :=
    pilot_step (k := 1540) s12 (by decide) at1539 (by decide) (by decide)
  have s14 : Budget a 8305 120 0 :=
    pilot_step (k := 2090) s13 (by decide) at2089 (by decide) (by decide)
  have s15 : Budget a 11107 127 0 :=
    pilot_step (k := 2802) s14 (by decide) at2801 (by decide) (by decide)
  have s16 : Budget a 14851 134 0 :=
    pilot_step (k := 3744) s15 (by decide) at3743 (by decide) (by decide)
  have s17 : Budget a 19799 141 0 :=
    pilot_step (k := 4948) s16 (by decide) at4947 (by decide) (by decide)
  have s18 : Budget a 26337 148 0 :=
    pilot_step (k := 6538) s17 (by decide) at6537 (by decide) (by decide)
  have s19 : Budget a 34987 155 0 :=
    pilot_step (k := 8650) s18 (by decide) at8649 (by decide) (by decide)
  have s20 : Budget a 46451 162 0 :=
    pilot_step (k := 11464) s19 (by decide) at11463 (by decide) (by decide)
  have s21 : Budget a 61747 169 0 :=
    pilot_step (k := 15296) s20 (by decide) at15295 (by decide) (by decide)
  have s22 : Budget a 82157 176 0 :=
    pilot_step (k := 20410) s21 (by decide) at20409 (by decide) (by decide)
  have s23 : Budget a 109121 183 0 :=
    pilot_step (k := 26964) s22 (by decide) at26963 (by decide) (by decide)
  have s24 : Budget a 144987 190 0 :=
    pilot_step (k := 35866) s23 (by decide) at35865 (by decide) (by decide)
  have s25 : Budget a 192647 197 0 :=
    pilot_step (k := 47660) s24 (by decide) at47659 (by decide) (by decide)
  have s26 : Budget a 245855 204 0 :=
    pilot_step (k := 53208) s25 (by decide) at53207 (by decide) (by decide)
  have s27 : Budget a 267471 211 0 :=
    pilot_step (k := 21616) s26 (by decide) at21615 (by decide) (by decide)
  exact s27

/-! ## Forcing and pinning -/

/-- The two rays pass through a and a+1. Every observation reads inside
the interval it helps to force. -/
theorem sparse_forcing (a : Int) (n : Nat) :
    ∃ C : List (Nat × Int), C.length = 211+8*n ∧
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
    ∃ C : List (Nat × Int), C.length = 211+8*n ∧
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
    ∃ C : List (Nat × Int), C.length ≤ 211+8*(M/87867) ∧ Forces C a M := by
  obtain ⟨C, len, hf, _⟩ := Rule30SparseForcing.sparse_forcing a (M/87867)
  exact ⟨C, by omega, forces_mono hf (by omega)⟩

/-- Apply the two disjoint side tests and observe the central bit. -/
theorem pinning (n : Nat) :
    ∃ C : List (Nat × Int), C.length = 423+16*n ∧ PinsSeed C (267471+87867*n) := by
  obtain ⟨L, l, f, r, _⟩ := Rule30SparseForcing.sparse_forcing (-((267471+87867*n : Nat) : Int)) n
  obtain ⟨R, l', f', r', _⟩ := Rule30SparseForcing.sparse_forcing 1 n
  refine ⟨L ++ (0,0) :: R, ?_, pins_of_forces f r f' r'⟩
  rw [List.length_append, List.length_cons, l, l']
  omega

/-- Agreement on the sampled cells extends throughout the interior cone. -/
theorem triangle (n : Nat) :
    ∃ C : List (Nat × Int), C.length = 423+16*n ∧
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
    ∃ C : List (Nat × Int), C.length = 211+8*n ∧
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
