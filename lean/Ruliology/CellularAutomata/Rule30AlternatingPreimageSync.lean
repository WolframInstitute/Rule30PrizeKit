module

public import Ruliology.CellularAutomata.Rule30TraceEdge

/-!
# Alternating Preimage Sync

Physical `010b` resets the leftward inverse scan. Alternating preimage bands give width-dependent constant-run bounds and a far-right edge separation.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30AlternatingPreimageSync
open Ruliology.CellularAutomata Rule30Realization
open Ruliology.CellularAutomata.Rule30TraceEdge (HasLeftEdge)

/-- Increasing depth moves west, so depth `-1` is the first eastern cell. -/
def west (x : Int → Bool) (t : Nat) (d : Int) : Bool := evol x t (-d)

theorem inverse (x : Int → Bool) (t : Nat) (d : Int) :
    west x t (d+1) = (west x (t+1) d ^^ (west x t d || west x t (d-1))) := by
  have h (a b : Bool) : a = ((a ^^ b) ^^ b) := by cases a <;> cases b <;> rfl
  unfold west
  rw [show -(d+1) = -d-1 by omega, show -(d-1) = -d+1 by omega]
  exact h _ _

def carry (v : Bool × Bool) (b : Bool) : Bool × Bool := (v.2, b ^^ (v.1 || v.2))

def scan (image : Nat → Bool) (init : Bool × Bool) : Nat → Bool × Bool
  | 0 => init
  | n+1 => carry (scan image init n) (image n)

theorem scan_physical (x : Int → Bool) (t : Nat) (d : Int) (n : Nat) :
    scan (fun i => west x (t+1) (d+i)) (west x t (d-1), west x t d) n =
      (west x t (d+n-1), west x t (d+n)) := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan,ih]
    change (west x t (d+n), west x (t+1) (d+n) ^^ (west x t (d+n-1) || west x t (d+n))) = _
    rw [show d+(↑(n+1):Int)-1 = d+n by omega, show d+(↑(n+1):Int) = d+n+1 by omega,
      Bool.or_comm (west x t (d+n-1)), ← inverse]

theorem bit_after_010 (a b : Bool) : (carry (carry (carry (a,b) false) true) false).2 = true := by
  cases a <;> cases b <;> rfl

theorem bit_after_011 (a b : Bool) : (carry (carry (carry (a,b) false) true) true).2 = false := by
  cases a <;> cases b <;> rfl

theorem reset_after_010b (a b c : Bool) :
    carry (carry (carry (carry (a,b) false) true) false) c = (true,!c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- At depth `d`, reading physical image `010c` fixes the next two preimage cells. -/
theorem physical_010_reset (x : Int → Bool) (t : Nat) (d : Int)
    (h0 : west x (t+1) d = false) (h1 : west x (t+1) (d+1) = true)
    (h2 : west x (t+1) (d+2) = false) :
    west x t (d+3) = true ∧ west x t (d+4) = !(west x (t+1) (d+3)) := by
  have h := scan_physical x t d 4
  change carry (carry (carry (carry (_,_) (west x (t+1) (d+0)))
    (west x (t+1) (d+1))) (west x (t+1) (d+2))) (west x (t+1) (d+3)) =
      (west x t (d+4-1),west x t (d+4)) at h
  rw [Int.add_zero] at h
  rw [h0,h1,h2,reset_after_010b,show d+4-1=d+3 by omega] at h
  exact ⟨(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩

def alternate (phase : Bool) (m : Nat) : Bool := if m%2 = 0 then phase else !phase

theorem alternate_succ (phase : Bool) (m : Nat) : alternate phase (m+1) = !(alternate phase m) := by
  unfold alternate
  by_cases even : m%2 = 0
  · simp [even, show (m+1)%2 ≠ 0 by omega]
  · simp [even, show (m+1)%2 = 0 by omega]

private theorem four_alt (a b phase : Bool) :
    (carry (carry (carry (carry (a,b) phase) (!phase)) phase) (!phase)).2 = phase := by
  cases a <;> cases b <;> cases phase <;> rfl

/-- One rewind drops at most four cells from the near end and exposes one at the far end. -/
theorem rewind_one (x : Int → Bool) (t lo hi : Nat) (phase : Bool)
    (band : ∀ m : Nat, lo ≤ m → m < hi → west x (t+1) m = alternate phase m)
    (m : Nat) (near : lo+4 ≤ m) (far : m < hi+1) : west x t m = alternate phase m := by
  let d := m-4
  have where_m : d+4=m := by omega
  have readings (i : Nat) (small : i < 4) :
      west x (t+1) ((d:Int)+i) = alternate phase (d+i) := by
    rw [← Int.natCast_add]
    exact band _ (by omega) (by omega)
  have h := congrArg Prod.snd (scan_physical x t (d:Int) 4)
  change (carry (carry (carry (carry (_,_) (west x (t+1) ((d:Int)+(↑(0:Nat):Int))))
    (west x (t+1) ((d:Int)+(↑(1:Nat):Int)))) (west x (t+1) ((d:Int)+(↑(2:Nat):Int))))
    (west x (t+1) ((d:Int)+(↑(3:Nat):Int)))).2 = west x t ((d:Int)+4) at h
  rw [readings 0 (by decide), readings 1 (by decide), readings 2 (by decide),
    readings 3 (by decide)] at h
  change (carry (carry (carry (carry (_,_) (alternate phase d)) (alternate phase (d+1)))
    (alternate phase (d+1+1))) (alternate phase (d+1+1+1))).2 = _ at h
  simp only [alternate_succ, Bool.not_not, four_alt] at h
  show west x t (m:Int) = _
  rw [← where_m, Int.natCast_add]
  change west x t ((d:Int)+4) = alternate phase (d+1+1+1+1)
  simpa only [alternate_succ, Bool.not_not] using h.symm

theorem rewind (x : Int → Bool) (age T : Nat) (phase : Bool) (lo hi : Nat)
    (band : ∀ m : Nat, lo ≤ m → m < hi → west x (age+T) m = alternate phase m)
    (m : Nat) (near : lo+4*T ≤ m) (far : m < hi+T) : west x age m = alternate phase m := by
  induction T generalizing lo hi with
  | zero => exact band m (by omega) (by omega)
  | succ T ih =>
    exact ih (lo+4) (hi+1) (fun q a b => rewind_one x (age+T) lo hi phase band q a b)
      (by omega) (by omega)

private theorem or_opposite (b : Bool) : ((!b) || b) = true := by cases b <;> rfl

theorem constant_bridge (x : Int → Bool) (T stop : Nat) (phase : Bool)
    (center : ∀ t, T ≤ t → t < stop → west x t 0 = phase)
    (mask : ∀ t, T ≤ t → t+1 < stop → (west x t 0 || west x t (-1)) = true)
    (m t : Nat) (start : T ≤ t) (window : t+m < stop) : west x t m = alternate phase m := by
  induction m using Nat.strongRecOn generalizing t with
  | ind m ih =>
    cases m with
    | zero => simpa [alternate] using center t start (by omega)
    | succ m =>
      cases m with
      | zero =>
        have h := inverse x t 0
        change west x t 1 = (west x (t+1) 0 ^^ (west x t 0 || west x t (-1))) at h
        rw [center _ (by omega) (by omega), mask _ start (by omega)] at h
        simpa [alternate] using h
      | succ k =>
        have h := inverse x t ((k+1:Nat):Int)
        rw [show ((k+1:Nat):Int)+1 = ((k+1+1:Nat):Int) by omega,
          show ((k+1:Nat):Int)-1 = (k:Int) by omega] at h
        rw [ih (k+1) (by omega) (t+1) (by omega) (by omega),
          ih (k+1) (by omega) t start (by omega), ih k (by omega) t start (by omega)] at h
        simpa [alternate_succ, or_opposite] using h

theorem black_tail_sync (x : Int → Bool) (T B m : Nat)
    (center : ∀ t, T ≤ t → t < T+B → evol x t 0 = true)
    (near : 4*T ≤ m) (far : m < T+B) : x (-(m:Int)) = alternate true m := by
  have h : ∀ k, 0 ≤ k → k < B → west x T k = alternate true k := by
    intro k _ hk
    refine constant_bridge x T (T+B) true center ?_ k T (by omega) (by omega)
    intro t late fit
    simp [show west x t 0 = true from center t late (by omega)]
  exact rewind x 0 T true 0 B (by simpa only [Nat.zero_add] using h) m (by omega) (by omega)

theorem white_tail_sync (x : Int → Bool) (T B m : Nat)
    (center : ∀ t, T ≤ t → t < T+B → evol x t 0 = false) (latch : evol x T 1 = true)
    (near : 4*T ≤ m) (far : m < T+B) : x (-(m:Int)) = alternate false m := by
  have latched (k : Nat) (fit : T+k < T+B) : evol x (T+k) 1 = true := by
    induction k with
    | zero => exact latch
    | succ k ih =>
      change (evol x (T+k) 0 ^^ (evol x (T+k) 1 || evol x (T+k) 2)) = true
      rw [center _ (by omega) (by omega), ih (by omega)]
      rfl
  have h : ∀ k, 0 ≤ k → k < B → west x T k = alternate false k := by
    intro k _ hk
    refine constant_bridge x T (T+B) false center ?_ k T (by omega) (by omega)
    intro t late fit
    have hs := latched (t-T) (by omega)
    rw [show T+(t-T)=t by omega] at hs
    change (evol x t 0 || evol x t 1) = true
    simp [hs]
  exact rewind x 0 T false 0 B (by simpa only [Nat.zero_add] using h) m (by omega) (by omega)

theorem black_initial_cap (x : Int → Bool) (W B : Nat) (edge : HasLeftEdge x (-(W:Int)))
    (center : ∀ t, t < B → evol x t 0 = true) : B ≤ if W%2 = 0 then W+2 else W := by
  by_cases even : W%2 = 0
  · rw [ite_eq_left even]
    by_cases good : B ≤ W+2
    · exact good
    have forced := black_tail_sync x 0 B (W+2) (fun t _ fit => center t (by omega)) (by omega) (by omega)
    have zero := edge.2 (-(↑(W+2):Int)) (by omega)
    simp only [alternate, ite_eq_left (show (W+2)%2 = 0 by omega), zero] at forced
    contradiction
  · rw [ite_eq_right even]
    by_cases good : B ≤ W
    · exact good
    have forced := black_tail_sync x 0 B W (fun t _ fit => center t (by omega)) (by omega) (by omega)
    simp [alternate, even, edge.1] at forced

theorem black_run_cap (x : Int → Bool) (W T B : Nat) (edge : HasLeftEdge x (-(W:Int)))
    (center : ∀ t, T ≤ t → t < T+B → evol x t 0 = true) :
    T+B ≤ max (W+2) (4*T) := by
  by_cases h : T+B ≤ max (W+2) (4*T)
  · exact h
  let m := max (W+1+(W+1)%2) (4*T)
  have arithmetic : W < m ∧ 4*T ≤ m ∧ m%2 = 0 ∧ m < T+B := by
    unfold m
    omega
  have bit := black_tail_sync x T B m center arithmetic.2.1 arithmetic.2.2.2
  have zero := edge.2 (-(m:Int)) (by omega)
  simp only [zero, alternate, ite_eq_left arithmetic.2.2.1] at bit
  contradiction

/-- West profile before a white clock's first eastern black latch. -/
def whiteProfile (remaining m : Nat) : Bool :=
  if m = remaining+1 then true else if remaining+1 < m then alternate false m else false

theorem profile_before (f m : Nat) (h : m ≤ f) : whiteProfile f m = false := by
  simp [whiteProfile, show m ≠ f+1 by omega, show ¬ f+1 < m by omega]

private theorem profile_first (f : Nat) : whiteProfile f (f+1) = true := by
  simp [whiteProfile]

theorem profile_after (f m : Nat) (h : f+1 < m) :
    whiteProfile f m = alternate false m := by
  simp [whiteProfile, show m ≠ f+1 by omega, h]

theorem profile_zero (m : Nat) : whiteProfile 0 m = alternate false m := by
  by_cases zero : m = 0
  · subst m; decide
  by_cases one : m = 1
  · subst m; decide
  exact profile_after _ _ (by omega)

theorem profile_next (f m : Nat) : whiteProfile f (m+2) =
    (whiteProfile (f-1) (m+1) ^^ (whiteProfile f m || whiteProfile f (m+1))) := by
  cases f with
  | zero => simp [profile_zero, alternate_succ]
  | succ f =>
    change whiteProfile (f+1) (m+2) =
      (whiteProfile f (m+1) ^^ (whiteProfile (f+1) m || whiteProfile (f+1) (m+1)))
    by_cases before : m < f
    · rw [profile_before (f+1) (m+2) (by omega), profile_before f (m+1) (by omega),
        profile_before (f+1) m (by omega), profile_before (f+1) (m+1) (by omega)]
      rfl
    by_cases first : m=f
    · subst m
      rw [profile_first f, profile_first (f+1), profile_before _ f (by omega),
        profile_before _ (f+1) (by omega)]
      rfl
    by_cases near : m=f+1
    · rw [profile_after (f+1) (m+2) (by omega), profile_after f (m+1) (by omega),
        profile_before (f+1) m (by omega), show m+1=(f+1)+1 by omega, profile_first]
      simp [alternate_succ, show m+2=(f+1)+1+1 by omega]
    by_cases head : m=f+2
    · rw [profile_after (f+1) (m+2) (by omega), profile_after f (m+1) (by omega),
        profile_after (f+1) (m+1) (by omega), show m=(f+1)+1 by omega, profile_first]
      simp [alternate_succ]
    rw [profile_after (f+1) (m+2) (by omega), profile_after f (m+1) (by omega),
      profile_after (f+1) m (by omega), profile_after (f+1) (m+1) (by omega)]
    simp [alternate_succ]

theorem white_profile (x : Int → Bool) (B L : Nat)
    (center : ∀ t, t < B → west x t 0 = false)
    (east : ∀ t, t+1 < B → west x t (-1) = decide (L≤t))
    (m t : Nat) (fit : t+m < B) : west x t m = whiteProfile (L-t) m := by
  induction m using Nat.strongRecOn generalizing t with
  | ind m ih =>
    cases m with
    | zero => rw [profile_before _ _ (by omega)]; exact center t (by omega)
    | succ m =>
      cases m with
      | zero =>
        have h := inverse x t 0
        change west x t 1 = (west x (t+1) 0 ^^ (west x t 0 || west x t (-1))) at h
        rw [center _ (by omega), center _ (by omega), east _ (by omega)] at h
        by_cases latched : L≤t
        · simpa [whiteProfile, latched, show L-t=0 by omega] using h
        · rw [profile_before _ _ (by omega)]
          simpa [latched] using h
      | succ k =>
        have h := inverse x t ((k+1:Nat):Int)
        rw [show ((k+1:Nat):Int)+1 = ((k+1+1:Nat):Int) by omega,
          show ((k+1:Nat):Int)-1 = (k:Int) by omega] at h
        rw [ih (k+1) (by omega) (t+1) (by omega), ih (k+1) (by omega) t (by omega),
          ih k (by omega) t (by omega), show L-(t+1)=L-t-1 by omega] at h
        rw [profile_next (L-t) k]
        simpa only [Bool.or_comm (whiteProfile (L-t) k)] using h

private theorem latch_clock (p : Nat → Bool) (n : Nat)
    (step : ∀ t, t+1<n → p t=true → p (t+1)=true) :
    ∃ L, L≤n ∧ ∀ t, t<n → p t=decide (L≤t) := by
  induction n with
  | zero => exact ⟨0, by omega, fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨L, start, trace⟩ := ih (fun t ht => step t (by omega))
    cases last : p n with
    | true =>
      refine ⟨L, by omega, fun t ht => ?_⟩
      by_cases old : t<n
      · exact trace t old
      · have eq : t=n := by omega
        simpa only [eq, decide_eq_true start] using last
    | false =>
      have eq : L=n := by
        by_cases early : L<n
        · have hit : p (n-1)=true := by rw [trace _ (by omega), decide_eq_true (by omega : L≤n-1)]
          have arrived := step (n-1) (by omega) hit
          rw [show n-1+1=n by omega,last] at arrived
          contradiction
        · omega
      refine ⟨n+1, by omega, fun t ht => ?_⟩
      by_cases old : t<n
      · rw [trace t old, eq, decide_eq_false (by omega : ¬ n≤t), decide_eq_false (by omega : ¬ n+1≤t)]
      · simpa only [show t=n by omega, decide_eq_false (by omega : ¬ n+1≤n)] using last

theorem white_initial_latch (x : Int → Bool) (B : Nat)
    (center : ∀ t, t<B → evol x t 0=false) :
    ∃ L, L≤B-1 ∧ (∀ t, t+1<B → evol x t 1=decide (L≤t)) ∧
      (∀ m, m<B → x (-(m:Int))=whiteProfile L m) := by
  have latch (t : Nat) (fit : t+1<B-1) (bit : evol x t 1=true) : evol x (t+1) 1=true := by
    change (evol x t 0 ^^ (evol x t 1 || evol x t 2)) = true
    rw [center _ (by omega),bit]
    rfl
  obtain ⟨L, low, trace⟩ := latch_clock (fun t => evol x t 1) (B-1) latch
  refine ⟨L,low,fun t ht => trace t (by omega),fun m fit => ?_⟩
  exact white_profile x B L center (fun t ht => trace t (by omega)) m 0 (by omega)

theorem white_initial_profile (x : Int → Bool) (B : Nat)
    (center : ∀ t, t<B → evol x t 0=false) :
    ∃ L, L≤B-1 ∧ ∀ m, m<B → x (-(m:Int))=whiteProfile L m := by
  obtain ⟨L,low,_,profile⟩ := white_initial_latch x B center
  exact ⟨L,low,profile⟩

theorem white_initial_cap (x : Int → Bool) (W B : Nat) (edge : HasLeftEdge x (-(W:Int)))
    (center : ∀ t, t<B → evol x t 0=false) : B ≤ if W%2=0 then W+1 else W+2 := by
  obtain ⟨L, _, profile⟩ := white_initial_profile x B center
  let cap := if W%2=0 then W+1 else W+2
  change B≤cap
  by_cases good : B≤cap
  · exact good
  have onCap : W<cap ∧ cap%2=1 := by
    unfold cap
    split <;> omega
  have atWall := profile W (by omega)
  have small : L<W := by
    by_cases h : W≤L
    · rw [edge.1,profile_before L W h] at atWall
      contradiction
    · omega
  have atCap := profile cap (by omega)
  rw [edge.2 _ (by omega), profile_after _ _ (by omega)] at atCap
  simp [alternate, show cap%2≠0 by omega] at atCap

theorem far_right_edges (x y : Int → Bool) (W b : Nat)
    (leftEdge : HasLeftEdge x (-(W:Int))) (rightEdge : HasLeftEdge y (b:Int))
    (far : 2*((W+1)/2)+1 < b) : ∃ t, evol x t 0 ≠ evol y t 0 := by
  by_cases difference : ∃ t, evol x t 0 ≠ evol y t 0
  · exact difference
  exfalso
  have white (t : Nat) (ht : t<b) : evol x t 0=false := by
    have matchTrace : evol x t 0 = evol y t 0 := by
      by_cases he : evol x t 0 = evol y t 0
      · exact he
      · exact (difference ⟨t,he⟩).elim
    rw [matchTrace]
    exact Rule30TraceEdge.evol_eq_false_before_arrival rightEdge (by omega : (0:Int)≤b) (by omega)
  have bound := white_initial_cap x W b leftEdge white
  split at bound <;> omega

end Ruliology.CellularAutomata.Rule30AlternatingPreimageSync
