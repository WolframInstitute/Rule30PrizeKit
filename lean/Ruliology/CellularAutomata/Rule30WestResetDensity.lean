module

public import Ruliology.CellularAutomata.Rule30DrivenEdgeRepetition
public import Ruliology.CellularAutomata.Rule30ErrorEdge
public import Ruliology.CellularAutomata.Rule30EveryKLine
public import Ruliology.CellularAutomata.Rule30ResetDensity
public import Ruliology.CellularAutomata.Rule30ZeroWallDiagonals

/-!
# A five-sevenths lower density of deep resets on recurrent strips

`Rule30ResetDensity.count_bound` limits the dry dates of a right-frame `Stream`: at most (2n+16)/7 of
any n consecutive rows avoid 010 and 011110 from some depth on. Here the same bound is carried to the
left side, to the pointed recurrent strips on which `LInfinity` asks for deep resets at every tick.

* `reverse_windows`: a sequence x that is not eventually periodic has a partner y, also not eventually
  periodic, whose windows of a given length, read backwards, are all windows of x beyond a given
  depth.
* `transfer`: hence every pointed recurrent strip has, for each start, depth, window width and time
  horizon, a stream whose windows are deep windows of the strip, reversed, moving two wheels deeper
  per tick.
* `transfer_bound`: every bound q · misses ≤ A valid for all streams holds for every such strip.
  `west_count` is the case of `count_bound`, and `not_dry_iff` says that a tick is counted exactly
  when it has no arbitrarily deep resets of length 1 or 4.
  `Rule30RecurrentStrip.one_of_three_unbounded` gives one tick in three.
* `uniform_count_of`, `uniform_count`: one width b serves all periodic odd bands of width at least b.
  Among any N consecutive phases at most (2N+16)/7 lack a complete short reset between lo and b. This
  is the unconditional counterpart of `Rule30ResetCompactness.uniform_factor`, which assumes
  `LInfinity`.
* `row_count`: the same count on the rows of every configuration with a leftmost black cell, from tick
  2^b on.

The stream in `transfer` depends on the time horizon, and b comes from compactness, with no numerical
value. `LInfinity` itself stays open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WestResetDensity

open Rule30AgedLeftDiagonals Rule30EveryKStatement Rule30RelaxedWindows Rule30ResetDensity
open Rule30DrivenEdgeRepetition (PointsLeft evolve_left recurrence_of_evolve
  recurrent_edge_no_periodic_tail)
open Rule30EveryKLine (bandK bandK_evol bandK_lt on_cycle rowAt_add testBit_bandK)
open Rule30HorizontalVocabulary.ParityBarrier (evolve)
open Rule30LeftUnbounded (code code_lt code_inj)
open Rule30Realization (evol)
open Rule30RayEntropyAndDryCollapse (Periodic pigeonhole_bounded)
open Rule30RecurrentStrip (Reset)
open Rule30RootedWhiteReturns (Column)

private theorem bound {P : Nat → Nat → Prop} (m : Nat) (h : ∀ j < m, ∃ k, P j k) :
    ∃ B, ∀ j < m, ∃ k ≤ B, P j k := by
  obtain ⟨B,hB⟩ := Rule30ZeroWallDiagonals.common_time (fun j B => j < m → ∃ k ≤ B, P j k)
    (fun _ _ _ le h hj => (h hj).imp fun _ u => ⟨Nat.le_trans u.1 le,u.2⟩) m (fun j _ => by
      by_cases hj : j < m
      · obtain ⟨k,hk⟩ := h j hj
        exact ⟨k,fun _ => ⟨k,Nat.le_refl _,hk⟩⟩
      · exact ⟨0,fun hj' => absurd hj' hj⟩)
  exact ⟨B,fun j hj => hB j (by omega) hj⟩

/-! ## Reversing an aperiodic sequence -/

/-- A context occurs three times beyond L, with different letters just before the latter two copies. -/
private theorem fork (x : Row) (hx : ¬Periodic x) (L w : Nat) :
    ∃ a m n : Nat, L ≤ a ∧ 0 < m ∧ 0 < n ∧ x (a+m-1) ≠ x (a+n-1) ∧
      (∀ k < w, x (a+m+k) = x (a+k)) ∧ (∀ k < w, x (a+n+k) = x (a+k)) := by
  classical
  let f (i : Nat) := code (fun k => x (i+k)) w
  -- beyond r, every context that occurs after L has already occurred there
  obtain ⟨r,hr⟩ := bound (P := fun j k => L ≤ k ∧ ((∃ i ≥ L, f i = j) → f k = j)) (2^w) (by
    intro j _
    by_cases H : ∃ i ≥ L, f i = j
    · obtain ⟨i,l,q⟩ := H; exact ⟨i,l,fun _ => q⟩
    · exact ⟨L,Nat.le_refl _,fun v => absurd v H⟩)
  -- every short period fails between r and R
  obtain ⟨R,hR⟩ := bound (P := fun j k => r < k ∧ x (k+(j+1)) ≠ x k) (2^w) (by
    intro j _
    apply Classical.byContradiction
    intro no
    exact hx ⟨r+1,j+1,by omega,fun i hi => Classical.byContradiction fun h => no ⟨i,hi,h⟩⟩)
  obtain ⟨i,hi,j,hj,hb,eq⟩ := pigeonhole_bounded f (R+L+1) (2^w) (fun _ _ => code_lt _ _)
  obtain ⟨k,hk,low,diff⟩ := hR (j-i-1) (by omega)
  rw [show j-i-1+1 = j-i by omega] at diff
  -- slide the repetition back to its first disagreement
  have seek (l : Nat) (large : k < l) (h : ∀ d < w, x (l+(j-i)+d) = x (l+d)) :
      ∃ u, r < u ∧ x (u+(j-i)) ≠ x u ∧ ∀ d < w, x (u+1+(j-i)+d) = x (u+1+d) := by
    induction l with
    | zero => omega
    | succ l ih =>
      by_cases z : x (l+(j-i)) = x l
      · refine ih (Nat.lt_of_le_of_ne (by omega) fun e => diff (e ▸ z)) fun d hd => ?_
        cases d with
        | zero => exact z
        | succ d =>
          have := h d (by omega)
          rwa [show l+1+(j-i)+d = l+(j-i)+(d+1) by omega,show l+1+d = l+(d+1) by omega] at this
      · exact ⟨l,by omega,z,h⟩
  obtain ⟨u,hu,ne,hh⟩ := seek i (by omega) fun d hd => by
    rw [show i+(j-i) = j by omega]
    exact code_inj (fun d => x (j+d)) (fun d => x (i+d)) w eq d hd
  obtain ⟨_,_,rL,_⟩ := hr (f L) (code_lt _ _)
  obtain ⟨a,ar,la,ha⟩ := hr (f (u+1)) (code_lt _ _)
  have right := code_inj (fun d => x (a+d)) (fun d => x (u+1+d)) w (ha ⟨u+1,by omega,rfl⟩)
  refine ⟨a,u+1+(j-i)-a,u+1-a,la,by omega,by omega,?_⟩
  rw [show a+(u+1+(j-i)-a) = u+1+(j-i) by omega,show a+(u+1-a) = u+1 by omega,
    show u+1+(j-i)-1 = u+(j-i) by omega,Nat.add_sub_cancel]
  exact ⟨ne,fun d hd => (hh d hd).trans (right d hd).symm,fun d hd => (right d hd).symm⟩

private theorem roll {i m : Nat} (h : 0 < m) :
    ((i+1)%m = 0 ∧ i%m+1 = m) ∨ ((i+1)%m = i%m+1 ∧ (i+1)/m = i/m) := by
  have lo := Nat.mod_lt i h
  have z : (i+1)%m = (i%m+1)%m := by
    rw [Nat.add_mod i 1 m,Nat.add_mod (i%m) 1 m,Nat.mod_mod]
  by_cases full : i%m+1 = m
  · left; rw [z,full,Nat.mod_self]; exact ⟨rfl,rfl⟩
  have a := Nat.div_add_mod i m
  rw [Nat.mul_comm] at a
  right
  refine ⟨z.trans (Nat.mod_eq_of_lt (by omega)),Nat.div_eq_of_lt_le (by omega) ?_⟩
  rw [Nat.succ_mul]; omega

/-- A sequence x that is not eventually periodic has a partner y, not eventually periodic either, such
that every window of y of length at most w+1, read backwards, is a window of x starting at L or
beyond. -/
theorem reverse_windows (x : Row) (hx : ¬Periodic x) (L w : Nat) :
    ∃ y : Row, ¬Periodic y ∧ ∀ i, ∃ j ≥ L, ∀ k ≤ w, k ≤ i → y (i-k) = x (j+k) := by
  -- two return walks to one context, of lengths m and n, are repeated to the common length D,
  -- and x chooses between them
  obtain ⟨a,m,n,la,hm,hn,diff,em,en⟩ := fork x hx L w
  let D := m*n
  have pos : 0 < D := Nat.mul_pos hm hn
  let size (i : Nat) := if x (i/D) then m else n
  have hp (i) : 0 < size i := by unfold size; split <;> assumption
  have dvd (i) : size i ∣ D := by
    unfold size D
    split
    · exact ⟨n,rfl⟩
    · exact ⟨m,Nat.mul_comm _ _⟩
  have back (i k : Nat) (hk : k < w) : x (a+size i+k) = x (a+k) := by
    unfold size
    split
    · exact em k hk
    · exact en k hk
  let r (i : Nat) := a+size i-1-i%size i
  have large (i) : a ≤ r i := by
    have := Nat.mod_lt i (hp i)
    unfold r; omega
  have jump (i k : Nat) (hk : k < w) : x (r i+k) = x (r (i+1)+1+k) := by
    have lt := Nat.mod_lt i (hp i)
    have pos' := hp (i+1)
    by_cases turn : (i+1)%D = 0
    · have mod (j) : (i+1)%size j = 0 := by rw [← Nat.mod_mod_of_dvd _ (dvd j),turn,Nat.zero_mod]
      have last := roll (i := i) (hp i)
      have := mod i
      rw [show r i = a by unfold r; omega,
        show r (i+1)+1 = a+size (i+1) by unfold r; rw [mod]; omega,back _ k hk]
    · have eq : size (i+1) = size i := by
        unfold size; rw [((roll pos).resolve_left fun h => turn h.1).2]
      unfold r
      rw [eq]
      rcases roll (i := i) (hp i) with ⟨z,hl⟩|⟨z,_⟩
      · rw [show a+size i-1-i%size i = a by omega,
          show a+size i-1-(i+1)%size i+1 = a+size i by omega,back _ k hk]
      · have := Nat.mod_lt (i+1) (hp i)
        congr 1; omega
  refine ⟨fun i => x (r i),?_,?_⟩
  · rintro ⟨N,p,p0,per⟩
    have atmul (k : Nat) : r (k*D) = a+(if x k then m else n)-1 := by
      have div : size (k*D) ∣ k*D := Nat.dvd_mul_left_of_dvd (dvd _) _
      unfold r
      rw [Nat.mod_eq_zero_of_dvd div,Nat.sub_zero]
      unfold size; rw [Nat.mul_div_cancel _ pos]
    refine hx ⟨N,p,p0,fun i hi => ?_⟩
    have h := period_mul (x := fun i => x (r i)) (T := N) per D (i*D)
      (Nat.le_trans hi (Nat.le_mul_of_pos_right _ pos))
    change x (r (i*D+D*p)) = x (r (i*D)) at h
    rw [Nat.mul_comm D p,← Nat.add_mul,atmul,atmul] at h
    cases v : x (i+p) <;> cases u : x i <;> simp [u,v,diff,Ne.symm diff] at h ⊢
  · intro i
    refine ⟨r i,Nat.le_trans la (large _),?_⟩
    intro k hk hi
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      rw [Nat.succ_sub_succ]
      exact (ih i (by omega) (by omega)).trans (by
        rw [jump i k (by omega),show r (i+1)+1+k = r (i+1)+(k+1) by omega])

/-! ## Streams from strips -/

private def evolR (x : Row) : Nat → Row
  | 0 => x
  | t+1 => fun i => evolR x t i ^^ (evolR x t (i-1) || evolR x t (i-2))

private theorem right_step (x : Row) (t : Nat) : Step (evolR x t) (evolR x (t+1)) := by
  intro i; simp [evolR]

private theorem backward {x y : Row} (h : Step x y) (hy : Periodic y) : Periodic x := by
  obtain ⟨n,p,hp,H⟩ := hy
  obtain ⟨a,_,b,lt,_,eq⟩ := pigeonhole_bounded (fun i => code (fun k => x (n+i*p+k)) 2) 0 (2^2)
    (fun _ _ => code_lt _ _)
  have e := code_inj (fun k => x (n+b*p+k)) (fun k => x (n+a*p+k)) 2 eq
  have pair (k : Nat) :
      x (n+b*p+k) = x (n+a*p+k) ∧ x (n+b*p+k+1) = x (n+a*p+k+1) := by
    induction k with
    | zero => exact ⟨e 0 (by decide),e 1 (by decide)⟩
    | succ k ih =>
      refine ⟨ih.2,?_⟩
      have z : y (n+b*p+k+2) = y (n+a*p+k+2) := by
        rw [show n+b*p+k+2 = n+k+2+b*p by omega,show n+a*p+k+2 = n+k+2+a*p by omega,
          period_mul H _ _ (by omega),period_mul H _ _ (by omega)]
      rw [h,h,ih.2,ih.1] at z
      cases u : (x (n+a*p+k+1) || x (n+a*p+k)) <;> simpa [u,Nat.add_assoc] using z
  have gt := Nat.mul_lt_mul_of_pos_right lt hp
  refine ⟨n+a*p,b*p-a*p,by omega,fun i hi => ?_⟩
  have z := (pair (i-(n+a*p))).1
  rwa [show n+b*p+(i-(n+a*p)) = i+(b*p-a*p) by omega,show n+a*p+(i-(n+a*p)) = i by omega] at z

variable {d : Nat → Column}

private theorem nonperiodic (hd : Recurrence d) (h0 : d 0 0 = true) (clocks : PrefixClocks d)
    (s : Nat) : ¬Periodic (fun i => d i s) := by
  let x (j : Int) := if j < 0 then false else d j.toNat s
  have black (t : Nat) : d 0 t = true := by
    induction t with
    | zero => exact h0
    | succ t ih => exact (hd.1 t).trans ih
  have edge : PointsLeft x := ⟨black s,fun i hi => by simp [x,hi]⟩
  have shifted : Recurrence (fun i t => d i (s+t)) :=
    ⟨fun t => hd.1 _,fun t => hd.2.1 _,fun i t => hd.2.2 i _⟩
  have ev (t j : Nat) : evolve x t j = d j (s+t) := by
    have := Rule30ErrorEdge.agree_after (recurrence_of_evolve edge) shifted (m := j+1) (t := 0)
      (fun i _ => by simp [evolve,x,show ¬(i:Int) < 0 by omega]) t j (by omega)
    simpa using this
  rintro ⟨b,q,hq,H⟩
  refine recurrent_edge_no_periodic_tail edge (fun E => ?_) b q hq fun j hj => ?_
  · obtain ⟨p,hp,C⟩ := clocks E
    refine ⟨p,hp,fun j hj => ?_⟩
    by_cases neg : j < 0
    · rw [(evolve_left edge p).2 j neg,edge.2 j neg]
    · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le (Int.not_lt.mp neg)
      rw [ev,C k (by omega) s (by omega)]
      simp [x,neg]
  · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j by omega)
    simpa [x,show ¬(k:Int) < 0 by omega,show ¬(k:Int)+q < 0 by omega,
      show ((k:Int)+q).toNat = k+q by omega] using H k (by omega)

/-- For each start s, depth L, window width W and time horizon H, some stream has all its windows
equal to windows of the strip beyond depth L, with the order of cells reversed, moving two wheels
deeper per tick. -/
theorem transfer (hd : Recurrence d) (h0 : d 0 0 = true) (clocks : PrefixClocks d) (s L W H : Nat) :
    ∃ z : Stream, ∀ i ≥ W+2*H, ∃ j ≥ L, ∀ t ≤ H, ∀ k ≤ W, z.row t (i-k) = d (j+k+2*t) (s+t) := by
  obtain ⟨y,hy,locality⟩ := reverse_windows _ (nonperiodic hd h0 clocks s) L (W+2*H)
  have free (t : Nat) : ¬Periodic (evolR y t) := by
    induction t with
    | zero => exact hy
    | succ t ih => exact fun h => ih (backward (right_step _ _) h)
  refine ⟨⟨evolR y,right_step y,free⟩,fun i hi => ?_⟩
  obtain ⟨j,hj,start⟩ := locality i
  have run (t k : Nat) (h : k+2*t ≤ W+2*H) : evolR y t (i-k) = d (j+k+2*t) (s+t) := by
    induction t generalizing k with
    | zero => exact start k (by omega) (by omega)
    | succ t ih =>
      have h' := right_step y t (i-(k+2))
      rw [show i-(k+2)+2 = i-k by omega,show i-(k+2)+1 = i-(k+1) by omega] at h'
      rw [h',ih k (by omega),ih (k+1) (by omega),ih (k+2) (by omega),
        show j+(k+1)+2*t = j+k+2*t+1 by omega,show j+(k+2)+2*t = j+k+2*t+2 by omega,
        show j+k+2*(t+1) = j+k+2*t+2 by omega]
      exact (hd.2.2 (j+k+2*t) (s+t)).symm
  exact ⟨j,hj,fun t ht k hk => run t k (by omega)⟩

/-! ## Counting dry ticks -/

/-- A row is not dry exactly when it has resets of length 1 or 4 at every depth. -/
theorem not_dry_iff {r : Row} : ¬Dry r ↔ ∀ lo, ∃ j n, lo ≤ j ∧ n < 7 ∧ Reset r j n := by
  constructor
  · intro h lo
    apply Classical.byContradiction
    intro no
    refine h ⟨lo,fun i hi => ⟨?_,?_⟩⟩
    · rintro ⟨a,b,c⟩
      exact no ⟨i,1,hi,by decide,by decide,a,fun k hk => by rwa [show k = 0 by omega],c⟩
    · rintro ⟨a,b,c,e,f,g⟩
      refine no ⟨i,4,hi,by decide,by decide,a,fun k hk => ?_,g⟩
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl|rfl <;> assumption
  · rintro h ⟨lo,no⟩
    obtain ⟨j,n,hj,hn,mod,a,ones,c⟩ := h lo
    rcases (show n = 1 ∨ n = 4 by omega) with rfl|rfl
    · exact (no j hj).1 ⟨a,ones 0 (by decide),c⟩
    · exact (no j hj).2 ⟨a,ones 0 (by decide),ones 1 (by decide),ones 2 (by decide),
        ones 3 (by decide),c⟩

/-- All dry ticks among N are dry together on some stream. -/
private theorem transfer_dry (hd : Recurrence d) (h0 : d 0 0 = true) (clocks : PrefixClocks d)
    (s N : Nat) :
    ∃ z : Stream, ∀ t < N, Dry (fun i => d i (s+t)) → Dry (z.row t) := by
  obtain ⟨L,hL⟩ := bound (P := fun t a => Dry (fun i => d i (s+t)) →
      ∀ j n, a ≤ j → n < 7 → ¬Reset (fun i => d i (s+t)) j n) N (by
    intro t _
    by_cases e : Dry (fun i => d i (s+t))
    · have := mt not_dry_iff.mpr (not_not_intro e)
      simp only [Classical.not_forall,not_exists,not_and] at this
      exact this.imp fun a h _ j n => h j n
    · exact ⟨0,fun v => absurd v e⟩)
  obtain ⟨z,hz⟩ := transfer hd h0 clocks s L 5 N
  refine ⟨z,fun t ht dry => Classical.byContradiction fun wet => ?_⟩
  obtain ⟨a,ha,good⟩ := hL t ht
  obtain ⟨i,n,hi,hn,mod,left,ones,right⟩ := not_dry_iff.mp wet (5+2*N)
  obtain ⟨j,hj,u⟩ := hz (i+1+n) (by omega)
  have cell (k : Nat) (hk : k ≤ n+1) : d (j+2*t+k) (s+t) = z.row t (i+1+n-k) := by
    rw [u t (by omega) k (by omega),show j+k+2*t = j+2*t+k by omega]
  refine good dry (j+2*t) n (by omega) hn ⟨mod,(cell 0 (by omega)).trans right,fun k hk => ?_,?_⟩
  · change d (j+2*t+1+k) (s+t) = true
    rw [Nat.add_assoc,cell (1+k) (by omega),show i+1+n-(1+k) = i+1+(n-1-k) by omega]
    exact ones _ (by omega)
  · change d (j+2*t+1+n) (s+t) = false
    rw [Nat.add_assoc,cell (1+n) (by omega),show i+1+n-(1+n) = i by omega]
    exact left

private theorem countP_le_misses {x : Nat → Row} {s n : Nat} {p : Nat → Bool}
    (h : ∀ t < n, p t = true → Dry (x (s+t))) : (List.range n).countP p ≤ misses x s n := by
  classical
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [List.range_succ,List.countP_append,List.countP_singleton]
    refine Nat.add_le_add (ih fun t ht => h t (by omega)) ?_
    by_cases e : p n = true
    · simp [e,h n (by omega) e]
    · simp [e]

/-- Every bound on the dry dates of all streams holds on every pointed recurrent strip. -/
theorem transfer_bound (hd : Recurrence d) (h0 : d 0 0 = true) (clocks : PrefixClocks d)
    (s N q A : Nat) (right : ∀ z : Stream, q * misses z.row 0 N ≤ A) :
    q * misses (fun t i => d i t) s N ≤ A := by
  classical
  obtain ⟨z,hz⟩ := transfer_dry hd h0 clocks s N
  have eq (n : Nat) : misses (fun t i => d i t) s n =
      (List.range n).countP (fun t => decide (Dry (fun i => d i (s+t)))) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ,List.countP_append,List.countP_singleton,← ih]
      simp [misses]
  rw [eq]
  refine Nat.le_trans (Nat.mul_le_mul_left q (countP_le_misses fun t ht h => ?_)) (right z)
  rw [Nat.zero_add]
  exact hz t ht (of_decide_eq_true h)

/-- On every pointed recurrent strip, among any n consecutive ticks at most (2n+16)/7 have no
arbitrarily deep reset of length 1 or 4. There are no exceptional strips. -/
theorem west_count (hd : Recurrence d) (h0 : d 0 0 = true) (clocks : PrefixClocks d) (s n : Nat) :
    7 * misses (fun t i => d i t) s n ≤ 2*n+16 :=
  transfer_bound hd h0 clocks s n _ _ fun z => count_bound z 0 n

/-! ## One width for all periodic bands -/

/-- Whether the first b bits of v contain a complete `resetAt` factor of length 1 or 4 with its cut at
lo or beyond. -/
def shortReset (lo b v : Nat) : Bool :=
  (List.range b).any fun j => decide (lo ≤ j) &&
    (List.range 2).any fun m => decide (j+3*m+4 ≤ b) && resetAt v j m

private theorem shortReset_of_reset {r : Row} {lo b v j n : Nat} (hj : lo < j) (hn : n < 7)
    (hb : j+n+2 ≤ b) (bits : ∀ i < j+n+2, v.testBit i = r i) (h : Reset r j n) :
    shortReset lo b v = true := by
  obtain ⟨mod,left,ones,right⟩ := h
  obtain ⟨j,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
  obtain ⟨m,rfl⟩ : ∃ m, n = 3*m+1 := ⟨n/3,by omega⟩
  simp only [shortReset,resetAt,List.any_eq_true,List.all_eq_true,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq,Bool.not_eq_true']
  refine ⟨j,by omega,by omega,m,by omega,by omega,⟨(bits _ (by omega)).trans left,?_⟩,fun k hk => ?_⟩
  · rw [bits _ (by omega),show j+3*m+3 = j+1+1+(3*m+1) by omega]; exact right
  · rw [bits _ (by omega),show j+2+k = j+1+1+k by omega]; exact ones k hk

/-- Every bound on the dry dates of all streams gives one width b for all periodic odd bands: the same
bound limits the phases, among N consecutive ones, without a short reset between lo and b. -/
theorem uniform_count_of (N lo q A : Nat) (right : ∀ z : Stream, q * misses z.row 0 N ≤ A) :
    ∃ b, ∀ w v p, b ≤ w → OddBand w v → 0 < p → bandAt w v p = v →
      q * (List.range N).countP (fun t => !shortReset lo b (bandAt w v t)) ≤ A := by
  refine Rule30ResetCompactness.uniform_of_strips (Good := fun b w v =>
    q * (List.range N).countP (fun t => !shortReset lo b (bandAt w v t)) ≤ A) fun d hd h0 clocks => ?_
  obtain ⟨z,hz⟩ := transfer_dry hd h0 clocks 0 N
  obtain ⟨b,hb⟩ := bound (P := fun t b => ¬Dry (fun i => d i t) →
      ∃ j n, lo < j ∧ n < 7 ∧ j+n+2 ≤ b ∧ Reset (fun i => d i t) j n) N (by
    intro t _
    by_cases e : Dry (fun i => d i t)
    · exact ⟨0,fun wet => absurd e wet⟩
    · obtain ⟨j,n,hj,hn,h⟩ := not_dry_iff.mp e (lo+1)
      exact ⟨j+n+2,fun _ => ⟨j,n,hj,hn,Nat.le_refl _,h⟩⟩)
  refine ⟨b,fun c w v hc _ agree =>
    Nat.le_trans (Nat.mul_le_mul_left q (countP_le_misses fun t ht miss => ?_)) (right z)⟩
  rw [Nat.zero_add]
  apply Classical.byContradiction
  intro wet
  obtain ⟨k,hk,H⟩ := hb t ht
  obtain ⟨j,n,hj,hn,fit,h⟩ := H fun dry => wet (hz t ht (by simpa using dry))
  rw [shortReset_of_reset hj hn (by omega) (fun i hi => agree t i (by omega)) h] at miss
  contradiction

/-- For all N and lo there is a width b such that in every periodic odd band of width at least b,
among any N consecutive phases, at most (2N+16)/7 have no short reset between lo and b. -/
theorem uniform_count (N lo : Nat) :
    ∃ b, ∀ w v p, b ≤ w → OddBand w v → 0 < p → bandAt w v p = v →
      7 * (List.range N).countP (fun t => !shortReset lo b (bandAt w v t)) ≤ 2*N+16 :=
  uniform_count_of N lo _ _ fun z => count_bound z 0 N

/-- The count on actual rows. For all N and lo there is a width b that serves every configuration with
a leftmost black cell: among any N consecutive rows from tick 2^b on, at most (2N+16)/7 have no short
reset between lo and b cells from the left edge. -/
theorem row_count (N lo : Nat) :
    ∃ b, ∀ (x : Int → Bool) (a : Int), x a = true → (∀ p, p < a → x p = false) → ∀ s, 2^b ≤ s →
      7 * (List.range N).countP (fun t => !shortReset lo b (bandK (evol x (s+t)) (a-(s+t : Nat)) b)) ≤
        2*N+16 := by
  obtain ⟨b,H⟩ := uniform_count N lo
  refine ⟨b,fun x a black white s hs => ?_⟩
  rcases Nat.eq_zero_or_pos b with rfl|pos
  · simpa [shortReset] using H 1 1 1 (by omega) ⟨by decide,by decide⟩ (by decide) (by decide)
  let v := bandK (evol x s) (a-s) b
  have hv : v = bandAt b (bandK x a b) s := bandK_evol white b s
  obtain ⟨p,hp,cyc⟩ := on_cycle b (bandK x a b) (bandK_lt _ _ b) s hs
  have odd : OddBand b v := by
    refine ⟨bandK_lt _ _ b,?_⟩
    rw [testBit_bandK]
    simpa [pos] using Rule30FiniteConfigs.evol_left_edge black white s
  have rows (t : Nat) : bandK (evol x (s+t)) (a-(s+t : Nat)) b = bandAt b v t := by
    rw [bandK_evol white b (s+t),rowAt_add,hv]
  simp only [rows]
  exact H b v p (Nat.le_refl b) odd hp (by rw [hv]; exact cyc)

end Ruliology.CellularAutomata.Rule30WestResetDensity
