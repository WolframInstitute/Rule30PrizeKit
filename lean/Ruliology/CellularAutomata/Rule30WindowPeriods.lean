module
public import Ruliology.CellularAutomata.Rule30DrivenClockWindow

/-!
# Consecutive windows of a Rule 30 column that reject every short period

Record a column together with its OR with the next column east (`observation`). This module bounds
how long the record can repeat itself, and where it must refuse every short period at once.

A block of n readings starting at s that also starts at an earlier date falls D short of the
light-cone bound: n + D ≤ s + d once s ≥ `deficitAge D`, for every earlier date (`repeat_deficit`).
Here the columns west of the recorded one follow Rule 30, anything may drive them from the east, and
the leftmost black cell starts d cells away.

A window has period p when any two of its readings p apart agree (`Fits`). For every date a, every
Q ≥ 2 and every L ≥ 1 there is a start s with a ≤ s ≤ 2a + L + d such that the L windows of width
2Q − 2 + L starting at s, …, s + L − 1 each refuse all periods 1, …, Q (`run`). At a = 0, Q = 3 and
L = 1 the single seed allows neither a shorter window nor an earlier deadline (`run_sharp`). From
a + L ≥ 265441 on the start comes 87834 ticks earlier, and later any fixed number of ticks
(`run_late`), or 14⌊log₂(a + L − 1)⌋ ticks up to a constant in Q (`run_log`). If the column itself
keeps some period r, the next column read only at its white dates suffices (`eastern_run`,
`eastern_run_log`).

The combinatorial step holds for any sequence and any set of periods with p + q − gcd(p, q) ≤ M for
distinct members (`moving_periods`). Whichever period each of L consecutive windows accepts, one
accepted period propagates to the end by the Fine–Wilf theorem (`fine_wilf`).
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WindowPeriods
set_option autoImplicit false

section
variable {α : Type}

/-- The window of width w starting at s has period p. -/
def Fits (x : Nat → α) (s w p : Nat) : Prop := ∀ i, s ≤ i → i+p < s+w → x i=x (i+p)

private theorem along {x : Nat → α} {s w p : Nat} (fit : Fits x s w p) (k i : Nat) (lo : s ≤ i)
    (hi : i+p*k < s+w) : x i=x (i+p*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc] at hi ⊢
    exact (ih (by omega)).trans (fit (i+p*k) (by omega) (by omega))

/-- Fine and Wilf (1965). If a window of width at least p + q − gcd(p, q) has periods p and q, its
readings depend only on the date modulo gcd(p, q). -/
theorem fine_wilf {x : Nat → α} {s w p q : Nat} (hp : 0 < p) (hq : 0 < q)
    (long : p+q ≤ w+Nat.gcd p q) (fp : Fits x s w p) (fq : Fits x s w q) {i j : Nat}
    (i1 : s ≤ i) (i2 : i < s+w) (j1 : s ≤ j) (j2 : j < s+w)
    (same : i % Nat.gcd p q=j % Nat.gcd p q) : x i=x j := by
  rcases Nat.lt_trichotomy p q with lt | rfl | gt
  · have eq : Nat.gcd p (q-p)=Nat.gcd p q := Nat.gcd_sub_self_right (Nat.le_of_lt lt)
    have small : Nat.gcd p q ≤ q-p := eq ▸ Nat.gcd_le_right _ (by omega)
    have down (t : Nat) (t1 : s ≤ t) (t2 : t < s+w) :
        ∃ v, s ≤ v ∧ v < s+(w-p) ∧ v % Nat.gcd p q=t % Nat.gcd p q ∧ x v=x t := by
      by_cases near : t < s+(w-p)
      · exact ⟨t,t1,near,rfl,rfl⟩
      · obtain ⟨c,hc⟩ := Nat.gcd_dvd_left p q
        have e := fp (t-p) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at e
        have m := Nat.sub_mul_mod (x:=t) (k:=c) (n:=Nat.gcd p q) (by rw [←hc]; omega)
        rw [←hc] at m
        exact ⟨t-p,by omega,by omega,m,e⟩
    obtain ⟨u,u1,u2,u3,u4⟩ := down i i1 i2
    obtain ⟨v,v1,v2,v3,v4⟩ := down j j1 j2
    refine u4.symm.trans (Eq.trans ?_ v4)
    refine fine_wilf hp (Nat.sub_pos_of_lt lt) (by omega) (fun t l r => fp t l (by omega))
      (fun t l r => ?_) u1 u2 v1 v2 (by rw [eq,u3,v3,same])
    have e := fp (t+(q-p)) (by omega) (by omega)
    rw [show t+(q-p)+p=t+q by omega] at e
    exact (fq t l (by omega)).trans e.symm
  · rw [Nat.gcd_self] at same
    have step (i j : Nat) (le : i ≤ j) (i1 : s ≤ i) (j2 : j < s+w) (same : i % p=j % p) :
        x i=x j := by
      have e := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq same.symm))
      have := along fp ((j-i)/p) i i1 (by omega)
      rwa [e,Nat.add_sub_of_le le] at this
    rcases Nat.le_total i j with le | le
    · exact step i j le i1 j2 same
    · exact (step j i le j1 i2 same.symm).symm
  · rw [Nat.gcd_comm] at long same
    exact fine_wilf hq hp (by omega) fq fp i1 i2 j1 j2 same
termination_by 2*p+q

/-- Let every period in P fail somewhere in [a+L−1, B], and let p + q ≤ M + gcd(p, q) for distinct
members of P. Then L consecutive windows of width M+L, each clipped at B and the first starting at
s ≥ a with s+L+M ≤ B+1, refuse every period in P. -/
theorem moving_periods {x : Nat → α} {P : Nat → Prop} {a L M B : Nat} (len : 0 < L)
    (room : a+L+M ≤ B+1) (cap : ∀ p, P p → 0 < p ∧ p ≤ M)
    (overlap : ∀ p q, P p → P q → p ≠ q → p+q ≤ M+Nat.gcd p q)
    (bad : ∀ p, P p → ∃ i, a+L-1 ≤ i ∧ i+p ≤ B ∧ x i ≠ x (i+p)) :
    ∃ s, a ≤ s ∧ s+L+M ≤ B+1 ∧
      ∀ j, s ≤ j → j < s+L → ∀ p, P p → ¬Fits x j (min (M+L) (B+1-j)) p := by
  apply Classical.byContradiction
  intro no
  have find (s : Nat) (u : a ≤ s) (v : s+L+M ≤ B+1) :
      ∃ j p, s ≤ j ∧ j < s+L ∧ P p ∧ Fits x j (min (M+L) (B+1-j)) p := by
    apply Classical.byContradiction
    intro miss
    exact no ⟨s,u,v,fun j l r p hp fit => miss ⟨j,p,l,r,hp,fit⟩⟩
  obtain ⟨j,p,hj,ju,hp,f⟩ := find a (Nat.le_refl a) room
  have pp := cap p hp
  have extend (i : Nat) (lo : j ≤ i) (hi : i+p ≤ B) : x i=x (i+p) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases e : i+p < j+(M+L)
      · exact f i lo (by omega)
      obtain ⟨k,q,k1,k2,hq,r⟩ := find (i+p+1-(M+L)) (by omega) (by omega)
      by_cases same : p=q
      · subst same
        exact r i (by omega) (by omega)
      have qq := cap q hq
      have back := r (i+p-q) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at back
      refine Eq.trans (fine_wilf (s:=k) (w:=i+p-k) pp.1 qq.1
        (by have := overlap p q hp hq same; omega) (fun t l u => ih t (by omega) (by omega) (by omega))
        (fun t l u => r t l (by omega)) (by omega) (by omega) (by omega) (by omega) ?_) back
      obtain ⟨c,hc⟩ := Nat.gcd_dvd_left p q
      obtain ⟨d,hd⟩ := Nat.gcd_dvd_right p q
      calc i % Nat.gcd p q=(i+Nat.gcd p q*c) % Nat.gcd p q := (Nat.add_mul_mod_self_left _ _ _).symm
        _ = (i+p) % Nat.gcd p q := by rw [←hc]
        _ = (i+p-Nat.gcd p q*d) % Nat.gcd p q := (Nat.sub_mul_mod (by omega)).symm
        _ = _ := by rw [←hd]
  obtain ⟨i,lo,hi,ne⟩ := bad p hp
  exact ne (extend i (by omega) hi)

/-- Shorter windows can fail. For every Q ≥ 2 and L ≥ 1 some binary sequence breaks each period up to
Q inside [L−1, L+2Q−2], yet any L consecutive windows of width 2Q−3+L include one with such a
period. -/
theorem moving_periods_sharp {Q L : Nat} (pos : 2 ≤ Q) (len : 0 < L) :
    ∃ x : Nat → Bool,
      (∀ p, 0 < p → p ≤ Q → ∃ i, L-1 ≤ i ∧ i+p ≤ L+2*Q-2 ∧ x i ≠ x (i+p)) ∧
      ∀ s, ∃ j p, s ≤ j ∧ j < s+L ∧ 0 < p ∧ p ≤ Q ∧ Fits x j (2*Q-3+L) p := by
  let c := L+Q-1
  let x := fun t => if t < c then decide ((c-t) % Q=0) else decide ((t-c) % (Q-1)=0)
  have white (t : Nat) (lo : c-Q < t) (hi : t < c+Q-1) (ne : t ≠ c) : x t=false := by
    unfold x
    split <;> rw [Nat.mod_eq_of_lt (by omega)] <;> exact decide_eq_false (by omega)
  refine ⟨x,fun p g u => ?_,fun s => ?_⟩
  · by_cases e : p=Q
    · refine ⟨c-1,by omega,by omega,?_⟩
      rw [white _ (by omega) (by omega) (by omega)]
      simp [x,show ¬c-1+p < c by omega,show c-1+p-c=Q-1 by omega]
    · refine ⟨c-Q,by omega,by omega,?_⟩
      rw [white (c-Q+p) (by omega) (by omega) (by omega)]
      simp [x,show c-Q < c by omega,show c-(c-Q)=Q by omega]
  by_cases early : s ≤ 1
  · refine ⟨s,Q,by omega,by omega,by omega,by omega,fun i hi hu => ?_⟩
    by_cases e : i+Q < c
    · simp [x,e,show i < c by omega,show c-i=c-(i+Q)+Q by omega,Nat.add_mod_right]
    by_cases h : i+Q=c
    · simp [x,h,show i < c by omega,show c-i=Q by omega]
    rw [white i (by omega) (by omega) (by omega),white (i+Q) (by omega) (by omega) (by omega)]
  · refine ⟨s+L-1,Q-1,by omega,by omega,by omega,by omega,fun i hi hu => ?_⟩
    by_cases e : i < c
    · rw [white i (by omega) (by omega) (by omega),
          white (i+(Q-1)) (by omega) (by omega) (by omega)]
    simp [x,e,show ¬i+(Q-1) < c by omega,show i+(Q-1)-c=i-c+(Q-1) by omega,Nat.add_mod_right]

/-- Periods 1, …, Q of a coarser record: `read k` holds everything x shows during cycle k of length r
from date T, as far as date W. -/
private theorem cycle_run {β : Type} {x : Nat → α} {read : Nat → β} {T r a Q L W : Nat}
    (hr : 0 < r) (pos : 2 ≤ Q) (len : 0 < L) (room : T+r*(a+L+2*Q-3) ≤ W)
    (faithful : ∀ k p j, j < r → T+r*(a+L-1) ≤ T+r*k+j → T+r*k+j+r*p ≤ W →
      read k=read (k+p) → x (T+r*k+j)=x (T+r*k+j+r*p))
    (bad : ∀ p, 0 < p → p ≤ Q → ∃ t, T+r*(a+L-1) ≤ t ∧ t+r*p ≤ W ∧ x t ≠ x (t+r*p)) :
    ∃ s, a ≤ s ∧ T+r*(s+L+2*Q-3) ≤ W ∧
      ∀ j, s ≤ j → j < s+L → ∀ p, 0 < p → p ≤ Q → ¬Fits read j (2*Q-2+L) p := by
  have fit (n : Nat) (h : T+r*n ≤ W) : n ≤ (W-T)/r :=
    (Nat.le_div_iff_mul_le hr).2 (by rw [Nat.mul_comm]; omega)
  obtain ⟨s,s1,s2,s3⟩ := moving_periods (x:=read) (P:=fun p => 0 < p ∧ p ≤ Q) (a:=a) (L:=L)
    (M:=2*Q-2) (B:=(W-T)/r) len (by have := fit _ room; omega) (fun p hp => by omega)
    (fun p q hp hq ne => by have := Nat.gcd_pos_of_pos_left q hp.1; omega) (fun p hp => by
      obtain ⟨t,t1,t2,ne⟩ := bad p hp.1 hp.2
      have cut : T+r*((t-T)/r)+(t-T) % r=t := by have := Nat.div_add_mod (t-T) r; omega
      refine ⟨(t-T)/r,?_,fit _ (by rw [Nat.mul_add]; omega),fun e => ne ?_⟩
      · exact (Nat.le_div_iff_mul_le hr).2 (by rw [Nat.mul_comm]; omega)
      · have := faithful ((t-T)/r) p ((t-T) % r) (Nat.mod_lt _ hr) (by omega) (by omega) e
        rwa [cut] at this)
  refine ⟨s,s1,?_,fun j l u p p1 p2 ok => s3 j l u p ⟨p1,p2⟩ fun i i1 i2 => ok i i1 (by omega)⟩
  have := Nat.mul_le_mul_left r (show s+L+2*Q-3 ≤ (W-T)/r by omega)
  have := Nat.mul_div_le (W-T) r
  have := Nat.mul_le_mul_left r (show 0 ≤ a+L+2*Q-3 by omega)
  omega
end

section
open Rule30AgedLeftDiagonals Rule30ClockReach
open Rule30EdgeLocation (Cycles locate)
open Rule30DrivenWindow (moving movingWest)
open Rule30DrivenWindow.Carpet (History Window)
open Rule30DrivenLogWindow (LeftmostAt shift_pair shift_to_edge)
open Rule30DrivenClockWindow (free_wheels leftmost_masked_margin_log_fourteen)

/-- The centre of a history and its OR with the cell to the east. -/
def observation (h : History) (t : Nat) : Bool × Bool := (h t 0, h t 0 || h t 1)

/-- Late rows have a black cell within 4B+3 of diagonal depth n, where B = 2^(4+n). -/
private theorem black_near {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0 = true)
    (n a : Nat) (old : onset (2^(4+n))+(4*2^(4+n)+1)*2^(4+n)+2*2^(4+n)+1 ≤ a) :
    ∃ j, depth n+2 ≤ j ∧ j ≤ depth n+4*2^(4+n)+3 ∧ b j a=true := by
  apply Classical.byContradiction
  intro no
  refine forbidden_row law root (by unfold depth; omega) (Nat.two_pow_pos _)
    (boundary_pair law root n) old (Nat.le_refl _) (Nat.le_refl (depth n))
    (fun i l r => by omega) (fun i l r => ?_)
  cases c : b i a with
  | false => rfl
  | true => exact absurd ⟨i,l,r,c⟩ no

private theorem observed_centre {h : History} {u s n : Nat} (us : u < s)
    (same : ∀ k < n, observation h (u+k)=observation h (s+k)) :
    Window h 0 u (s+n) (s-u) := fun t l r => by
  have e := congrArg Prod.fst (same (t-u) (by omega))
  rw [show u+(t-u)=t by omega,show s+(t-u)=t+(s-u) by omega] at e
  exact e.symm

private theorem observed_mask {h : History} {u s n : Nat} (us : u < s)
    (same : ∀ k < n, observation h (u+k)=observation h (s+k)) :
    ∀ t, u ≤ t → t+(s-u) < s+n → (h (t+(s-u)) 0 || h (t+(s-u)) 1)=(h t 0 || h t 1) :=
  fun t l r => by
    have e := congrArg Prod.snd (same (t-u) (by omega))
    rw [show u+(t-u)=t by omega,show s+(t-u)=t+(s-u) by omega] at e
    exact e.symm

/-- A repeat that is too long copies the later row, read from its left edge, onto the earlier one. -/
private theorem copied {h : History} (west : Rule30DrivenWindow.Carpet.West h) {d : Nat}
    (edge : LeftmostAt h 0 (-(d:Int))) {u s n : Nat} (us : u < s)
    (same : ∀ k < n, observation h (u+k)=observation h (s+k)) :
    ∃ x : History, Rule30DrivenWest.West x ∧
      ∀ j ≤ s, s+d < n+j → x s j=x u ((j:Int)-(s-u:Nat)) := by
  obtain ⟨f,fw,fs,east,mid⟩ := shift_to_edge west edge (observed_centre us same) (observed_mask us same)
  refine ⟨moving f,movingWest fw fs,fun j js long => ?_⟩
  have e := (shift_pair fw mid east (s-j)).1 u (Nat.le_refl u) (by omega)
  unfold moving
  rw [show u+(s-u)=s by omega] at e
  rw [show (j:Int)-s=-((s-j:Nat):Int) by omega,
    show (j:Int)-(s-u:Nat)-u=-((s-j:Nat):Int) by omega]
  exact e

/-- The settled front of rung m, for every earlier date u: the last 2B cells of its prefix cannot
stand at the same sites in rows u and s (`Rule30EdgeLocation.locate`), where B = 2^(4+m). -/
private theorem front_deficit {h : History} (west : Rule30DrivenWindow.Carpet.West h) {d : Nat}
    (edge : LeftmostAt h 0 (-(d:Int))) (m : Nat) {u s n : Nat}
    (old : onset (2^(4+m))+depth m ≤ s) (us : u < s)
    (same : ∀ k < n, observation h (u+k)=observation h (s+k)) :
    n+depth m+1 ≤ s+d+2*2^(4+m) := by
  obtain ⟨x,hx,copy⟩ := copied west edge us same
  apply Nat.le_of_not_gt
  intro long
  have pos := Nat.two_pow_pos (4+m)
  have row {S t : Nat} {b : Nat → Nat → Bool} (free : ∀ t i, i ≤ S+1 → b i t=x (S+t) i)
      (i : Int) (hi : i ≤ (S:Int)+1) : view b t 0 i=x (S+t) i := by
    unfold view
    split
    · next neg => exact (hx.dark _ i neg).symm
    · rw [Nat.add_zero,free _ _ (by omega),Int.toNat_of_nonneg (by omega)]
  obtain ⟨f,fl,fr,ff⟩ := free_wheels hx (depth m)
  obtain ⟨g,gl,gr,gf⟩ := free_wheels hx (depth m-(s-u))
  have deep : 1 ≤ depth m := by unfold depth; omega
  have later {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0=true) {k T : Nat}
      (hk : k ≤ depth m) (old : onset (2^(4+m)) ≤ T) : Pair b k T (2^(4+m)) :=
    ⟨period_mono (boundary law root m _ (by omega)) old,period_mono (boundary law root m _ hk) old⟩
  have low : Cycles (view g (u-(depth m-(s-u)))) ((depth m:Int)-(s-u:Nat)) (2^(4+m)) := by
    by_cases near : s-u < depth m
    · have := atFrame (later gl gr (k:=depth m-(s-u)) (T:=u-(depth m-(s-u))) (by omega) (by omega))
        (by omega)
      rwa [show ((depth m-(s-u):Nat):Int)=(depth m:Int)-(s-u:Nat) by omega] at this
    · have dark (t : Nat) (i : Int) (hi : i < 0) : view g (u-(depth m-(s-u))) t i=false :=
        ite_eq_left hi
      intro t
      by_cases zero : (depth m:Int)-(s-u:Nat)=0
      · have white (t : Nat) : view g (u-(depth m-(s-u))) t 0=true :=
          (Rule30ForcingSets.wheel_zero_const gl gr _ :)
        rw [zero,white,white,dark _ _ (by decide),dark _ _ (by decide)]
        exact ⟨rfl,rfl⟩
      · rw [dark _ _ (by omega),dark _ _ (by omega),dark _ _ (by omega),dark _ _ (by omega)]
        exact ⟨rfl,rfl⟩
  have := locate (view_law fl (s-depth m)) (view_law gl _) (view_edge fl fr _) (view_edge gl gr _)
    (by omega) pos (atFrame (later fl fr (Nat.le_refl _) (by omega)) (by omega)) low fun i hi => by
      rw [row ff _ (by omega),row gf _ (by omega),Nat.add_sub_of_le (by omega),
        Nat.add_sub_of_le (by omega)]
      by_cases neg : depth m < i
      · rw [hx.dark _ _ (by omega),hx.dark _ _ (by omega)]
      · rw [show (depth m:Int)-i=(depth m-i:Nat) by omega,
          show (depth m:Int)-(s-u:Nat)-i=(depth m-i:Nat)-(s-u:Nat) by omega]
        exact copy _ (by omega) (by omega)
  omega

/-- A lag above `reach D` meets a black cell at depth D or more. -/
def reach (D : Nat) : Nat := depth ((D-87799)/28)+4*2^(4+(D-87799)/28)+3

/-- From this row on, every repeat of the observation falls D short of the light-cone bound. Date
265441 is enough for D ≤ 87835. -/
def deficitAge : Nat → Nat
  | 0 => 0
  | 1 => 2
  | D => if D ≤ 87835 then 265441 else reach D+2^(D+26*reach D+2*(reach D*4^reach D))

/-- If the leftmost black cell starts d cells west of column 0, a block of n readings that starts
at s ≥ `deficitAge D` and also at an earlier u has n+D ≤ s+d. The threshold serves every u. -/
theorem repeat_deficit {h : History} (west : Rule30DrivenWindow.Carpet.West h) {d : Nat}
    (edge : LeftmostAt h 0 (-(d:Int))) {D u s n : Nat} (old : deficitAge D ≤ s) (us : u < s)
    (same : ∀ k < n, observation h (u+k)=observation h (s+k)) : n+D ≤ s+d := by
  obtain ⟨x,hx,copy⟩ := copied west edge us same
  -- a black cell of the later row at depth j < s-u, where the earlier row is still white
  have black (j : Nat) (lag : j < s-u) (b : x s j=true) : n+j ≤ s+d := by
    apply Nat.le_of_not_gt
    intro long
    rw [copy j (by omega) long,hx.dark u _ (by omega)] at b
    contradiction
  match D, old with
  | 0, _ => exact black 0 (by omega) (hx.edge s)
  | 1, old =>
    change 2 ≤ s at old
    have second (t : Nat) (ht : 0 < t) : x t 1=true := by
      obtain ⟨t,rfl⟩ : ∃ v, t=v+1 := ⟨t-1,by omega⟩
      have e := hx.step t 1 (by omega)
      rw [hx.dark t (1-2) (by decide),show (1:Int)-1=0 by decide,hx.edge] at e
      exact e
    by_cases one : s-u=1
    · -- the third cell from the edge is white, and the earlier row is black there
      apply Nat.le_of_not_gt
      intro long
      have e := copy 2 (by omega) (by omega)
      obtain ⟨v,rfl⟩ : ∃ v, s=v+1 := ⟨s-1,by omega⟩
      obtain rfl : v=u := by omega
      have w := hx.step v 2 (by omega)
      rw [show ((2:Nat):Int)-(v+1-v:Nat)=1 by omega,second v (by omega)] at e
      rw [show (2:Int)-2=0 by decide,show (2:Int)-1=1 by decide,hx.edge,second v (by omega)] at w
      have := e.symm.trans w
      simp [Rule30Jen.rule] at this
    · exact black 1 (by omega) (second s (by omega))
  | D+2, old =>
    change (if D+2 ≤ 87835 then 265441 else
      reach (D+2)+2^(D+2+26*reach (D+2)+2*(reach (D+2)*4^reach (D+2)))) ≤ s at old
    split at old
    · have := front_deficit west edge 0 old us same
      change n+87866+1 ≤ s+d+2*16 at this
      omega
    have deep : D+2 ≤ depth ((D+2-87799)/28) := by unfold depth; omega
    have wide : 4*2^(4+(D+2-87799)/28)+87869 ≤ reach (D+2) := by unfold reach depth; omega
    by_cases lag : s-u ≤ reach (D+2)
    · -- a lag at most `reach D` falls under the logarithmic bound
      have large : 2^(D+2+26*reach (D+2)+2*(reach (D+2)*4^reach (D+2))) ≤ u := by omega
      have grow := Nat.mul_le_mul lag (Nat.pow_le_pow_right (by decide : 0 < 4) lag)
      have age := (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) large))).2 large
      have := leftmost_masked_margin_log_fourteen west edge (by omega)
        (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) large)
        (observed_centre us same) (observed_mask us same)
      omega
    · -- a longer lag leaves the earlier row white where the later one is black
      obtain ⟨f,law,root,free⟩ := free_wheels hx (reach (D+2))
      have room : onset (2^(4+(D+2-87799)/28))+(4*2^(4+(D+2-87799)/28)+1)*2^(4+(D+2-87799)/28)+
          2*2^(4+(D+2-87799)/28)+1 ≤ s-reach (D+2) := by
        refine Nat.le_trans ?_ (Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact old))
        refine Nat.le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
          (show reach (D+2)+reach (D+2) ≤ _ by omega))
        rw [Nat.pow_add 2 (reach (D+2))]
        have big : 4*2^(4+(D+2-87799)/28)+87869 ≤ 2^reach (D+2) :=
          Nat.le_trans wide (Nat.le_of_lt Nat.lt_two_pow_self)
        refine Nat.le_trans ?_ (Nat.mul_le_mul big big)
        generalize 2^(4+(D+2-87799)/28)=B
        have := Nat.mul_le_mul_left (4*B) (show B ≤ 4*B by omega)
        rw [Nat.add_mul,Nat.mul_add,Nat.add_mul (4*B)]
        unfold onset
        omega
      obtain ⟨j,j1,j2,bj⟩ := black_near law root _ _ room
      rw [free _ _ (by unfold reach; omega),Nat.add_sub_of_le (by omega)] at bj
      have := black j (by unfold reach at lag; omega) bj
      omega

variable {h : History} {d T r a Q L : Nat}

private theorem le_deficitAge : ∀ D, D ≤ deficitAge D
  | 0 | 1 => by decide
  | D+2 => by
    have := Nat.lt_two_pow_self (n:=D+2+26*reach (D+2)+2*(reach (D+2)*4^reach (D+2)))
    change D+2 ≤ if D+2 ≤ 87835 then 265441 else
      reach (D+2)+2^(D+2+26*reach (D+2)+2*(reach (D+2)*4^reach (D+2)))
    split <;> omega

/-- The next column at the white dates of cycle k of length r from T, and white at the other dates. -/
def eastern (h : History) (T r k : Nat) (j : Fin r) : Bool :=
  !h (T+r*k+j) 0 && h (T+r*k+j) 1

/-- `cycle_run` for a record that determines the observation, from a bound on each of its matches. -/
private theorem refuse {β : Type} {read : Nat → β} {W : Nat} (hr : 0 < r) (pos : 2 ≤ Q)
    (len : 0 < L) (room : T+r*(a+L+2*Q-3) ≤ W)
    (faithful : ∀ k p j, j < r → T+r*(a+L-1) ≤ T+r*k+j → T+r*k+j+r*p ≤ W →
      read k=read (k+p) → observation h (T+r*k+j)=observation h (T+r*k+j+r*p))
    (bound : ∀ p, 0 < p → p ≤ Q → ∀ n, (∀ k < n, observation h (T+r*(a+L-1)+k)=
      observation h (T+r*(a+L-1)+r*p+k)) → n+(T+r*(a+L-1)+r*p) ≤ W) :
    ∃ s, a ≤ s ∧ T+r*(s+L+2*Q-3) ≤ W ∧ ∀ j, s ≤ j → j < s+L → ∀ p, 0 < p → p ≤ Q →
      ¬Fits read j (2*Q-2+L) p :=
  cycle_run hr pos len room faithful fun p p1 p2 => by
    apply Classical.byContradiction
    intro no
    have := bound p p1 p2 (W+1-(T+r*(a+L-1)+r*p)) fun k hk => Classical.byContradiction fun ne =>
      no ⟨T+r*(a+L-1)+k,by omega,by omega,by
        rwa [show T+r*(a+L-1)+k+r*p=T+r*(a+L-1)+r*p+k by omega]⟩
    omega

/-- The observation is its own record, in cycles of one tick from date 0. -/
private theorem itself {W : Nat} (k p j : Nat) (hj : j < 1) (_ : 0+1*(a+L-1) ≤ 0+1*k+j)
    (_ : 0+1*k+j+1*p ≤ W) (e : observation h k=observation h (k+p)) :
    observation h (0+1*k+j)=observation h (0+1*k+j+1*p) := by
  obtain rfl : j=0 := by omega
  simpa using e

/-- While column 0 has period r, the eastern readings determine the observation. -/
private theorem from_east {W : Nat}
    (centre : ∀ t, T+r*(a+L-1) ≤ t → t+r ≤ W → h (t+r) 0=h t 0) (k p j : Nat) (hj : j < r)
    (lo : T+r*(a+L-1) ≤ T+r*k+j) (hi : T+r*k+j+r*p ≤ W)
    (e : eastern h T r k=eastern h T r (k+p)) :
    observation h (T+r*k+j)=observation h (T+r*k+j+r*p) := by
  have same (p : Nat) (hi : T+r*k+j+r*p ≤ W) : h (T+r*k+j+r*p) 0=h (T+r*k+j) 0 := by
    induction p with
    | zero => rfl
    | succ p ih =>
      rw [Nat.mul_succ,←Nat.add_assoc] at hi ⊢
      exact (centre _ (by omega) hi).trans (ih (by omega))
  have e := congrFun e ⟨j,hj⟩
  unfold eastern at e
  rw [Nat.mul_add,show T+(r*k+r*p)+j=T+r*k+j+r*p by omega,same p hi] at e
  unfold observation
  rw [same p hi]
  revert e
  cases h (T+r*k+j) 0 <;> simp

/-- From every date a there is a start s ≤ 2a+L+d of L consecutive windows of width 2Q−2+L, each of
which refuses all periods 1, …, Q. -/
theorem run (west : Rule30DrivenWindow.Carpet.West h) (edge : LeftmostAt h 0 (-(d:Int)))
    (pos : 2 ≤ Q) (len : 0 < L) :
    ∃ s, a ≤ s ∧ s ≤ 2*a+L+d ∧ ∀ j, s ≤ j → j < s+L → ∀ p, 0 < p → p ≤ Q →
      ¬Fits (observation h) j (2*Q-2+L) p := by
  obtain ⟨s,s1,s2,s3⟩ := refuse (h:=h) (T:=0) (a:=a) (W:=2*a+2*L+2*Q+d-3) (by decide) pos len
    (by omega) itself fun p p1 p2 n same => by
      by_cases first : a+L=1 ∧ p=1
      · have := repeat_deficit west edge (D:=0) (Nat.zero_le _) (by omega) same
        omega
      · have := repeat_deficit west edge (D:=1) (show 2 ≤ _ by omega) (by omega) same
        omega
  exact ⟨s,s1,by omega,s3⟩

/-- Past `deficitAge D` the run starts D−1 ticks earlier, for every Q and L at once. -/
theorem run_late (west : Rule30DrivenWindow.Carpet.West h) (edge : LeftmostAt h 0 (-(d:Int)))
    {D : Nat} (late : deficitAge D ≤ a+L) (pos : 2 ≤ Q) (len : 0 < L) :
    ∃ s, a ≤ s ∧ s+D ≤ 2*a+L+d+1 ∧ ∀ j, s ≤ j → j < s+L → ∀ p, 0 < p → p ≤ Q →
      ¬Fits (observation h) j (2*Q-2+L) p := by
  have := le_deficitAge D
  obtain ⟨s,s1,s2,s3⟩ := refuse (h:=h) (T:=0) (a:=a) (W:=2*a+2*L+2*Q+d-2-D) (by decide) pos len
    (by omega) itself fun p p1 p2 n same => by
      have := repeat_deficit west edge (D:=D) (by omega) (by omega) same
      omega
  exact ⟨s,s1,by omega,s3⟩

private theorem log_deficit (west : Rule30DrivenWindow.Carpet.West h) (edge : LeftmostAt h 0 (-(d:Int)))
    {m u p n : Nat} (large : 2^(2*m+18) ≤ u) (hp : 0 < p) (pm : p ≤ m)
    (same : ∀ k < n, observation h (u+k)=observation h (u+p+k)) :
    n+(u+p)+14*u.log2+87558 ≤ 2*u+28*m+2*(m*4^m)+d := by
  have grow := Nat.mul_le_mul pm (Nat.pow_le_pow_right (by decide : 0 < 4) pm)
  have := leftmost_masked_margin_log_fourteen west edge (p:=u+p-u) (b:=u+p+n) (by omega)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) large)
    (observed_centre (by omega) same) (observed_mask (by omega) same)
  rw [Nat.add_sub_cancel_left] at this
  omega

private theorem log_room {m u : Nat} (hm : 0 < m) (large : 2^(2*m+18) ≤ u) :
    14*u.log2+87558 ≤ u := by
  have pos : u ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) large)
  have l := (Nat.le_log2 pos).2 large
  have grow (k : Nat) : 14*(k+20)+87558 ≤ 2^(k+20) := by
    induction k with
    | zero => decide
    | succ k ih => rw [show k+1+20=k+20+1 by omega,Nat.pow_succ]; omega
  have := grow (u.log2-20)
  rw [Nat.sub_add_cancel (by omega)] at this
  exact Nat.le_trans this (Nat.log2_self_le pos)

/-- The same run starts 14⌊log₂(a+L−1)⌋ ticks earlier, up to a constant in Q. -/
theorem run_log (west : Rule30DrivenWindow.Carpet.West h) (edge : LeftmostAt h 0 (-(d:Int)))
    (pos : 2 ≤ Q) (len : 0 < L) (large : 2^(2*Q+18) ≤ a+L-1) :
    ∃ s, a ≤ s ∧ s+14*(a+L-1).log2+87558 ≤ 2*a+L+26*Q+2*(Q*4^Q)+d+1 ∧
      ∀ j, s ≤ j → j < s+L → ∀ p, 0 < p → p ≤ Q →
      ¬Fits (observation h) j (2*Q-2+L) p := by
  have := log_room (by omega) large
  obtain ⟨s,s1,s2,s3⟩ := refuse (h:=h) (T:=0) (a:=a)
    (W:=2*(a+L-1)+28*Q+2*(Q*4^Q)+d-(14*(a+L-1).log2+87558)) (by decide) pos len (by omega) itself
    fun p p1 p2 n same => by
      simp only [Nat.zero_add,Nat.one_mul] at same ⊢
      have := log_deficit west edge large p1 p2 same
      omega
  exact ⟨s,s1,by omega,s3⟩

/-- A shorter window, or an earlier deadline, is false for the single seed. Take a = 0, Q = 3 and
L = 1. Then `run` allows the starts 0 and 1 and width 5. The window at 0 has period 3, and so do
both windows of width 4. -/
theorem run_sharp :
    Fits (observation Rule30Jen.cell) 0 5 3 ∧
      ∀ s ≤ 1, Fits (observation Rule30Jen.cell) s 4 3 := by
  have check : ∀ i < 2, observation Rule30Jen.cell i=observation Rule30Jen.cell (i+3) := by
    decide +kernel
  exact ⟨fun i _ hi => check i (by omega),fun s hs i _ hi => check i (by omega)⟩

/-- If column 0 keeps period r on the dates shown, the next column at its white dates suffices. The
last of the L starts comes by date 2u+d+2r−D, where u = T+r(a+L−1). -/
theorem eastern_run (west : Rule30DrivenWindow.Carpet.West h) (edge : LeftmostAt h 0 (-(d:Int)))
    {D : Nat} (late : deficitAge D ≤ T+r*(a+L-1)+1) (hr : 0 < r) (pos : 2 ≤ Q) (len : 0 < L)
    (centre : ∀ t, T+r*(a+L-1) ≤ t → t+r+D ≤ 2*(T+r*(a+L-1))+2*(r*Q)+d → h (t+r) 0=h t 0) :
    ∃ s, a ≤ s ∧ T+r*(s+L-1)+D ≤ 2*(T+r*(a+L-1))+d+2*r ∧
      ∀ j, s ≤ j → j < s+L → ∀ p, 0 < p → p ≤ Q → ¬Fits (eastern h T r) j (2*Q-2+L) p := by
  have := le_deficitAge D
  have two := Nat.mul_le_mul hr pos
  have shift (s : Nat) (hs : a ≤ s) : r*(s+L+2*Q-3)+2*r=r*(s+L-1)+2*(r*Q) := by
    rw [Nat.mul_left_comm 2,Nat.mul_comm 2 r,←Nat.mul_add,←Nat.mul_add]; congr 1; omega
  obtain ⟨s,s1,s2,s3⟩ := refuse (h:=h) (T:=T) (a:=a) (read:=eastern h T r)
    (W:=2*(T+r*(a+L-1))+2*(r*Q)+d-D) hr pos len (by have := shift a (Nat.le_refl a); omega)
    (from_east fun t t1 t2 => centre t t1 (by omega)) fun p p1 p2 n same => by
      have := Nat.mul_le_mul_left r p2
      have := Nat.mul_pos hr p1
      have := repeat_deficit west edge (D:=D) (by omega) (by omega) same
      omega
  exact ⟨s,s1,by have := shift s s1; omega,s3⟩

/-- `eastern_run` with the logarithmic saving of `run_log`. -/
theorem eastern_run_log (west : Rule30DrivenWindow.Carpet.West h)
    (edge : LeftmostAt h 0 (-(d:Int))) (hr : 0 < r) (pos : 2 ≤ Q) (len : 0 < L)
    (large : 2^(2*(r*Q)+18) ≤ T+r*(a+L-1))
    (centre : ∀ t, T+r*(a+L-1) ≤ t → t+r+14*(T+r*(a+L-1)).log2+87558 ≤
      2*(T+r*(a+L-1))+28*(r*Q)+2*(r*Q*4^(r*Q))+d → h (t+r) 0=h t 0) :
    ∃ s, a ≤ s ∧ T+r*(s+L-1)+14*(T+r*(a+L-1)).log2+87558 ≤
        2*(T+r*(a+L-1))+26*(r*Q)+2*(r*Q*4^(r*Q))+d+2*r ∧
      ∀ j, s ≤ j → j < s+L → ∀ p, 0 < p → p ≤ Q → ¬Fits (eastern h T r) j (2*Q-2+L) p := by
  have two := Nat.mul_le_mul hr pos
  have := log_room (by omega) large
  have shift (s : Nat) (hs : a ≤ s) : r*(s+L+2*Q-3)+2*r=r*(s+L-1)+2*(r*Q) := by
    rw [Nat.mul_left_comm 2,Nat.mul_comm 2 r,←Nat.mul_add,←Nat.mul_add]; congr 1; omega
  obtain ⟨s,s1,s2,s3⟩ := refuse (h:=h) (T:=T) (a:=a) (read:=eastern h T r)
    (W:=2*(T+r*(a+L-1))+28*(r*Q)+2*(r*Q*4^(r*Q))+d-(14*(T+r*(a+L-1)).log2+87558)) hr pos len
    (by have := shift a (Nat.le_refl a); omega)
    (from_east fun t t1 t2 => centre t t1 (by omega)) fun p p1 p2 n same => by
      have := log_deficit west edge large (Nat.mul_pos hr p1) (Nat.mul_le_mul_left r p2) same
      omega
  exact ⟨s,s1,by have := shift s s1; omega,s3⟩
end
end Ruliology.CellularAutomata.Rule30WindowPeriods
