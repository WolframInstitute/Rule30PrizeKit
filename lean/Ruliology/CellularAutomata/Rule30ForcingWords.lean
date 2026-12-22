module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30EasternRuns
public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30WesternReferences

/-!
# Forcing words: a center word forces any row patch

For every radius `j` and every target row there is a center word of length `7⌈j/2⌉+2j+3` (`force`).
Read `pre j = 7⌈j/2⌉+2` black ticks at site 0, then any `2j+1` bits. In every history, the row `j` ticks
into those bits is then fixed on the sites from `-j` to `j`, and the `2j+1` bits correspond to the
`2j+1` cells by a bijection (`agree_iff`, `force`). So the center of a history contains every finite word
exactly when its rows visit every centred block (`dense_iff`), and then every word occurs arbitrarily late
in every column (`late_word`) and every block in late rows (`late_patch`).

The center's black run yields a western stripe by `Rule30CenterRuns.black_triangle_evol`.
The moving edge of `Rule30WesternReferences.Stripe.diagonal` then supplies both boundary values
(`boundary`, `edge_of_black`), and the triangle needs only those values (`Edge`), not the black run.
In the finite triangle each cell is the reading on its own antidiagonal XOR a Boolean function of
earlier readings (`east`), and left permutivity carries the same form west (`west`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ForcingWords
open Rule30Jen Rule30Realization
open Rule30LightCone (evol_window)
open Rule30EasternRuns (Patch)
open Rule30WesternReferences.Stripe (Prefix diagonal)
open Rule30ZeroBoundaryBarriers (evol_restart evol_shift_all)

abbrev Row := Int → Bool

/-- The center reads `w` for `n` ticks from time `a`. -/
def Covers (x : Row) (a n : Nat) (w : Nat → Bool) : Prop :=
  ∀ i, i < n → evol x (a+i) 0 = w i

/-- The black prefix for radius `j`: `7⌈j/2⌉+2` ticks. -/
def pre (j : Nat) : Nat := 7*((j+1)/2)+2

/-- The forcing word for radius `j`: `pre j` black ticks, then `v`. -/
def word (j : Nat) (v : Nat → Bool) (t : Nat) : Bool := if t < pre j then true else v (t-pre j)

/-- Every finite word occurs in the center. -/
def Universal (x : Row) : Prop := ∀ (n : Nat) w, ∃ a, Covers x a n w

/-- Every centred block occurs in some row. -/
def DenseRows (x : Row) : Prop := ∀ (j : Nat) target, ∃ a, Patch x a j target

/-- After `K ≥ 7m+2` black ticks, for `n < 2m` the cell at site `n+1` and tick `K+n` is known, and its
OR with the cell east of it is one. -/
theorem boundary (X : Row) {K m : Nat} (h : ∀ s, s < K → evol X s 0 = true) (wide : 7*m+2 ≤ K)
    (n : Nat) (hn : n < 2*m) :
    evol X (K+n) (n+1) = decide (n%2 = 1) ∧ (evol X (K+n) (n+1) || evol X (K+n) (n+2)) = true := by
  -- Shift the center to the stripe theorem's site -1.
  let y := fun t (i : Int) => evol X t (i+1)
  have hy : Rule30CoincidentForks.IsR30 y := by
    intro t i
    change rule (evol X t (i+1-1)) (evol X t (i+1)) (evol X t (i+1+1)) =
      rule (evol X t (i-1+1)) (evol X t (i+1)) (evol X t (i+1+1))
    rw [show i+1-1=i-1+1 by omega]
  have a : Prefix y K := by
    intro d hd
    unfold y
    rw [show -1-(d:Int)+1 = 0-d by omega]
    exact Rule30CenterRuns.black_triangle_evol X 0 0 K (by simpa using h) d 0 (by omega) (by omega)
  simpa only [y, show (n:Int)+1+1 = n+2 by omega] using diagonal hy a wide n hn

/-- The boundary values that the triangle of radius `j` after tick `K` needs. At its first tick only
the OR matters. -/
def Edge (X : Row) (K j : Nat) : Prop :=
  ∀ t : Nat, t < j →
    (1 ≤ t → evol X (K+t) (t+1) = decide (t%2 = 1)) ∧
    (evol X (K+t) (t+1) || evol X (K+t) (t+2)) = true

/-- `K ≥ 7m+2` black ticks at site 0 give the boundary values for every radius `j ≤ 2m`. -/
theorem edge_of_black (X : Row) {K m j : Nat} (h : ∀ s, s < K → evol X s 0 = true) (wide : 7*m+2 ≤ K)
    (hj : j ≤ 2*m) : Edge X K j := fun t ht =>
  have b := boundary X h wide t (by omega)
  ⟨fun _ => b.1, b.2⟩

private theorem xor_congr_iff {a a' b b' : Bool} (e : b = b') : xor a b = xor a' b' ↔ a = a' := by
  subst e; cases a <;> cases a' <;> cases b <;> simp

section Triangle

variable {X Y : Row} {K j : Nat}

/-- Take two histories with the boundary values `Edge` from tick `K`. On the triangle `i ≤ t`,
`i+t ≤ 2j`, if the readings agree before tick `K+t-i`, the cells at site `i` and tick `K+t` agree
exactly when the readings at tick `K+t-i` agree. -/
theorem east (hX : Edge X K j) (hY : Edge Y K j) :
    ∀ t i : Nat, i ≤ t → i+t ≤ 2*j →
      (∀ s, s < t-i → evol X (K+s) 0 = evol Y (K+s) 0) →
      (evol X (K+t) i = evol Y (K+t) i ↔ evol X (K+(t-i)) 0 = evol Y (K+(t-i)) 0) := by
  intro t
  induction t with
  | zero =>
    intro i hi _ _
    obtain rfl : i = 0 := by omega
    simp
  | succ t ih =>
    intro i hi hb agree
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; simp
    have cell (u : Nat) (hu : u ≤ t) (hb' : u+t ≤ 2*j) (lt : t-u < t+1-i) :
        evol X (K+t) u = evol Y (K+t) u :=
      (ih u hu hb' (fun s hs => agree s (by omega))).2 (agree _ lt)
    have orAgree : (evol X (K+t) i || evol X (K+t) ((i:Int)+1)) =
        (evol Y (K+t) i || evol Y (K+t) ((i:Int)+1)) := by
      by_cases c1 : i+1 ≤ t
      · have e := cell (i+1) c1 (by omega) (by omega)
        push_cast at e
        rw [cell i (by omega) (by omega) (by omega), e]
      · by_cases c2 : i = t
        · rw [c2, cell t (Nat.le_refl _) (by omega) (by omega), (hX t (by omega)).1 (by omega),
            (hY t (by omega)).1 (by omega)]
        · obtain rfl : i = t+1 := by omega
          have bx := (hX t (by omega)).2
          have by' := (hY t (by omega)).2
          push_cast
          rw [show (t:Int)+1+1 = t+2 by omega, bx, by']
    have stepX : evol X (K+(t+1)) i =
        xor (evol X (K+t) ((i:Int)-1)) (evol X (K+t) i || evol X (K+t) ((i:Int)+1)) := rfl
    have stepY : evol Y (K+(t+1)) i =
        xor (evol Y (K+t) ((i:Int)-1)) (evol Y (K+t) i || evol Y (K+t) ((i:Int)+1)) := rfl
    rw [stepX, stepY, xor_congr_iff orAgree, show (i:Int)-1 = ((i-1 : Nat) : Int) by omega,
      ih (i-1) (by omega) (by omega) (fun s hs => agree s (by omega)), show t-(i-1) = t+1-i by omega]

/-- Under the hypotheses of `east`, for `t ≥ 1` and `t+d ≤ 2j`, if the readings
agree before tick `K+t+d`, the cells at site `-d` and tick `K+t` agree exactly when the readings at tick
`K+t+d` agree. -/
theorem west (hX : Edge X K j) (hY : Edge Y K j) :
    ∀ d t : Nat, 1 ≤ t → t+d ≤ 2*j →
      (∀ s, s < t+d → evol X (K+s) 0 = evol Y (K+s) 0) →
      (evol X (K+t) (-(d:Int)) = evol Y (K+t) (-(d:Int)) ↔
        evol X (K+(t+d)) 0 = evol Y (K+(t+d)) 0) := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro t ht hb agree
    match d, ih with
    | 0, _ => simp
    | e+1, ih =>
      have lead := ih e (by omega) (t+1) (by omega) (by omega) (fun s hs => agree s (by omega))
      have mid : evol X (K+t) (-(e:Int)) = evol Y (K+t) (-(e:Int)) :=
        (ih e (by omega) t ht (by omega) (fun s hs => agree s (by omega))).2 (agree _ (by omega))
      have right : evol X (K+t) (-(e:Int)+1) = evol Y (K+t) (-(e:Int)+1) := by
        match e, ih with
        | 0, _ =>
          have r := (east hX hY t 1 (by omega) (by omega) (fun s hs => agree s (by omega))).2
            (agree _ (by omega))
          simpa using r
        | f+1, ih =>
          have r := (ih f (by omega) t ht (by omega) (fun s hs => agree s (by omega))).2
            (agree _ (by omega))
          rw [show -((f+1 : Nat):Int)+1 = -(f:Int) by omega]
          exact r
      have perm (Z : Row) : evol Z (K+t) (-((e+1 : Nat):Int)) =
          xor (evol Z (K+(t+1)) (-(e:Int))) (evol Z (K+t) (-(e:Int)) || evol Z (K+t) (-(e:Int)+1)) := by
        rw [show -((e+1 : Nat):Int) = -(e:Int)-1 by omega]
        exact rule_left _ _ _
      rw [perm X, perm Y, xor_congr_iff (by rw [mid, right]), lead, show t+1+e = t+(e+1) by omega]

/-- For `-j ≤ p ≤ j`, if the readings agree before tick
`K+j-p`, the cells at site `p` and tick `K+j` agree exactly when the readings at tick `K+j-p` agree. -/
theorem cell_iff (hX : Edge X K j) (hY : Edge Y K j)
    (p : Int) (lo : -(j:Int) ≤ p) (hi : p ≤ j)
    (agree : ∀ s, s < ((j:Int)-p).toNat → evol X (K+s) 0 = evol Y (K+s) 0) :
    evol X (K+j) p = evol Y (K+j) p ↔
      evol X (K+((j:Int)-p).toNat) 0 = evol Y (K+((j:Int)-p).toNat) 0 := by
  by_cases sgn : 0 ≤ p
  · have e := east hX hY j p.toNat (by omega) (by omega) (fun s hs => agree s (by omega))
    rw [show ((p.toNat : Nat) : Int) = p by omega, show j-p.toNat = ((j:Int)-p).toNat by omega] at e
    exact e
  · have e := west hX hY (-p).toNat j (by omega) (by omega) (fun s hs => agree s (by omega))
    rw [show (-(((-p).toNat : Nat) : Int)) = p by omega, show j+(-p).toNat = ((j:Int)-p).toNat by omega]
      at e
    exact e

/-- Two histories with the boundary values from tick `K` agree on the `2j+1` readings from that tick
exactly when they agree on the sites `-j` to `j`, `j` ticks into the readings. -/
theorem agree_iff_rows (hX : Edge X K j) (hY : Edge Y K j) :
    (∀ s, s < 2*j+1 → evol X (K+s) 0 = evol Y (K+s) 0) ↔
      (∀ p : Int, -(j:Int) ≤ p → p ≤ j → evol X (K+j) p = evol Y (K+j) p) := by
  constructor
  · intro h p lo hi
    exact (cell_iff hX hY p lo hi (fun s hs => h s (by omega))).2 (h _ (by omega))
  · intro h
    suffices up : ∀ n, n ≤ 2*j+1 → ∀ s, s < n → evol X (K+s) 0 = evol Y (K+s) 0 from
      up _ (Nat.le_refl _)
    intro n
    induction n with
    | zero => intro _ s hs; omega
    | succ n ih =>
      intro hn s hs
      have prev := ih (by omega)
      by_cases e : s < n
      · exact prev s e
      obtain rfl : s = n := by omega
      have c := (cell_iff hX hY ((j:Int)-s) (by omega) (by omega)
        (fun u hu => prev u (by omega))).1 (h _ (by omega) (by omega))
      rwa [show ((j:Int)-((j:Int)-s)).toNat = s by omega] at c

end Triangle

private theorem restart_black {x : Row} {a K : Nat} (h : Covers x a K (fun _ => true)) :
    ∀ s, s < K → evol (fun q => evol x a q) s 0 = true :=
  fun s hs => (evol_restart x a s 0).trans (h s hs)

/-- Let two histories read `pre j` black ticks at
site 0 from times `a` and `b`. Their next `2j+1` readings agree exactly when their rows `j` ticks into
those readings agree on the sites from `-j` to `j`. -/
theorem agree_iff (j : Nat) {x y : Row} {a b : Nat}
    (hx : Covers x a (pre j) (fun _ => true)) (hy : Covers y b (pre j) (fun _ => true)) :
    (∀ i, i < 2*j+1 → evol x (a+pre j+i) 0 = evol y (b+pre j+i) 0) ↔
      (∀ p : Int, -(j:Int) ≤ p → p ≤ j → evol x (a+pre j+j) p = evol y (b+pre j+j) p) := by
  have wide : 7*((j+1)/2)+2 ≤ pre j := Nat.le_refl _
  have e := agree_iff_rows (edge_of_black _ (restart_black hx) wide (j := j) (by omega))
    (edge_of_black _ (restart_black hy) wide (by omega))
  simp only [evol_restart, ← Nat.add_assoc] at e
  exact e

/-- For every radius `j` and target there are `2j+1` bits `v` such
that, in every history, `pre j` black ticks at site 0 from time `a` followed by `v` fix the row at time
`a+pre j+j` on the sites from `-j` to `j` to the target. With `agree_iff`, `v` is unique. -/
theorem force (target : Row) (j : Nat) :
    ∃ v : Nat → Bool, ∀ (x : Row) (a : Nat), Covers x a (pre j+2*j+1) (word j v) →
      Patch x (a+pre j+j) j target := by
  let r : Row := fun _ => false
  let h (v : Nat → Bool) : Row := conf r (word j v)
  have hc (v : Nat → Bool) (t : Nat) : evol (h v) t 0 = word j v t := (realize r (word j v)).2 t
  have black (v : Nat → Bool) : ∀ s, s < pre j → evol (h v) s 0 = true := fun s hs => by
    rw [hc]; simp [word, hs]
  have read (v : Nat → Bool) (s : Nat) : evol (h v) (pre j+s) 0 = v s := by
    rw [hc]; simp [word, show ¬ pre j+s < pre j by omega]
  have edge (v : Nat → Bool) : Edge (h v) (pre j) j :=
    edge_of_black (m := (j+1)/2) _ (black v) (Nat.le_refl _) (by omega)
  have build : ∀ n, n ≤ 2*j+1 → ∃ v : Nat → Bool, ∀ d, d < n →
      evol (h v) (pre j+j) ((j:Int)-d) = target ((j:Int)-d) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨fun _ => false, fun d hd => by omega⟩
    | succ n ih =>
      intro hn
      obtain ⟨v, hv⟩ := ih (by omega)
      by_cases ok : evol (h v) (pre j+j) ((j:Int)-n) = target ((j:Int)-n)
      · refine ⟨v, fun d hd => ?_⟩
        by_cases e : d = n
        · subst e; exact ok
        · exact hv d (by omega)
      let v' : Nat → Bool := fun s => if s = n then !v s else v s
      have below (d : Nat) (hd : d ≤ n) : ∀ s, s < d → evol (h v') (pre j+s) 0 = evol (h v) (pre j+s) 0 :=
        fun s hs => by rw [read, read]; simp [v', show s ≠ n by omega]
      have cellAt (d : Nat) (hd : d ≤ n) := cell_iff (edge v') (edge v) ((j:Int)-d) (by omega)
        (by omega) (fun s hs => below d hd s (by omega))
      refine ⟨v', fun d hd => ?_⟩
      by_cases e : d = n
      · subst e
        have flip : evol (h v') (pre j+j) ((j:Int)-d) ≠ evol (h v) (pre j+j) ((j:Int)-d) := by
          rw [Ne, cellAt d (Nat.le_refl _), show ((j:Int)-((j:Int)-d)).toNat = d by omega, read, read]
          simp [v']
        revert flip ok
        cases evol (h v') (pre j+j) ((j:Int)-d) <;> cases evol (h v) (pre j+j) ((j:Int)-d) <;>
          cases target ((j:Int)-d) <;> simp
      · have same : evol (h v') (pre j+j) ((j:Int)-d) = evol (h v) (pre j+j) ((j:Int)-d) := by
          rw [cellAt d (by omega), show ((j:Int)-((j:Int)-d)).toNat = d by omega, read, read]
          simp [v', show d ≠ n by omega]
        rw [same]
        exact hv d (by omega)
  obtain ⟨v, hv⟩ := build (2*j+1) (Nat.le_refl _)
  refine ⟨v, fun x a hx p lo hi => ?_⟩
  have pre_black : Covers x a (pre j) (fun _ => true) := fun s hs => by
    rw [hx s (by omega)]; simp [word, hs]
  have hb : Covers (h v) 0 (pre j) (fun _ => true) := fun s hs => by
    rw [Nat.zero_add]; exact black v s hs
  have readings : ∀ i, i < 2*j+1 → evol x (a+pre j+i) 0 = evol (h v) (0+pre j+i) 0 := by
    intro i hi
    rw [Nat.add_assoc, hx (pre j+i) (by omega), Nat.zero_add, read]
    simp [word, show ¬ pre j+i < pre j by omega]
  have e := ((agree_iff j pre_black hb).1 readings) p lo hi
  rw [e, Nat.zero_add, show p = (j:Int)-((j:Int)-p).toNat by omega]
  exact hv _ (by omega)

/-- The center of a history contains every finite
word exactly when its rows contain every centred block. -/
theorem dense_iff (x : Row) : Universal x ↔ DenseRows x := by
  constructor
  · intro h j target
    obtain ⟨v, hv⟩ := force target j
    obtain ⟨a, ha⟩ := h (pre j+2*j+1) (word j v)
    exact ⟨a+pre j+j, hv x a ha⟩
  · intro h n w
    let r : Row := fun _ => false
    obtain ⟨a, ha⟩ := h n (conf r w)
    refine ⟨a, fun i hi => ?_⟩
    rw [← evol_restart]
    exact (evol_window (fun q l u => ha q (by omega) (by omega))).trans ((realize r w).2 i)

/-- A center word of length `pre J+2J+1` with `J = n+|p|` forces any prescribed
`n` readings at site `p`, uniformly over all histories. -/
theorem force_column (p : Int) (n : Nat) (target : Nat → Bool) :
    ∃ w, ∀ (x : Row) (a : Nat), Covers x a (pre (n+p.natAbs)+2*(n+p.natAbs)+1) w →
      ∀ i, i < n → evol x (a+pre (n+p.natAbs)+(n+p.natAbs)+i) p = target i := by
  let r : Row := fun _ => false
  obtain ⟨v, hv⟩ := force (fun k => conf r target (k-p)) (n+p.natAbs)
  refine ⟨word (n+p.natAbs) v, fun x a h i hi => ?_⟩
  have patch := hv x a h
  rw [← evol_restart]
  have eq : evol (fun q => evol x (a+pre (n+p.natAbs)+(n+p.natAbs)) q) i p =
      evol (fun k => conf r target (k-p)) i p :=
    evol_window (fun k l u => patch k (by omega) (by omega))
  have sh := evol_shift_all (x := conf r target) (x' := fun k => conf r target (k-p)) (d := p)
    (fun q => by simp) i 0
  rw [Int.zero_add] at sh
  rw [eq, sh]
  exact (realize r target).2 i

/-- If the center of a history contains every finite word, then every word
occurs at every site after every time. -/
theorem late_word {x : Row} (h : Universal x) (p : Int) (n N : Nat) (target : Nat → Bool) :
    ∃ a, N ≤ a ∧ ∀ i, i < n → evol x (a+i) p = target i := by
  obtain ⟨w, hw⟩ := force_column p (n+N) target
  obtain ⟨a, ha⟩ := h _ w
  exact ⟨a+pre (n+N+p.natAbs)+(n+N+p.natAbs), by omega, fun i hi => hw x a ha i (by omega)⟩

/-- If the center of a history contains every finite word, every centred block occurs in
its rows after every time. -/
theorem late_patch {x : Row} (h : Universal x) (j N : Nat) (target : Row) :
    ∃ a, N ≤ a ∧ Patch x a j target := by
  obtain ⟨v, hv⟩ := force target j
  obtain ⟨a, ha, hw⟩ := late_word h 0 (pre j+2*j+1) N (word j v)
  exact ⟨a+pre j+j, by omega, hv x a hw⟩

end Ruliology.CellularAutomata.Rule30ForcingWords
