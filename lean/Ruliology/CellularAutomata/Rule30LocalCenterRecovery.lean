module

public import Ruliology.CellularAutomata.Rule30WesternPhaseAmbiguity

/-!
# Local recovery of a center from its strict west

In a center window forbid consecutive black dates and separate starts of
consecutive white pairs by at least 38 dates. Two histories with the same
initial strict western word of depth D then agree at each center date t
with 49 ≤ t and t+49 < D, given the window through date D.
Spacing 37 fails already at D = 109 and t = 54.

The western neighbor evolves autonomously on such a window. Free eastern
strips exclude nine opposite alternating edges and four possible offsets
between nearby white pairs. Only selected readings of the western neighbor
are retained in the common alternating lead. For offset six, if one
lead is interrupted, the western bit at its start constrains the other
strip six steps before the common lead.

For a primitive p-clock in this class, depth p+98 recovers the full phase.
The class includes a clock of every odd period at least 39. Exclusion on
the singleton using coprime western returns is conditional.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LocalCenterRecovery

open Rule30Jen Rule30Realization Rule30WesternReferences
open Rule30CoincidentForks (IsR30)
open Rule30PeriodThreeCoupledEntry (evol_left)
open Rule30WesternPhaseReturns (run_from selectMask selected)
open Rule30FiniteStrips (Enc enc_step enc_encRow)
open Rule30StripCertificates (fullSet)
open Rule30FastImage (fimage testBit_fullSet fimage_mem)
open Rule30FiniteClockCertificate (periodic_mod)

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- An edge joining two white dates. -/
def Double (c : Nat → Bool) (i : Nat) : Prop :=
  c i = false ∧ c (i+1) = false

/-- The window includes the final vertex D. -/
def Spaced (gap : Nat) (c : Nat → Bool) (D : Nat) : Prop :=
  (∀ i < D, c i = true → c (i+1) = false) ∧
  ∀ i j : Nat, i < j → j < D → Double c i → Double c j → i + gap ≤ j

/-- Spacing 38 with no consecutive black dates. -/
abbrev Sparse (c : Nat → Bool) (D : Nat) : Prop := Spaced 38 c D

private def col (F : Film) (t : Nat) := F t 0

private theorem west_gate {F : Film} (hf : IsR30 F) {D i : Nat}
    (h : Sparse (col F) D) (hi : i < D) :
    (F i (-1) || F i 0) = F i (-1) := by
  cases hc : F i 0 with
  | false => simp
  | true =>
    have hn : F (i+1) 0 = false := h.1 i hi hc
    rw [isR30_iff.mp hf i 0] at hn
    change (F i (-1) ^^ (F i 0 || F i 1)) = false at hn
    cases hw : F i (-1) <;> simp [hw, hc] at hn ⊢

private theorem heads {F G : Film} (hf : IsR30 F) (hg : IsR30 G)
    {D : Nat} (a : Sparse (col F) D) (b : Sparse (col G) D)
    (w : Recurrent.Prefix (Visibility.west F) (Visibility.west G) D) :
    ∀ i < D, F i (-1) = G i (-1) := by
  have tri : ∀ i j : Nat, i+j < D → F i (-(j:Int)-1) = G i (-(j:Int)-1) := by
    intro i
    induction i with
    | zero => intro j hj; exact w j (by omega)
    | succ i ih =>
      intro j hj
      rw [isR30_iff.mp hf, isR30_iff.mp hg]
      have l := ih (j+1) (by omega)
      rw [show -((j+1 : Nat):Int)-1 = -(j:Int)-1-1 by omega] at l
      rw [l]
      cases j with
      | zero =>
        change (_ ^^ (F i (-1) || F i 0)) = (_ ^^ (G i (-1) || G i 0))
        have v : F i (-1) = G i (-1) := ih 0 (by omega)
        rw [west_gate hf a (by omega), west_gate hg b (by omega), v]
      | succ j =>
        rw [ih (j+1) (by omega),
          show -((j+1 : Nat):Int)-1+1 = -(j:Int)-1 by omega, ih j (by omega)]
  intro i hi
  exact tri i 0 (by omega)

/-! ## Propagating sets of possible eastern strips -/

private def Live (x : Int → Bool) (K i S : Nat) : Prop :=
  ∃ r, Enc x K i 0 r ∧ S.testBit r = true

private theorem start (x : Int → Bool) (K : Nat) : Live x K 0 (fullSet K) := by
  have e := enc_encRow (x := x) K 0 0
  exact ⟨_, e, by rw [testBit_fullSet]; exact decide_eq_true e.1⟩

private theorem Live.ne {x : Int → Bool} {K i S : Nat} (h : Live x K i S) :
    S ≠ 0 := by
  obtain ⟨r,_,hr⟩ := h
  intro eq
  rw [eq, Nat.zero_testBit] at hr
  contradiction

private theorem Live.next {x : Int → Bool} {K i S : Nat} {a : Bool}
    (h : Live x K i S) (ha : evol x i 0 = a) :
    Live x K (i+1) (fimage K a S) := by
  obtain ⟨r,he,hr⟩ := h
  have v := enc_step he
  rw [ha] at v
  exact ⟨_, v, fimage_mem (a := a) he.1 hr (evol x i (0+1+(K:Int)))⟩

private theorem Live.keep {x : Int → Bool} {K i S : Nat} {a b z : Bool}
    (h : Live x K i S) (hk : 0 < K) (ha : evol x i 0 = a)
    (hb : evol x (i+1) 0 = b) (hz : evol x i (-1) = z) :
    Live x K i (selectMask K a (b ^^ z) S) := by
  obtain ⟨r,he,hr⟩ := h
  have low : r.testBit 0 = evol x i 1 := he.2 0 hk
  have v := evol_left x i 0
  change evol x i (-1) = xor (evol x (i+1) 0) (evol x i 0 || evol x i 1) at v
  rw [hz, hb, ha, ← low] at v
  have eq : (b ^^ z) = (a || r.testBit 0) := by
    rw [v]
    cases b <;> cases (a || r.testBit 0) <;> rfl
  rw [eq]
  exact ⟨r,he,selected a he.1 hr⟩

/-- A common reading z of the western neighbor fixes both OR masks. -/
private def walk (K : Nat) (c d : Nat → Bool) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | n+1, i, S, T =>
    let child := fun z : Bool =>
      let U := selectMask K (c i) (c (i+1) ^^ z) S
      let V := selectMask K (d i) (d (i+1) ^^ z) T
      if U = 0 ∨ V = 0 then true else
        walk K c d n (i+1) (fimage K (c i) U) (fimage K (d i) V)
    child false && child true

private structure MatchAt (x y : Int → Bool) (c d : Nat → Bool) (D : Nat) : Prop where
  left : ∀ i ≤ D, evol x i 0 = c i
  right : ∀ i ≤ D, evol y i 0 = d i
  same : ∀ i < D, evol x i (-1) = evol y i (-1)

private theorem walk_sound {x y : Int → Bool} {c d : Nat → Bool} {D K : Nat}
    (m : MatchAt x y c d D) (hk : 0 < K) :
    ∀ n i S T, i+n = D → Live x K i S → Live y K i T →
      walk K c d n i S T = true → False := by
  intro n
  induction n with
  | zero => intro i S T _ _ _ h; simp [walk] at h
  | succ n ih =>
    intro i S T hi hx hy ok
    let z := evol x i (-1)
    have a := m.left i (by omega)
    have b := m.right i (by omega)
    let U := fun w : Bool => selectMask K (c i) (c (i+1) ^^ w) S
    let V := fun w : Bool => selectMask K (d i) (d (i+1) ^^ w) T
    have hu : Live x K i (U z) := hx.keep hk a (m.left (i+1) (by omega)) rfl
    have hv : Live y K i (V z) :=
      hy.keep hk b (m.right (i+1) (by omega)) (m.same i (by omega)).symm
    let f := fun w : Bool => if U w = 0 ∨ V w = 0 then true else
      walk K c d n (i+1) (fimage K (c i) (U w)) (fimage K (d i) (V w))
    rw [walk] at ok
    change (f false && f true) = true at ok
    have pick : f z = true := by
      cases z
      · exact (Bool.and_eq_true_iff.mp ok).1
      · exact (Bool.and_eq_true_iff.mp ok).2
    have nz : ¬ (U z = 0 ∨ V z = 0) := fun h => h.elim hu.ne hv.ne
    unfold f at pick
    rw [ite_eq_right nz] at pick
    exact ih (i+1) _ _ (by omega) (hu.next a) (hv.next b) pick

private def oddBit (i : Nat) : Bool := decide (i%2 = 1)

/-- Alternation from zero, with the transition at k held for a second tick. -/
private def pulse (k i : Nat) : Bool := oddBit (if i ≤ k then i else i-1)

private inductive Plan where
  | stop
  | pass (p : Plan)
  | fork (p q : Plan)

private def push (K S : Nat) := fimage K true (fimage K false S)

/-- A fork conditions both sets on the same low bit. A pass forgets
the observation. The two sets may already differ at date zero. -/
private def lead (K L e : Nat) : Plan → Nat → Nat → Nat → Bool
  | .stop, i, S, T =>
    if i = L then walk K (pulse L) (pulse (L+e)) (15+e) L S T else false
  | .pass p, i, S, T =>
    if i+2 ≤ L ∧ i%2 = 0 then lead K L e p (i+2) (push K S) (push K T) else false
  | .fork p q, i, S, T =>
    if i+2 ≤ L ∧ i%2 = 0 then
      lead K L e p (i+2) (push K (selectMask K false false S))
        (push K (selectMask K false false T)) &&
      lead K L e q (i+2) (push K (selectMask K false true S))
        (push K (selectMask K false true T))
    else false

private theorem early {L k i : Nat} (hk : L ≤ k) (hi : i+2 ≤ L ∧ i%2 = 0) :
    pulse k i = false ∧ pulse k (i+1) = true := by
  simp only [pulse, oddBit, ite_eq_left (show i ≤ k by omega),
    ite_eq_left (show i+1 ≤ k by omega)]
  simp [hi.2, show (i+1)%2 = 1 by omega]

private theorem lead_sound {x y : Int → Bool} {K L e : Nat} (hk : 0 < K)
    (m : MatchAt x y (pulse L) (pulse (L+e)) (L+15+e)) (p : Plan) :
    ∀ i S T, Live x K i S → Live y K i T → lead K L e p i S T = true → False := by
  have common (i : Nat) (hi : i+2 ≤ L ∧ i%2 = 0) :
      evol x i 0 = false ∧ evol x (i+1) 0 = true ∧
      evol y i 0 = false ∧ evol y (i+1) 0 = true := by
    rw [m.left i (by omega), m.left (i+1) (by omega),
        m.right i (by omega), m.right (i+1) (by omega)]
    exact ⟨(early (k := L) (by omega) hi).1, (early (k := L) (by omega) hi).2,
      early (by omega) hi⟩
  induction p with
  | stop =>
    intro i S T hx hy h
    rw [lead] at h
    split at h
    · rename_i he
      subst i
      exact walk_sound m hk (15+e) L S T (by omega) hx hy h
    · contradiction
  | pass p ih =>
    intro i S T hx hy h
    rw [lead] at h
    split at h
    · rename_i hi
      obtain ⟨a,b,c,d⟩ := common i hi
      exact ih (i+2) _ _ ((hx.next a).next b) ((hy.next c).next d) h
    · contradiction
  | fork p q hp hq =>
    intro i S T hx hy h
    rw [lead] at h
    split at h
    · rename_i hi
      obtain ⟨a,b,c,d⟩ := common i hi
      have u := hx.keep hk a b (rfl : evol x i (-1) = evol x i (-1))
      have v := hy.keep hk c d (m.same i (by omega)).symm
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
      cases z : (true ^^ evol x i (-1)) <;> rw [z] at u v
      · exact hp (i+2) _ _ ((u.next a).next b) ((v.next c).next d) l
      · exact hq (i+2) _ _ ((u.next a).next b) ((v.next c).next d) r
    · contradiction

/-! ## Finite exclusions -/

private theorem opposite :
    walk 5 oddBit (fun i => !oddBit i) 9 0 (fullSet 5) (fullSet 5) = true := by
  decide +kernel

private def warm : Nat :=
  push 19 (push 19 (push 19 (selectMask 19 false false (fullSet 19))))

private def plan6w : Plan := (.pass (.pass (.pass (.pass (.pass (.pass (.fork (.pass (.fork (.pass (.pass (.pass (.fork (.pass (.fork (.pass .stop) (.pass .stop))) (.pass (.pass (.pass .stop))))))) (.pass (.pass (.pass (.pass (.pass (.fork (.pass .stop) (.pass .stop))))))))) (.pass (.pass (.pass (.pass (.pass (.fork (.pass (.fork (.pass .stop) (.pass .stop))) (.pass (.pass (.pass .stop))))))))))))))))
private def plan6 : Plan := (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.fork (.pass (.fork (.pass (.fork (.pass (.fork (.fork (.fork (.pass .stop) (.pass .stop)) (.pass (.pass .stop))) (.pass (.pass (.pass .stop))))) (.pass (.pass (.fork (.pass (.pass .stop)) (.pass (.pass .stop))))))) (.pass (.pass (.pass (.pass (.pass (.fork (.pass .stop) (.pass .stop))))))))) (.pass (.pass (.pass (.pass (.pass (.fork (.pass (.fork (.pass .stop) (.pass .stop))) (.pass (.pass (.pass .stop)))))))))))))))))))
private def plan8 : Plan := (.fork (.pass (.pass (.pass (.pass (.pass (.pass (.fork (.pass (.pass (.pass (.pass (.pass (.fork (.fork .stop .stop) (.pass .stop))))))) (.pass (.fork (.pass (.pass (.pass (.fork (.pass .stop) (.pass .stop))))) (.pass (.pass (.pass (.pass (.pass .stop)))))))))))))) (.pass (.pass (.fork (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.fork (.fork .stop .stop) (.pass .stop))))))))))) (.pass (.pass (.pass (.fork (.pass (.pass (.pass (.pass (.pass (.pass (.fork .stop .stop))))))) (.pass (.fork (.pass (.pass (.pass (.fork (.pass .stop) (.pass .stop))))) (.pass (.pass (.pass (.pass (.pass .stop)))))))))))))))
private def plan4 : Plan := (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.fork .stop .stop)))))))))))))))
private def plan2 : Plan := (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass .stop)))))))))))))))

private theorem pass_check {K L e i S T : Nat} {p : Plan}
    (hi : i+2 ≤ L ∧ i%2 = 0)
    (h : lead K L e p (i+2) (push K S) (push K T) = true) :
    lead K L e (.pass p) i S T = true := by
  rw [lead, ite_eq_left hi]
  exact h

private theorem fork_check {K L e i S T : Nat} {p q : Plan}
    (hi : i+2 ≤ L ∧ i%2 = 0)
    (l : lead K L e p (i+2) (push K (selectMask K false false S)) (push K (selectMask K false false T)) = true)
    (r : lead K L e q (i+2) (push K (selectMask K false true S)) (push K (selectMask K false true T)) = true) :
    lead K L e (.fork p q) i S T = true := by
  rw [lead, ite_eq_left hi, Bool.and_eq_true_iff]
  exact ⟨l,r⟩

set_option maxHeartbeats 12000000 in
private theorem sixWarm : lead 19 32 6 plan6w 0 warm (fullSet 19) = true := by
  unfold plan6w
  refine pass_check (by decide) ?_
  refine pass_check (by decide) ?_
  refine pass_check (by decide) ?_
  refine pass_check (by decide) ?_
  refine pass_check (by decide) ?_
  refine pass_check (by decide) ?_
  refine fork_check (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 12000000 in
private theorem six : lead 19 38 6 plan6 0 (fullSet 19) (fullSet 19) = true := by
  unfold plan6
  refine pass_check (by decide) ?_
  refine pass_check (by decide) ?_
  refine pass_check (by decide) ?_
  refine pass_check (by decide) ?_
  refine pass_check (by decide) ?_
  refine pass_check (by decide) ?_
  refine pass_check (by decide) ?_
  refine pass_check (by decide) ?_
  refine pass_check (by decide) ?_
  refine fork_check (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 12000000 in
private theorem eight : lead 15 30 8 plan8 0 (fullSet 15) (fullSet 15) = true := by
  unfold plan8
  refine fork_check (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel

private theorem four : lead 10 30 4 plan4 0 (fullSet 10) (fullSet 10) = true := by
  decide +kernel

private theorem two : lead 5 30 2 plan2 0 (fullSet 5) (fullSet 5) = true := by
  decide +kernel

/-! ## Locating the two doubles -/

private theorem at_date {F G : Film} {D s n : Nat} {c d : Nat → Bool}
    (hf : IsR30 F) (hg : IsR30 G)
    (h : ∀ i < D, F i (-1) = G i (-1)) (bound : s+n ≤ D)
    (f : ∀ j ≤ n, col F (s+j) = c j) (g : ∀ j ≤ n, col G (s+j) = d j) :
    MatchAt (F s) (G s) c d n := by
  constructor
  · intro j hj; rw [run_from hf]; exact f j hj
  · intro j hj; rw [run_from hg]; exact g j hj
  · intro j hj; rw [run_from hf, run_from hg]; exact h _ (by omega)

private theorem flip {c : Nat → Bool} {D i : Nat} (h : Sparse c D)
    (hi : i < D) (nd : ¬ Double c i) : c (i+1) = !c i := by
  cases v : c i with
  | true => exact h.1 i hi v
  | false =>
    cases w : c (i+1)
    · exact False.elim (nd ⟨v,w⟩)
    · rfl

private theorem odd_succ (j : Nat) : oddBit (j+1) = !oddBit j := by
  unfold oddBit
  by_cases h : j%2 = 1
  · simp [h, show (j+1)%2 ≠ 1 by omega]
  · simp [h, show (j+1)%2 = 1 by omega]

private def Clean (c : Nat → Bool) (s n : Nat) : Prop :=
  ∀ i, s ≤ i → i < s+n → ¬ Double c i

private theorem alternates {c : Nat → Bool} {D s n : Nat} (h : Sparse c D)
    (hs : s+n ≤ D) (nd : Clean c s n) :
    ∀ j ≤ n, c (s+j) = (c s ^^ oddBit j) := by
  intro j
  induction j with
  | zero => intro _; change c s = (c s ^^ false); cases c s <;> rfl
  | succ j ih =>
    intro hj
    change c (s+(j+1)) = (c s ^^ oddBit (j+1))
    rw [← Nat.add_assoc, flip h (by omega) (nd (s+j) (by omega) (by omega)),
        ih (by omega), odd_succ]
    cases c s <;> cases oddBit j <;> rfl

private theorem clean_equal {F G : Film} {D s : Nat} (hf : IsR30 F) (hg : IsR30 G)
    (a : Sparse (col F) D) (b : Sparse (col G) D)
    (h : ∀ i < D, F i (-1) = G i (-1)) (hs : s+9 ≤ D)
    (f : Clean (col F) s 9) (g : Clean (col G) s 9) :
    ∀ t, s ≤ t → t ≤ s+9 → col F t = col G t := by
  have u := alternates a hs f
  have v := alternates b hs g
  have eq : col F s = col G s := by
    cases l : col F s <;> cases r : col G s
    · rfl
    · have m : MatchAt (F s) (G s) oddBit (fun i => !oddBit i) 9 := by
        apply at_date hf hg h hs
        · intro j hj; simp [u j hj, l]
        · intro j hj; simp [v j hj, r]
      exact False.elim (walk_sound m (by decide : 0 < 5) 9 0 _ _ rfl
        (start _ 5) (start _ 5) opposite)
    · have m : MatchAt (G s) (F s) oddBit (fun i => !oddBit i) 9 := by
        apply at_date hg hf (D := D) (fun i hi => (h i hi).symm) hs
        · intro j hj; simp [v j hj, r]
        · intro j hj; simp [u j hj, l]
      exact False.elim (walk_sound m (by decide : 0 < 5) 9 0 _ _ rfl
        (start _ 5) (start _ 5) opposite)
    · rfl
  intro t lo hi
  rw [show t = s+(t-s) by omega, u (t-s) (by omega), v (t-s) (by omega), eq]

private theorem find_double {F G : Film} {D s t : Nat} (hf : IsR30 F) (hg : IsR30 G)
    (a : Sparse (col F) D) (b : Sparse (col G) D)
    (h : ∀ i < D, F i (-1) = G i (-1)) (hs : s+9 ≤ D)
    (lo : s ≤ t) (hi : t ≤ s+9) (ne : col F t ≠ col G t) :
    ∃ i, s ≤ i ∧ i < s+9 ∧ (Double (col F) i ∨ Double (col G) i) := by
  apply Classical.byContradiction
  intro no
  apply ne
  exact clean_equal hf hg a b h hs
    (fun i l r d => no ⟨i,l,r,.inl d⟩) (fun i l r d => no ⟨i,l,r,.inr d⟩) t lo hi

private theorem even_white {c : Nat → Bool} {D s t : Nat}
    (a : Sparse c D) (st : s ≤ t) (td : t ≤ D)
    (clean : Clean c s (t-s)) (cs : c s = false) (ct : c t = false) :
    (t-s)%2 = 0 := by
  have v := alternates a (show s+(t-s) ≤ D by omega) clean (t-s) (by omega)
  rw [show s+(t-s) = t by omega, ct, cs] at v
  by_cases odd : (t-s)%2 = 1
  · simp [oddBit, odd] at v
  · omega

private theorem gap39 {c : Nat → Bool} {D : Nat} (a : Sparse c D)
    (i j : Nat) (lt : i < j) (jd : j < D) (di : Double c i) (dj : Double c j) :
    i+39 ≤ j := by
  have g := a.2 i j lt jd di dj
  by_cases far : i+39 ≤ j
  · exact far
  have clean : Clean c (i+1) (j-(i+1)) := by
    intro k lo hi dk
    have ik := a.2 i k (by omega) (by omega) di dk
    have kj := a.2 k j (by omega) jd dk dj
    omega
  have := even_white a (by omega) (by omega) clean di.2 dj.1
  omega

private theorem isolated {c : Nat → Bool} {D k i : Nat} (a : Sparse c D)
    (dk : Double c k) (hk : k < D) (hi : i < D)
    (left : k < i+39) (right : i < k+39) (ne : i ≠ k) : ¬ Double c i := by
  intro di
  by_cases lt : i < k
  · have := gap39 a i k lt hk di dk; omega
  · have := gap39 a k i (by omega) hi dk di; omega

private theorem pulse_word {c : Nat → Bool} {D s k n : Nat}
    (a : Sparse c D) (start0 : c s = false) (dk : Double c (s+k))
    (endD : s+n ≤ D) (kn : k < n) (left : Clean c s k) (right : n ≤ k+39) :
    ∀ j ≤ n, c (s+j) = pulse k j := by
  intro j
  induction j with
  | zero => intro _; simpa [pulse, oddBit] using start0
  | succ j ih =>
    intro hj
    have old := ih (by omega)
    change c (s+(j+1)) = pulse k (j+1)
    rw [← Nat.add_assoc]
    by_cases eq : j = k
    · subst j
      have p : pulse k (k+1) = pulse k k := by
        unfold pulse
        rw [ite_eq_right (show ¬ k+1 ≤ k by omega), ite_eq_left (show k ≤ k by omega),
          Nat.add_sub_cancel]
      rw [dk.2, ← dk.1, old]
      exact p.symm
    · have nd : ¬ Double c (s+j) := by
        by_cases lt : j < k
        · exact left _ (by omega) (by omega)
        exact isolated a dk (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [flip a (by omega) nd, old]
      by_cases lt : j < k
      · simp only [pulse, ite_eq_left (show j+1 ≤ k by omega), ite_eq_left (show j ≤ k by omega),
          odd_succ]
      · simp only [pulse, ite_eq_right (show ¬ j+1 ≤ k by omega), ite_eq_right (show ¬ j ≤ k by omega)]
        have v := odd_succ (j-1)
        rw [show j-1+1 = j by omega] at v
        simpa only [Nat.add_sub_cancel] using v.symm

/-- Six steps along 010101. The set is arbitrary, so that none is evaluated here. -/
private theorem Live.push_three {x : Int → Bool} {K S : Nat} (h : Live x K 0 S)
    (f0 : evol x 0 0 = false) (f1 : evol x 1 0 = true) (f2 : evol x 2 0 = false)
    (f3 : evol x 3 0 = true) (f4 : evol x 4 0 = false) (f5 : evol x 5 0 = true) :
    Live (evol x 6) K 0 (push K (push K (push K S))) := by
  obtain ⟨r, hr, m⟩ := (((((h.next f0).next f1).next f2).next f3).next f4).next f5
  exact ⟨r, ⟨hr.1, fun k hk => hr.2 k hk⟩, m⟩

/-- The first strip advances six steps on its own. A black second center
forces the common western reading to be black at the first step. -/
private theorem warm_live {F G : Film} {D s : Nat} (hf : IsR30 F) (hg : IsR30 G)
    (v : Sparse (col G) D) (h : ∀ i < D, F i (-1) = G i (-1))
    (sd : s < D) (g : col G s = true)
    (f : ∀ j ≤ 5, col F (s+j) = oddBit j) : Live (F (s+6)) 19 0 warm := by
  have w : evol (F s) 0 (-1) = true := by
    have gate := west_gate hg v sd
    change G s 0 = true at g
    rw [g, Bool.or_true] at gate
    rw [run_from hf, Nat.add_zero, h s sd, gate.symm]
  have z (j : Nat) (hj : j ≤ 5) : evol (F s) j 0 = oddBit j := by
    rw [run_from hf]
    exact f j hj
  have f0 : evol (F s) 0 0 = false := z 0 (by decide)
  have f1 : evol (F s) 1 0 = true := z 1 (by decide)
  have f2 : evol (F s) 2 0 = false := z 2 (by decide)
  have f3 : evol (F s) 3 0 = true := z 3 (by decide)
  have f4 : evol (F s) 4 0 = false := z 4 (by decide)
  have f5 : evol (F s) 5 0 = true := z 5 (by decide)
  have x := (start (F s) 19).keep (by decide) f0 f1 w
  rw [Bool.xor_self] at x
  have y := x.push_three f0 f1 f2 f3 f4 f5
  have eq : evol (F s) 6 = F (s+6) := funext (run_from hf s 6)
  rw [eq] at y
  unfold warm
  exact y

private theorem oriented {F G : Film} {D t a b : Nat} (hf : IsR30 F) (hg : IsR30 G)
    (u : Sparse (col F) D) (v : Sparse (col G) D)
    (h : ∀ i < D, F i (-1) = G i (-1))
    (lo : 49 ≤ t) (hi : t+49 < D) (ne : col F t ≠ col G t)
    (al : t-9 ≤ a) (ar : a < t) (bl : t ≤ b) (br : b < t+9)
    (da : Double (col F) a) (db : Double (col G) b) : False := by
  have short : b ≤ a+9 := by
    apply Classical.byContradiction
    intro far
    apply ne
    refine clean_equal hf hg u v h (s := a+1) (by omega) ?_ ?_ t (by omega) (by omega)
    · intro i l r
      exact isolated u da (by omega) (by omega) (by omega) (by omega) (by omega)
    · intro i l r
      exact isolated v db (by omega) (by omega) (by omega) (by omega) (by omega)
  have before : col F a = col G a := by
    refine clean_equal hf hg u v h (s := a-9) (by omega) ?_ ?_ a (by omega) (by omega)
    · intro i l r
      exact isolated u da (by omega) (by omega) (by omega) (by omega) (by omega)
    · intro i l r
      exact isolated v db (by omega) (by omega) (by omega) (by omega) (by omega)
  let e := b-a
  have even : e%2 = 0 := by
    have clean : Clean (col G) a e := by
      intro i l r
      exact isolated v db (by omega) (by omega) (by omega) (by omega) (by omega)
    have z := alternates v (show a+e ≤ D by omega) clean e (Nat.le_refl e)
    rw [show a+e = b by omega, db.1, ← before, da.1] at z
    by_cases he : e%2 = 1
    · simp [oddBit, he] at z
    · omega
  have off : e = 2 ∨ e = 4 ∨ e = 6 ∨ e = 8 := by omega
  have leftF (L : Nat) (hl : L ≤ 38) : Clean (col F) (a-L) L := by
    intro i l r
    exact isolated u da (by omega) (by omega) (by omega) (by omega) (by omega)
  have whiteF (L : Nat) (hl : L ≤ 38) (el : L%2 = 0) : col F (a-L) = false := by
    have z := alternates u (show a-L+L ≤ D by omega) (leftF L hl) L (by omega)
    rw [show a-L+L = a by omega, da.1] at z
    simpa [oddBit, el] using z.symm
  have packet (L : Nat) (low : 9 ≤ L) (hl : L ≤ 38) (el : L%2 = 0)
      (cg : Clean (col G) (a-L) L) :
      MatchAt (F (a-L)) (G (a-L)) (pulse L) (pulse (L+e)) (L+15+e) := by
    have cf := leftF L hl
    have f0 := whiteF L hl el
    have g0 : col G (a-L) = false := by
      refine Eq.trans (Eq.symm (clean_equal hf hg u v h (s := a-L) (by omega)
        ?_ ?_ (a-L) (by omega) (by omega))) f0
      · intro i l r; exact cf i l (by omega)
      · intro i l r; exact cg i l (by omega)
    have whole : Clean (col G) (a-L) (L+e) := by
      intro i l r
      by_cases lt : i < a
      · exact cg i l (by omega)
      exact isolated v db (by omega) (by omega) (by omega) (by omega) (by omega)
    have aa : Double (col F) (a-L+L) := by rwa [show a-L+L = a by omega]
    have bb : Double (col G) (a-L+(L+e)) := by rwa [show a-L+(L+e) = b by omega]
    have bound : a-L+(L+15+e) ≤ D := by omega
    exact at_date hf hg h bound
      (pulse_word u f0 aa bound (by omega) cf (by omega))
      (pulse_word v g0 bb bound (by omega) whole (by omega))
  have shortG (L : Nat) (hl : L+e ≤ 38) : Clean (col G) (a-L) L := by
    intro i l r
    exact isolated v db (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases sixOff : e = 6
  · by_cases cg : Clean (col G) (a-38) 38
    · have m := packet 38 (by decide) (by decide) (by decide) cg
      rw [sixOff] at m
      exact lead_sound (by decide : 0 < 19) m plan6 0 _ _ (start _ 19) (start _ 19) six
    have black : col G (a-38) = true := by
      cases z : col G (a-38) with
      | true => rfl
      | false =>
        exfalso
        apply cg
        intro j l r dj
        have ca : Clean (col G) (a-38) (j-(a-38)) := by
          intro i li ri
          exact isolated v dj (by omega) (by omega) (by omega) (by omega) (by omega)
        have cb : Clean (col G) (j+1) (a-(j+1)) := by
          intro i li ri
          exact isolated v dj (by omega) (by omega) (by omega) (by omega) (by omega)
        have za := even_white v (by omega) (by omega) ca z dj.1
        have zb := even_white v (by omega) (by omega) cb dj.2 (before.symm.trans da.1)
        omega
    have leadF (j : Nat) (hj : j ≤ 5) : col F (a-38+j) = oddBit j := by
      rw [alternates u (by omega) (leftF 38 (by decide)) j (by omega),
          whiteF 38 (by decide) (by decide)]
      simp
    have live := warm_live hf hg v h (by omega) black leadF
    rw [show a-38+6 = a-32 by omega] at live
    have m := packet 32 (by decide) (by decide) (by decide) (shortG 32 (by omega))
    rw [sixOff] at m
    exact lead_sound (by decide : 0 < 19) m plan6w 0 _ _ live (start _ 19) sixWarm
  have m := packet 30 (by decide) (by decide) (by decide) (shortG 30 (by omega))
  rcases off with eq | eq | eq | eq <;> rw [eq] at m
  · exact lead_sound (by decide : 0 < 5) m plan2 0 _ _ (start _ 5) (start _ 5) two
  · exact lead_sound (by decide : 0 < 10) m plan4 0 _ _ (start _ 10) (start _ 10) four
  · exact sixOff eq
  · exact lead_sound (by decide : 0 < 15) m plan8 0 _ _ (start _ 15) (start _ 15) eight

/-- Two independent histories with equal initial western words of depth D
and sparse center windows through D agree at each interior center date. -/
theorem local_center_recovery {F G : Film} (hf : IsR30 F) (hg : IsR30 G)
    {D : Nat} (u : Sparse (fun i => F i 0) D) (v : Sparse (fun i => G i 0) D)
    (w : Recurrent.Prefix (Visibility.west F) (Visibility.west G) D)
    {t : Nat} (lo : 49 ≤ t) (hi : t+49 < D) : F t 0 = G t 0 := by
  change Sparse (col F) D at u
  change Sparse (col G) D at v
  change col F t = col G t
  apply Classical.byContradiction
  intro ne
  have h := heads hf hg u v w
  obtain ⟨a,al,ar,da⟩ :=
    find_double hf hg u v h (s := t-9) (by omega) (by omega) (by omega) ne
  obtain ⟨b,bl,br,db⟩ :=
    find_double hf hg u v h (s := t) (by omega) (by omega) (by omega) ne
  rcases da with fa | ga <;> rcases db with fb | gb
  · have := u.2 a b (by omega) (by omega) fa fb; omega
  · exact oriented hf hg u v h lo hi ne al (by omega) bl br fa gb
  · exact oriented hg hf v u (fun i l => (h i l).symm) lo hi (Ne.symm ne)
      al (by omega) bl br ga fb
  · have := v.2 a b (by omega) (by omega) ga gb; omega

/-! ## Periodic windows -/

/-- The least positive time period is p. -/
def Primitive (w : Nat → Bool) (p : Nat) : Prop :=
  0 < p ∧ (∀ i, w (i+p) = w i) ∧
  ∀ q : Nat, 0 < q → (∀ i, w (i+q) = w i) → p ≤ q

private theorem sparse_read {w f : Nat → Bool} {D s : Nat}
    (hw : ∀ n, Sparse w n) (r : ∀ i ≤ D, f i = w (s+i)) : Sparse f D := by
  have a := hw (s+D)
  have transfer (i : Nat) (hi : i < D) (d : Double f i) : Double w (s+i) := by
    unfold Double at d ⊢
    rw [r i (by omega), r (i+1) (by omega), ← Nat.add_assoc] at d
    exact d
  constructor
  · intro i hi h
    rw [r i (by omega)] at h
    rw [r (i+1) (by omega), ← Nat.add_assoc]
    exact a.1 (s+i) (by omega) h
  · intro i j ij jd di dj
    have := a.2 (s+i) (s+j) (by omega) (by omega)
      (transfer i (by omega) di) (transfer j jd dj)
    omega

private theorem divide {w : Nat → Bool} {p s d : Nat} (prim : Primitive w p)
    (block : ∀ i < p, w (s+i+d) = w (s+i)) : p ∣ d := by
  obtain ⟨hp,per,least⟩ := prim
  have red (a i : Nat) : w (a+i) = w (a+i%p) := by
    have v : ∀ j, w (a+(j+p)) = w (a+j) := by
      intro j; rw [← Nat.add_assoc, per]
    exact periodic_mod (f := fun j => w (a+j)) v i
  have tail (j : Nat) : w (s+j+d) = w (s+j) := by
    rw [show s+j+d = s+d+j by omega, red (s+d) j, red s j,
      show s+d+j%p = s+j%p+d by omega]
    exact block _ (Nat.mod_lt j hp)
  have small : ∀ i, w (i+d%p) = w i := by
    intro i
    have big : s ≤ i+p*s := by
      have : 1*s ≤ p*s := Nat.mul_le_mul_right s hp
      rw [Nat.one_mul] at this
      omega
    have v := tail (i+p*s-s)
    rw [show s+(i+p*s-s) = i+p*s by omega,
        show i+p*s+d = i+d+p*s by omega,
        Rule30FiniteClockCertificate.periodic_add_mul per,
        Rule30FiniteClockCertificate.periodic_add_mul per] at v
    rw [← red i d]
    exact v
  apply Nat.dvd_of_mod_eq_zero
  have := Nat.mod_lt d hp
  by_cases pos : 0 < d%p
  · have := least _ pos small; omega
  · omega

/-- Two windows in independent histories following the same primitive
clock recover its phase from p+98 initial western cells. Here s ≤ t
are the starting phases, and the histories start at their own date zero. -/
theorem periodic_recovery {w : Nat → Bool} {p s t : Nat}
    (prim : Primitive w p) (hw : ∀ n, Sparse w n) (st : s ≤ t)
    {F G : Film} (hf : IsR30 F) (hg : IsR30 G)
    (a : ∀ i ≤ p+98, F i 0 = w (s+i)) (b : ∀ i ≤ p+98, G i 0 = w (t+i))
    (west : Recurrent.Prefix (Visibility.west F) (Visibility.west G) (p+98)) :
    p ∣ t-s := by
  have fa : Sparse (col F) (p+98) := sparse_read hw (s := s) a
  have gb : Sparse (col G) (p+98) := sparse_read hw (s := t) b
  apply divide prim (s := s+49)
  intro i hi
  have h := local_center_recovery hf hg fa gb west (t := 49+i) (by omega) (by omega)
  rw [a (49+i) (by omega), b (49+i) (by omega)] at h
  rw [show s+49+i+(t-s) = t+(49+i) by omega, Nat.add_assoc s 49 i]
  exact h.symm

/-- One doubled zero followed by alternating letters in each odd period. -/
def oneDouble (p i : Nat) : Bool := decide (0 < i%p ∧ (i%p)%2 = 0)

/-- Every odd period at least 39 has a primitive clock in the class. -/
theorem infinite_family (p : Nat) (hp : 39 ≤ p) (odd : p%2 = 1) :
    Primitive (oneDouble p) p ∧ ∀ n, Sparse (oneDouble p) n := by
  have nxt (i : Nat) : (i+1)%p = if i%p+1 = p then 0 else i%p+1 := by
    have lt := Nat.mod_lt i (show 0 < p by omega)
    rw [← Nat.mod_add_mod i p 1]
    split
    · rename_i h; rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have loc (i : Nat) : Double (oneDouble p) i → i%p = 0 := by
    intro h
    unfold Double oneDouble at h
    rw [nxt] at h
    split at h <;> simp only [decide_eq_false_iff_not] at h <;> omega
  have initial : Double (oneDouble p) 0 := by
    simp [Double, oneDouble, Nat.mod_eq_of_lt (show 1 < p by omega)]
  constructor
  · refine ⟨by omega, ?_, ?_⟩
    · intro i; simp [oneDouble, Nat.add_mod_right]
    · intro q pos per
      have pair : Double (oneDouble p) q := by
        have h0 := per 0
        have h1 := per 1
        rw [Nat.zero_add] at h0
        rw [Nat.add_comm 1 q] at h1
        exact ⟨h0.trans initial.1, h1.trans initial.2⟩
      have z := loc q pair
      by_cases lt : q < p
      · rw [Nat.mod_eq_of_lt lt] at z; omega
      · omega
  · intro n
    constructor
    · intro i _ hi
      unfold oneDouble at hi ⊢
      rw [nxt]
      split <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hi ⊢ <;> omega
    · intro i j ij _ di dj
      have delta : p ∣ j-i := Nat.dvd_sub (Nat.dvd_of_mod_eq_zero (loc j dj))
        (Nat.dvd_of_mod_eq_zero (loc i di))
      have := Nat.le_of_dvd (show 0 < j-i by omega) delta
      omega

/-- No integer greater than one divides all return lags at any fixed
depth on any tail of the singleton. This hypothesis is open. -/
def AllReturns : Prop :=
  ∀ D T g : Nat, 1 < g → ∃ s t : Nat, T ≤ s ∧ s < t ∧
    Recurrent.Prefix (Recurrent.west s) (Recurrent.west t) D ∧ ¬ g ∣ t-s

private theorem least_period {w : Nat → Bool} (p : Nat) :
    0 < p → (∀ i, w (i+p) = w i) → ∃ q, Primitive w q := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro pos per
    by_cases small : ∃ q : Nat, q < p ∧ 0 < q ∧ ∀ i, w (i+q) = w i
    · obtain ⟨q,lt,hq,v⟩ := small
      exact ih q lt hq v
    · refine ⟨p,pos,per,?_⟩
      intro q hq v
      exact Nat.le_of_not_gt (fun lt => small ⟨q,lt,hq,v⟩)

/-- Conditional exclusion of every periodic clock in the class on any
tail of the singleton center. The supplied period need not be least. -/
theorem no_sparse_clock_of_returns (ret : AllReturns) {w : Nat → Bool}
    (hw : ∀ n, Sparse w n) {p : Nat} (hp : 0 < p) (per : ∀ i, w (i+p) = w i) :
    ¬ ∃ T : Nat, ∀ i, Rule30Prize.center (T+i) = w i := by
  rintro ⟨T,eq⟩
  obtain ⟨q,prim⟩ := least_period (w := w) p hp per
  have large : 1 < q := by
    have pos := prim.1
    by_cases one : q = 1
    · subst q
      have u : w 1 = w 0 := prim.2.1 0
      have v : w 2 = w 1 := prim.2.1 1
      cases z : w 0 with
      | true =>
        have bad := (hw 2).1 0 (by decide) z
        change w 1 = false at bad
        rw [u,z] at bad
        contradiction
      | false =>
        have f : w 1 = false := u.trans z
        have g : w 2 = false := v.trans f
        have := (hw 2).2 0 1 (by decide) (by decide) ⟨z,f⟩ ⟨f,g⟩
        omega
    · omega
  obtain ⟨s,t,ts,st,wds,miss⟩ := ret (q+98) T q large
  have reads (u : Nat) (hu : T ≤ u) : ∀ i ≤ q+98, shift cell u i 0 = w (u-T+i) := by
    intro i _
    change Rule30Prize.center (u+i) = _
    rw [show u+i = T+(u-T+i) by omega]
    exact eq _
  have div := periodic_recovery prim hw (s := s-T) (t := t-T) (by omega)
    (shift_rule SeedFamilies.physical s) (shift_rule SeedFamilies.physical t)
    (reads s ts) (reads t (by omega)) wds
  rw [show t-T-(s-T) = t-s by omega] at div
  exact miss div

/-! ## Spacing 37 fails even at margin 54 -/

open Rule30StripCertificates (allBelow allBelow_spec)

private def sampleX : Nat := 0x4cfbac9cd50306700fefd275bcfc227e9e5
private def sampleY : Nat := 0xf43c9cd50306700fefd275bcfc227e9e5

private def sample (r : Nat) (i : Int) := r.testBit (i+109).toNat

private def roll (r : Nat) : Nat → Nat
  | 0 => r
  | t+1 =>
    let v := roll r t
    (v <<< 1) ^^^ (v ||| (v >>> 1))

private theorem roll_bit (r t k : Nat) (hk : 1 ≤ k) :
    (roll r (t+1)).testBit k =
    ((roll r t).testBit (k-1) ^^ ((roll r t).testBit k || (roll r t).testBit (k+1))) := by
  rw [roll]
  simp [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    hk, Nat.add_comm]

private theorem cone (r : Nat) (t : Nat) (k : Nat) (h : t ≤ k) :
    evol (sample r) t ((k:Int)-109) = (roll r t).testBit k := by
  induction t generalizing k with
  | zero =>
    change r.testBit (((k:Int)-109)+109).toNat = r.testBit k
    rw [show (((k:Int)-109)+109).toNat = k by omega]
  | succ t ih =>
    rw [evol, roll_bit r t k (by omega)]
    rw [show (k:Int)-109-1 = ((k-1 : Nat):Int)-109 by omega,
        show (k:Int)-109+1 = ((k+1 : Nat):Int)-109 by omega,
        ih (k-1) (by omega), ih k (by omega), ih (k+1) (by omega)] <;> rfl

private def centerBit (r t : Nat) := (roll r t).testBit 109

private theorem read_sample (r t : Nat) (h : t ≤ 109) :
    evol (sample r) t 0 = centerBit r t := cone r t 109 h

private def inspectPair (r m i : Nat) : Bool :=
  decide ((centerBit r i = true → centerBit r (i+1) = false) ∧
    (centerBit r i = false → centerBit r (i+1) = false → i = 16 ∨ i = m ∨ i = 96))

private theorem sample_spacing (r m : Nat) (hm : m = 53 ∨ m = 59)
    (test : allBelow (inspectPair r m) 109 = true) :
    Spaced 37 (fun t => evol (sample r) t 0) 109 := by
  have facts (i : Nat) (hi : i < 109) :
      (evol (sample r) i 0 = true → evol (sample r) (i+1) 0 = false) ∧
      (evol (sample r) i 0 = false → evol (sample r) (i+1) 0 = false →
        i = 16 ∨ i = m ∨ i = 96) := by
    rw [read_sample r i (by omega), read_sample r (i+1) (by omega)]
    have hit := allBelow_spec test i hi
    unfold inspectPair at hit
    exact of_decide_eq_true hit
  constructor
  · intro i hi; exact (facts i hi).1
  · intro i j ij jd di dj
    have li := (facts i (by omega)).2 di.1 di.2
    have lj := (facts j jd).2 dj.1 dj.2
    omega

/-- At the original margin 49 the spacing 38 is optimal. The two
spacing-37 windows even disagree at the midpoint of 109 edges. -/
theorem fixed_margin_sharp :
    ∃ x y : Int → Bool, (∀ p, p < 0 → x p = y p) ∧
      Spaced 37 (fun i => evol x i 0) 109 ∧ Spaced 37 (fun i => evol y i 0) 109 ∧
      evol x 54 0 ≠ evol y 54 0 := by
  refine ⟨sample sampleX, sample sampleY, ?_, ?_, ?_, ?_⟩
  · have eq : allBelow (fun k => decide (sampleX.testBit k = sampleY.testBit k)) 109 =
        true := by decide +kernel
    intro p hp
    exact of_decide_eq_true (allBelow_spec eq (p+109).toNat (by omega))
  · exact sample_spacing sampleX 53 (.inl rfl) (by decide +kernel)
  · exact sample_spacing sampleY 59 (.inr rfl) (by decide +kernel)
  · rw [read_sample sampleX 54 (by decide), read_sample sampleY 54 (by decide)]
    decide +kernel

end Ruliology.CellularAutomata.Rule30LocalCenterRecovery
