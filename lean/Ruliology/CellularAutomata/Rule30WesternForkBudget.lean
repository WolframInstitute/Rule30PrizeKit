module

public import Std
public import Ruliology.CellularAutomata.Rule30WesternReferences

@[expose] public section

/-!
# Rule 30: western fork budget under eventual alternation

A finite prefix-tree consequence of the forbidden western quartet in
Gareth Herbert's `Rule30WesternReferences` (`SeedBudget.no_alternation`).
A binary language with at least 17 six-bit extensions of one prefix
contains a reference and three first departures at depths `d`, `d+2`, `d+4`
for `d` equal to the prefix depth or one greater (`quartet_of_seventeen`).
Hence, under eventual alternation from tick `T`, a western prefix of length
at least 14 has at most 16 six-bit extensions among the western words seen at
ages `≥ T+70` (`late_extension_budget`), and seventeen extensions after every
cutoff exclude alternation (`no_alternation_of_late_seventeen`).
-/

namespace Ruliology.CellularAutomata.Rule30WesternForkBudget

inductive Trie
  | dead
  | leaf
  | node (l r : Trie)
deriving DecidableEq

def mass : Trie → Nat
  | .dead => 0
  | .leaf => 1
  | .node l r => mass l + mass r

def fork (l r : Trie) : Bool := decide (0 < mass l ∧ 0 < mass r)

abbrev Trace := List Bool × List Bool

def traces : Trie → List Trace
  | .dead => []
  | .leaf => [([],[])]
  | .node l r =>
    ((traces l).map (fun p => (false::p.1, fork l r::p.2))) ++
    ((traces r).map (fun p => (true::p.1, fork l r::p.2)))

theorem mass_traces (t : Trie) : mass t = (traces t).length := by
  induction t <;> simp_all [mass,traces]

def cost : List Bool → Nat
  | [] => 0
  | b::w => (if b then 1 else 0)+cost w

/-- A binary tree with at most k genuine decisions on each root-to-leaf
path has no more than 2^k leaves, regardless of unary nodes. -/
theorem mass_le (t : Trie) (k : Nat)
    (h : ∀ p ∈ traces t, cost p.2 ≤ k) : mass t ≤ 2^k := by
  induction t generalizing k with
  | dead => simp [mass]
  | leaf => exact Nat.two_pow_pos k
  | node l r ihl ihr =>
    have hl (p : Trace) (hp : p ∈ traces l) :
        cost (fork l r::p.2) ≤ k :=
      h (false::p.1,fork l r::p.2) (by simp only [traces,List.mem_append,List.mem_map]; exact Or.inl ⟨p,hp,rfl⟩)
    have hr (p : Trace) (hp : p ∈ traces r) :
        cost (fork l r::p.2) ≤ k :=
      h (true::p.1,fork l r::p.2) (by simp only [traces,List.mem_append,List.mem_map]; exact Or.inr ⟨p,hp,rfl⟩)
    by_cases hz : mass l = 0
    · simpa [mass,hz] using ihr k (fun p hp => by simpa [cost,fork,hz] using hr p hp)
    by_cases hw : mass r = 0
    · simpa [mass,hw] using ihl k (fun p hp => by simpa [cost,fork,hw] using hl p hp)
    have F : fork l r = true := by simp [fork,show 0<mass l by omega,show 0<mass r by omega]
    have hn : k>0 := by
      cases eq : traces l with
      | nil =>
        have e := mass_traces l
        simp [eq] at e
        contradiction
      | cons p ps =>
        have e := hl p (by simp [eq])
        simp [F,cost] at e
        omega
    have L := ihl (k-1) (fun p hp => by have e := hl p hp; simp [F,cost] at e; omega)
    have R := ihr (k-1) (fun p hp => by have e := hr p hp; simp [F,cost] at e; omega)
    change mass l+mass r ≤ 2^k
    rw [show k=k-1+1 by omega,Nat.pow_succ]
    omega

def build (p : List Bool → Bool) : Nat → Trie
  | 0 => if p [] then .leaf else .dead
  | n+1 => .node (build (fun w => p (false::w)) n) (build (fun w => p (true::w)) n)

theorem sound (p : List Bool → Bool) (n : Nat) (w flags : List Bool)
    (h : (w,flags) ∈ traces (build p n)) :
    p w = true ∧ w.length=n ∧ flags.length=n := by
  induction n generalizing p w flags with
  | zero =>
    cases h0 : p [] <;> simp [build,h0,traces] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨h0,rfl,rfl⟩
  | succ n ih =>
    simp only [build,traces,List.mem_append,List.mem_map] at h
    rcases h with ⟨⟨w',f'⟩,hp,he⟩ | ⟨⟨w',f'⟩,hp,he⟩ <;>
      injection he with ew ef <;> subst w <;> subst flags
    · obtain ⟨a,b,c⟩ := ih _ _ _ hp
      exact ⟨a,by simp [b],by simp [c]⟩
    · obtain ⟨a,b,c⟩ := ih _ _ _ hp
      exact ⟨a,by simp [b],by simp [c]⟩

theorem complete (p : List Bool → Bool) (n : Nat) (w : List Bool)
    (hl : w.length=n) (h : p w=true) : ∃ f, (w,f)∈traces (build p n) := by
  induction n generalizing p w with
  | zero =>
    have e : w=[] := List.length_eq_zero_iff.mp hl
    subst w
    exact ⟨[],by simp [build,h,traces]⟩
  | succ n ih =>
    cases w with
    | nil => simp at hl
    | cons b w =>
      have W : w.length=n := by simpa using hl
      cases b
      · obtain ⟨f,hf⟩ := ih (fun w => p (false::w)) w W h
        refine ⟨fork (build (fun w => p (false::w)) n) (build (fun w => p (true::w)) n)::f,?_⟩
        simp only [build,traces,List.mem_append,List.mem_map]
        exact Or.inl ⟨(w,f),hf,rfl⟩
      · obtain ⟨f,hf⟩ := ih (fun w => p (true::w)) w W h
        refine ⟨fork (build (fun w => p (false::w)) n) (build (fun w => p (true::w)) n)::f,?_⟩
        simp only [build,traces,List.mem_append,List.mem_map]
        exact Or.inr ⟨(w,f),hf,rfl⟩

def Departure (u v : List Bool) (d : Nat) : Prop :=
  (∀ i < d, u[i]? = v[i]?) ∧ u[d]? ≠ v[d]?

theorem fork_gives_departure (p : List Bool → Bool) (n : Nat) (w flags : List Bool)
    (h : (w,flags) ∈ traces (build p n)) (d : Nat) (hd : flags[d]? = some true) :
    ∃ v, p v=true ∧ v.length=n ∧ Departure v w d := by
  induction n generalizing p w flags d with
  | zero =>
    have e := (sound p 0 w flags h).2.2
    have ef : flags=[] := List.length_eq_zero_iff.mp e
    simp [ef] at hd
  | succ n ih =>
    simp only [build,traces,List.mem_append,List.mem_map] at h
    rcases h with ⟨⟨w',f'⟩,hp,he⟩ | ⟨⟨w',f'⟩,hp,he⟩ <;>
      injection he with ew ef <;> subst w <;> subst flags
    · cases d with
      | zero =>
        change some (fork (build (fun w => p (false::w)) n) (build (fun w => p (true::w)) n)) = _ at hd
        have E := Option.some.inj hd
        have H := (of_decide_eq_true E).2
        rw [mass_traces] at H
        cases hh : traces (build (fun w => p (true::w)) n) with
        | nil => simp [hh] at H
        | cons a rest =>
          have ha : a ∈ traces (build (fun w => p (true::w)) n) := by simp [hh]
          obtain ⟨a1,a2,_⟩ := sound _ _ _ _ ha
          exact ⟨true::a.1,a1,by simp [a2],by simp [Departure]⟩
      | succ d =>
        obtain ⟨v,hv,hl,eq,ne⟩ := ih (fun w => p (false::w)) w' f' hp d (by simpa using hd)
        refine ⟨false::v,hv,by simp [hl],?_,by simpa using ne⟩
        intro i hi
        cases i with
        | zero => rfl
        | succ i => exact eq i (by omega)
    · cases d with
      | zero =>
        change some (fork (build (fun w => p (false::w)) n) (build (fun w => p (true::w)) n)) = _ at hd
        have E := Option.some.inj hd
        have H := (of_decide_eq_true E).1
        rw [mass_traces] at H
        cases hh : traces (build (fun w => p (false::w)) n) with
        | nil => simp [hh] at H
        | cons a rest =>
          have ha : a ∈ traces (build (fun w => p (false::w)) n) := by simp [hh]
          obtain ⟨a1,a2,_⟩ := sound _ _ _ _ ha
          exact ⟨false::a.1,a1,by simp [a2],by simp [Departure]⟩
      | succ d =>
        obtain ⟨v,hv,hl,eq,ne⟩ := ih (fun w => p (true::w)) w' f' hp d (by simpa using hd)
        refine ⟨true::v,hv,by simp [hl],?_,by simpa using ne⟩
        intro i hi
        cases i with
        | zero => rfl
        | succ i => exact eq i (by omega)

theorem six_flags (f : List Bool) (h : f.length=6) (z : 4<cost f) :
    ∃ d ≤ 1, f[d]? = some true ∧ f[d+2]? = some true ∧ f[d+4]? = some true := by
  have E : ∀ a b c d e f : Bool, 4<cost [a,b,c,d,e,f] →
      (a=true ∧ c=true ∧ e=true) ∨ (b=true ∧ d=true ∧ f=true) := by decide +kernel
  rcases f with _ | ⟨a,f⟩
  · simp at h
  rcases f with _ | ⟨b,f⟩
  · simp at h
  rcases f with _ | ⟨c,f⟩
  · simp at h
  rcases f with _ | ⟨d,f⟩
  · simp at h
  rcases f with _ | ⟨e,f⟩
  · simp at h
  rcases f with _ | ⟨g,f⟩
  · simp at h
  have H : f=[] := List.length_eq_zero_iff.mp (by simpa using h)
  subst f
  rcases E _ _ _ _ _ _ z with ⟨a,c,e⟩ | ⟨b,d,g⟩
  · exact ⟨0,by decide,by simpa using a,by simpa using c,by simpa using e⟩
  · exact ⟨1,by decide,by simpa using b,by simpa using d,by simpa using g⟩

/-- More than sixteen six-bit continuations force three same-parity
first departures from a single realized reference. -/
theorem quartet_of_seventeen (p : List Bool → Bool) (h : 16 < mass (build p 6)) :
    ∃ w d, d≤1 ∧ p w=true ∧ w.length=6 ∧
      ∃ a b c, p a=true ∧ p b=true ∧ p c=true ∧
        a.length=6 ∧ b.length=6 ∧ c.length=6 ∧
        Departure a w d ∧ Departure b w (d+2) ∧ Departure c w (d+4) := by
  classical
  have H : ∃ w f, (w,f) ∈ traces (build p 6) ∧ 4 < cost f := by
    apply Classical.byContradiction
    intro hn
    have e := mass_le (build p 6) 4 (fun v hv => by
      apply Nat.le_of_not_gt
      intro hk
      exact hn ⟨v.1,v.2,hv,hk⟩)
    exact (Nat.not_lt_of_ge e) h
  obtain ⟨w,f,hm,hf⟩ := H
  obtain ⟨hw,hl,fl⟩ := sound p 6 w f hm
  obtain ⟨d,hd,h0,h1,h2⟩ := six_flags f fl hf
  obtain ⟨a,ap,al,ad⟩ := fork_gives_departure p 6 w f hm d h0
  obtain ⟨b,bp,bl,bd⟩ := fork_gives_departure p 6 w f hm (d+2) h1
  obtain ⟨c,cp,cl,cd⟩ := fork_gives_departure p 6 w f hm (d+4) h2
  exact ⟨w,d,hd,hw,hl,a,b,c,ap,bp,cp,al,bl,cl,ad,bd,cd⟩

theorem words_nodup (t : Trie) : ((traces t).map Prod.fst).Nodup := by
  induction t with
  | dead => simp [traces]
  | leaf => simp [traces]
  | node l r ihl ihr =>
    simp only [traces,List.map_append,List.map_map,Function.comp_def,List.nodup_append]
    refine ⟨?_,?_,?_⟩
    · have h := List.pairwise_map.mp ihl
      apply List.pairwise_map.mpr
      exact h.imp (fun ne eq => ne (List.cons.inj eq).2)
    · have h := List.pairwise_map.mp ihr
      apply List.pairwise_map.mpr
      exact h.imp (fun ne eq => ne (List.cons.inj eq).2)
    · intro a ha b hb
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      simp

theorem words_exact (p : List Bool → Bool) (n : Nat) (w : List Bool) :
    w ∈ (traces (build p n)).map Prod.fst ↔ p w=true ∧ w.length=n := by
  constructor
  · intro h
    obtain ⟨⟨v,f⟩,hv,rfl⟩ := List.mem_map.mp h
    exact ⟨(sound p n v f hv).1,(sound p n v f hv).2.1⟩
  · rintro ⟨hp,hl⟩
    obtain ⟨f,hf⟩ := complete p n w hl hp
    exact List.mem_map.mpr ⟨(w,f),hf,rfl⟩

/-- The bound sixteen is sharp as a statement about binary prefix trees:
fix the last two bits, and leave the first four unconstrained. -/
theorem sharp_binary_example :
    mass (build (fun w => (w[4]? == some false) && (w[5]? == some false)) 6) = 16 := by
  decide +kernel

open Rule30WesternReferences
open Recurrent (west Prefix Word)

def sixAt (age depth : Nat) : List Bool :=
  (List.range 6).map (fun n => west age (depth+n))

/-- The suffixes of length six realized at late ages after a given prefix. -/
noncomputable def continuations (A D : Nat) (r : Word) (w : List Bool) : Bool := by
  classical
  exact decide (∃ t ≥ A, Prefix (west t) r D ∧ sixAt t D = w)

theorem continuation_iff {A D : Nat} {r : Word} {w : List Bool} :
    continuations A D r w = true ↔ ∃ t ≥ A, Prefix (west t) r D ∧ sixAt t D = w := by
  classical
  simp [continuations]

theorem sixAt_bit (s D j : Nat) (hj : j<6) :
    (sixAt s D)[j]? = some (west s (D+j)) := by
  simp [sixAt,hj]

private theorem lift_departure {D s t e : Nat} {r : Word}
    (hs : Prefix (west s) r D) (ht : Prefix (west t) r D) (he : e<6)
    (h : Departure (sixAt s D) (sixAt t D) e) :
    Recurrent.Departure (west s) (west t) (D+e) := by
  constructor
  · intro j hj
    by_cases H : j < D
    · exact (hs j H).trans (ht j H).symm
    · have E := h.1 (j-D) (by omega)
      rw [sixAt_bit _ _ _ (by omega),sixAt_bit _ _ _ (by omega),
        show D+(j-D)=j by omega] at E
      exact Option.some.inj E
  · intro E
    apply h.2
    rw [sixAt_bit _ _ _ he,sixAt_bit _ _ _ he,E]

theorem seed_quartet {A D : Nat} (hD : 14≤D) {r : Word}
    (h : 16 < mass (build (continuations A D r) 6)) :
    ∃ d ≥ 14, ∃ s ≥ A, ∃ t ≥ A, ∃ u ≥ A, ∃ v ≥ A,
      Recurrent.Departure (west s) (west v) d ∧
      Recurrent.Departure (west t) (west v) (d+2) ∧
      Recurrent.Departure (west u) (west v) (d+4) := by
  obtain ⟨w,e,he,hw,_,a,b,c,ha,hb,hc,_,_,_,da,db,dc⟩ :=
    quartet_of_seventeen (continuations A D r) h
  obtain ⟨s,hs,sp,rfl⟩ := continuation_iff.mp ha
  obtain ⟨t,ht,tp,rfl⟩ := continuation_iff.mp hb
  obtain ⟨u,hu,up,rfl⟩ := continuation_iff.mp hc
  obtain ⟨v,hv,vp,rfl⟩ := continuation_iff.mp hw
  refine ⟨D+e,by omega,s,hs,t,ht,u,hu,v,hv, lift_departure sp vp (by omega) da, ?_, ?_⟩
  · simpa only [Nat.add_assoc] using lift_departure tp vp (show e+2<6 by omega) db
  · simpa only [Nat.add_assoc] using lift_departure up vp (show e+4<6 by omega) dc

/-- At every depth at least fourteen, any given late western prefix
of a singleton with eventually alternating centre has at most sixteen
distinct six-bit extensions. -/
theorem late_extension_budget {T A D : Nat} (alt : Rule30AlternatingArrivals.AltCenter T)
    (hA : T+70≤A) (hD : 14≤D) (r : Word) :
    mass (build (continuations A D r) 6) ≤ 16 := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨d,hd,s,hs,t,ht,u,hu,v,hv,da,db,dc⟩ := seed_quartet hD h
  exact SeedBudget.exclude alt hd (by omega) (by omega) (by omega) (by omega)
    da db dc (fun _ _ => rfl)

/-- To rule out eventual alternation, it suffices to find seventeen
six-bit continuations of a single late prefix after every age cutoff. -/
theorem no_alternation_of_late_seventeen
    (h : ∀ A, ∃ D ≥ 14, ∃ r : Word, 16 < mass (build (continuations A D r) 6)) :
    ¬ ∃ T, Rule30AlternatingArrivals.AltCenter T := by
  rintro ⟨T,alt⟩
  obtain ⟨D,hD,r,hr⟩ := h (T+70)
  exact (Nat.not_lt_of_ge (late_extension_budget alt (by omega) hD r)) hr

end Ruliology.CellularAutomata.Rule30WesternForkBudget
#print axioms Ruliology.CellularAutomata.Rule30WesternForkBudget.quartet_of_seventeen

#print axioms Ruliology.CellularAutomata.Rule30WesternForkBudget.late_extension_budget
#print axioms Ruliology.CellularAutomata.Rule30WesternForkBudget.no_alternation_of_late_seventeen
