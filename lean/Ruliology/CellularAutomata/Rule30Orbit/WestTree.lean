module

public import Ruliology.CellularAutomata.Rule30DrivenLeftComplexity
public import Ruliology.CellularAutomata.Rule30HorizontalDiversityBounds
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Rule 30 orbit comparisons — WestTree

Bound the depth of four-way western trees under periodicity by propagating
first disagreements. Relate packed finite-row evolution to the actual seed.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.Burst
open Rule30HorizontalDiversity

/-- For late ages each fixed centered base word admits at most B
extensions, with one common extension length N. -/
def LocalCap (A W N B : Nat) :=
  ∀ w, W≤w → ∃ f : List Bool → List (List Bool),
    (∀ x, (f x).length ≤ B) ∧ (∀ t, A≤t → row (w+N) t ∈ f (row w t))

private theorem total (L : List (List Bool)) {B : Nat} (f : List Bool → List (List Bool))
    (hf : ∀ x, (f x).length ≤ B) :
    (L.flatMap f).length ≤ B * L.length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have := hf x
    omega

theorem local_to_global {A W N B : Nat} (cap : LocalCap A W N B) {w : Nat} (hw : W≤w) :
    H (w+N) ≤ A + B * H w := by
  obtain ⟨f,size,cover⟩ := cap w hw
  let L := (List.range A).map (row (w+N)) ++ (language w).flatMap f
  have hL : ∀ t, row (w+N) t ∈ L := by
    intro t
    by_cases early : t<A
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨t,List.mem_range.mpr early,rfl⟩)
    · exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨row w t,mem_language.mpr ⟨t,rfl⟩,cover t (by omega)⟩)
  apply Nat.le_trans (count_le_cover hL)
  unfold L
  rw [List.length_append,List.length_map,List.length_range]
  exact Nat.add_le_add_left (total (language w) f size) _

def Bursts (N K : Nat) := ∀ L, ∃ w, L≤w ∧ K*H w ≤ H (w+N)

theorem incompatibility {A W N B K : Nat} (cap : LocalCap A W N B)
    (small : B<K) (often : Bursts N K) : False := by
  obtain ⟨w,hw,large⟩ := often (A+W)
  have edge := linear_vocabulary_lower w
  have upper := local_to_global cap (w:=w) (by omega)
  have gap := Nat.mul_le_mul_right (H w) (show B+1≤K from small)
  rw [Nat.add_mul,Nat.one_mul] at gap
  omega

theorem old_implies_bursts {T : Nat} (grow : ∀ w, T≤w → 2*H w ≤ H (w+150)) (n : Nat) :
    Bursts (150*n) (2^n) := by
  intro L
  refine ⟨T+L,by omega,?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,Nat.pow_succ,Nat.mul_comm (2^n),Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 ih) (grow _ (by omega))

def budget : Nat := 6352218117319740568279712218659550518085928864285770155438878720878712986556624588638814560734868137966683518109466739747054136596435262538102324441163172457113964493268495549571367297238321177595315426633149661891179537482622299373884

/-- The number in budget is an input. Its computation and the application
of the resulting local cap to the marker language are separate. -/
theorem test {A : Nat} (cap : LocalCap A 45 117000 budget)
    (often : Bursts 117000 (2^780)) : False :=
  incompatibility cap (by decide +kernel) often

end Ruliology.CellularAutomata.Rule30Orbit.Burst

namespace Ruliology.CellularAutomata.Rule30Orbit.Coupled
open Rule30Jen

def unpack (z o : Nat) (p : Int) : Bool :=
  if 0 ≤ (o:Int)+p then z.testBit ((o:Int)+p).toNat else false

def tick (z : Nat) := (z <<< 2) ^^^ ((z <<< 1) ||| z)

def evolve (a : Int → Bool) : Nat → Int → Bool
  | 0 => a
  | t+1 => fun p => rule (evolve a t (p-1)) (evolve a t p) (evolve a t (p+1))

theorem tick_sound (z o : Nat) (p : Int) :
    unpack (tick z) (o+1) p =
      rule (unpack z o (p-1)) (unpack z o p) (unpack z o (p+1)) := by
  unfold unpack tick rule
  simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, Int.natCast_add, Int.natCast_one]
  have h1 : ((o:Int)+1+p).toNat-1 = ((o:Int)+p).toNat := by omega
  have h2 : ((o:Int)+1+p).toNat-2 = ((o:Int)+(p-1)).toNat := by omega
  have h3 : ((o:Int)+1+p).toNat = ((o:Int)+(p+1)).toNat := by omega
  rw [h1,h2]
  by_cases h : 0 ≤ (o:Int)+1+p
  · rw [ite_eq_left h, ite_eq_left (by omega : 0 ≤ (o:Int)+(p+1)), h3]
    by_cases j : 0 ≤ (o:Int)+(p-1)
    · simp [j, show 0 ≤ (o:Int)+p by omega, show 2 ≤ ((o:Int)+(p+1)).toNat by omega,
        show 1 ≤ ((o:Int)+(p+1)).toNat by omega]
    · by_cases k : 0 ≤ (o:Int)+p
      · simp [j,k,show ((o:Int)+(p+1)).toNat = 1 by omega]
      · simp [j,k,show ((o:Int)+(p+1)).toNat = 0 by omega]
  · simp [h,show ¬ 0 ≤ (o:Int)+(p-1) by omega,show ¬ 0 ≤ (o:Int)+p by omega,
      show ¬ 0 ≤ (o:Int)+(p+1) by omega]

def run (z : Nat) : Nat → Nat
  | 0 => z
  | t+1 => tick (run z t)

theorem run_sound (z o t : Nat) :
    unpack (run z t) (o+t) = evolve (unpack z o) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext p
    rw [run, ← Nat.add_assoc, tick_sound, ih, evolve]

def words (w : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n+1, z, o => (z >>> (o-w)) % 2^(w+1) :: words w n (tick z) (o+1)

def H (z o w n : Nat) := (words w n z o).eraseDups.length

theorem words_length (z o w n : Nat) : (words w n z o).length = n := by
  induction n generalizing z o with
  | zero => rfl
  | succ n ih => simp [words, ih]

theorem words_sound (z o w n : Nat) (hw : w ≤ o) (t : Nat) (ht : t < n) (d : Nat) :
    ((words w n z o)[t]'(by rw [words_length]; exact ht)).testBit d =
      (decide (d ≤ w) && evolve (unpack z o) t ((d:Int)-w)) := by
  have pull : ∀ k j l : Nat, j < l →
      (words w l (run z k) (o+k))[j]? = some ((run z (k+j) >>> (o+(k+j)-w)) % 2^(w+1)) := by
    intro k j l hj
    induction j generalizing k l with
    | zero => cases l with
      | zero => omega
      | succ l => rfl
    | succ j ih =>
      cases l with
      | zero => omega
      | succ l =>
        rw [words, List.getElem?_cons_succ]
        rw [show k+(j+1)=k+1+j by omega]
        exact ih (k+1) l (by omega)
  have a := pull 0 t n ht
  simp only [Nat.zero_add, Nat.add_zero, show run z 0 = z from rfl, List.getElem?_eq_getElem
    (show t < (words w n z o).length by rw [words_length]; exact ht), Option.some.injEq] at a
  rw [a, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, ← run_sound]
  simp [unpack,show 0 ≤ ((o:Int)+t)+((d:Int)-w) by omega,
    show (((o:Int)+t)+((d:Int)-w)).toNat=o+t-w+d by omega, Nat.lt_succ_iff]

end Ruliology.CellularAutomata.Rule30Orbit.Coupled

set_option synthInstance.maxSize 5000
set_option maxHeartbeats 2000000

/-!
Spatial extension trees from the singleton. The splits at different vertices
can occur at different depths, with arbitrarily long gaps along a branch.
-/
namespace Ruliology.CellularAutomata.Rule30Orbit.WestTree
open Rule30Jen Rule30Prize Rule30DrivenLeftComplexity

def Same (i j : Nat) := ∀ u, center (i+u) = center (j+u)
def low (t w : Nat) := leftInt t % 2^w

theorem read {i j : Nat} (a : Same i j) (w : Nat) :
    low i w = low j w ↔ ∀ k<w, orCol (i+k) = orCol (j+k) := by
  let f := fun u => center u && center (u+1)
  have step (t : Nat) : leftInt t = drivenL (leftInt 0) f t := by
    simpa [f] using singleton_leftInt_eq_drivenL 0 t
  have b : ∀ k, k+1<w → f (i+k) = f (j+k) := by
    intro k _
    dsimp [f]
    rw [a k, Nat.add_assoc, Nat.add_assoc j, a (k+1)]
  have o (t : Nat) :
      drivenParity (leftInt 0) f t = xor (center (t+1)) (orCol t) := by
    rw [drivenParity, ← step, testBit_leftInt]
    change cell t (-1) = xor (rule (cell t (-1)) (cell t 0) (cell t 1)) (cell t 0 || cell t 1)
    unfold rule
    cases cell t (-1) <;> cases (cell t 0 || cell t 1) <;> rfl
  unfold low
  rw [step i, step j, drivenL_mod_iff_parity_seg _ _ _ _ _ b, seg_eq_iff]
  apply forall_congr'
  intro k
  apply forall_congr'
  intro _
  rw [o,o,Nat.add_assoc,Nat.add_assoc j,a (k+1)]
  cases center (j+(k+1)) <;> simp

theorem extend {i j w n : Nat} (a : Same i j) (past : low i w = low j w) :
    low i (w+n) = low j (w+n) ↔ ∀ k<n, orCol (i+w+k) = orCol (j+w+k) := by
  rw [read a]
  constructor
  · intro h k hk
    simpa [Nat.add_assoc] using h (w+k) (by omega)
  · intro h k hk
    by_cases hkw : k<w
    · exact (read a w).mp past k hkw
    · simpa only [show i+w+(k-w) = i+k by omega,show j+w+(k-w) = j+k by omega]
        using h (k-w) (by omega)

private def tag (t : Nat) : Bool × Bool := (orCol t,orCol (t+1))

private theorem tag_omit (t : Nat) :
    ∃ p : Bool × Bool, ∀ u, (∀ k, center (u+k) = center (t+k)) → tag u ≠ p := by
  by_cases h : center t = true
  · refine ⟨(false,false), fun u same e => ?_⟩
    have hu : cell u 0 = true := (same 0).trans h
    have f : orCol u = false := congrArg Prod.fst e
    simp [orCol,hu] at f
  · refine ⟨(true,false), fun u same e => ?_⟩
    have hu : cell u 0 = false := by
      change center (u+0) = false
      rw [same]; simpa using h
    have f : orCol u = true := congrArg Prod.fst e
    have g : orCol (u+1) = false := congrArg Prod.snd e
    have east : cell u 1 = true := by simpa [orCol,hu] using f
    have nex : cell (u+1) 1 = true := by
      change rule (cell u 0) (cell u 1) (cell u 2) = true
      simp [rule,hu,east]
    simp [orCol,nex] at g

abbrev Four := Bool × Bool

def Child (S : Nat → Prop) (w x y : Nat) (t : Nat) :=
  S t ∧ low t w = x ∧ low t (w+2) = y

def Tree (S : Nat → Prop) : Nat → Prop
  | 0 => ∃ t, S t
  | h+1 => ∃ w x, ∃ (y : Four → Nat), (∀ b c, y b = y c → b = c) ∧
      ∀ b, Tree (Child S w x (y b)) h

def Has (S : Nat → Prop) (r : Nat) := ∃ t, S t ∧ Same t r

/-- A fixed center future can visit at most three children, even if the
common base word is extremely deep. -/
theorem missing_child {S : Nat → Prop} {w x r : Nat} {y : Four → Nat}
    (inj : ∀ b c, y b = y c → b = c) : ∃ b, ¬ Has (Child S w x (y b)) r := by
  apply Classical.byContradiction
  intro hn
  have ex (b : Four) : Has (Child S w x (y b)) r :=
    Classical.byContradiction (fun h => hn ⟨b,h⟩)
  let u (b : Four) := Classical.choose (ex b)
  have hu (b : Four) : Child S w x (y b) (u b) ∧ Same (u b) r :=
    Classical.choose_spec (ex b)
  obtain ⟨p, avoid⟩ := tag_omit (r+w)
  let f := fun b => tag (u b+w)
  have miss (b : Four) : f b ≠ p := by
    apply avoid
    intro k
    rw [Nat.add_assoc,Nat.add_assoc r]
    exact (hu b).2 (w+k)
  have unique (b c : Four) (eq : f b = f c) : b = c := by
    apply inj
    rw [← (hu b).1.2.2,← (hu c).1.2.2]
    have same : Same (u b) (u c) := fun k => ((hu b).2 k).trans ((hu c).2 k).symm
    apply (extend same ((hu b).1.2.1.trans (hu c).1.2.1.symm)).mpr
    intro k hk
    rcases (show k=0 ∨ k=1 by omega) with rfl | rfl
    · exact congrArg Prod.fst eq
    · exact congrArg Prod.snd eq
  have enum : ∀ a a' b b' c c' d d' e e' : Bool,
      (a,a')≠(e,e') → (b,b')≠(e,e') → (c,c')≠(e,e') → (d,d')≠(e,e') →
      (a,a')≠(b,b') → (a,a')≠(c,c') → (a,a')≠(d,d') →
      (b,b')≠(c,c') → (b,b')≠(d,d') → (c,c')≠(d,d') → False := by decide +kernel
  have finite : ∀ a b c d p : Four, a≠p → b≠p → c≠p → d≠p →
      a≠b → a≠c → a≠d → b≠c → b≠d → c≠d → False :=
    fun a b c d p => enum a.1 a.2 b.1 b.2 c.1 c.2 d.1 d.2 p.1 p.2
  exact finite (f (false,false)) (f (false,true)) (f (true,false)) (f (true,true)) p
    (miss _) (miss _) (miss _) (miss _)
    (fun h => absurd (unique _ _ h) (by decide)) (fun h => absurd (unique _ _ h) (by decide))
    (fun h => absurd (unique _ _ h) (by decide)) (fun h => absurd (unique _ _ h) (by decide))
    (fun h => absurd (unique _ _ h) (by decide)) (fun h => absurd (unique _ _ h) (by decide))


def Covers (S : Nat → Prop) (L : List Nat) := ∀ t, S t → ∃ r∈L, Same t r

open Classical in
noncomputable def keep (S : Nat → Prop) (L : List Nat) : List Nat :=
  L.filter (fun r => decide (Has S r))

private theorem count {S : Nat → Prop} {w x : Nat} {y : Four → Nat}
    (inj : ∀ b c, y b = y c → b = c) (L : List Nat) :
    let v := fun b => (keep (Child S w x (y b)) L).length
    v (false,false)+v (false,true)+v (true,false)+v (true,true) ≤ 3*L.length := by
  classical
  induction L with
  | nil => simp [keep]
  | cons r L ih =>
    let v := fun b => (keep (Child S w x (y b)) L).length
    let a := fun b => if Has (Child S w x (y b)) r then 1 else 0
    have modif (b : Four) : (keep (Child S w x (y b)) (r::L)).length = v b + a b := by
      simp only [keep, List.filter_cons, v, a, decide_eq_true_eq]
      split <;> simp
    have one (b : Four) : a b ≤ 1 := by dsimp [a]; split <;> omega
    have h0 := one (false,false)
    have h1 := one (false,true)
    have h2 := one (true,false)
    have h3 := one (true,true)
    obtain ⟨⟨b,c⟩,gone⟩ := missing_child (r:=r) (S:=S) (w:=w) (x:=x) inj
    have ha : a (b,c) = 0 := by simp [a,gone]
    dsimp only at ih ⊢
    simp only [modif, List.length_cons]
    change v _ + v _ + v _ + v _ ≤ _ at ih
    cases b <;> cases c <;> omega

theorem bound {S : Nat → Prop} {h : Nat} (tr : Tree S h) (L : List Nat)
    (cov : Covers S L) : h < L.length ∧ 4^h ≤ L.length * 3^h := by
  classical
  induction h generalizing S L with
  | zero =>
    obtain ⟨t,ht⟩ := tr
    obtain ⟨r,hr,_⟩ := cov t ht
    have := List.length_pos_of_mem hr
    simp only [Nat.pow_zero, Nat.mul_one]
    omega
  | succ h ih =>
    obtain ⟨w,x,y,inj,all⟩ := tr
    let C := fun b => Child S w x (y b)
    let v := fun b => (keep (C b) L).length
    have small (b : Four) : h < v b ∧ 4^h ≤ v b * 3^h := by
      apply ih (all b)
      intro t ht
      obtain ⟨r,hr,e⟩ := cov t ht.1
      exact ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true ⟨t,ht,e⟩⟩,e⟩
    have v0 := small (false,false)
    have v1 := small (false,true)
    have v2 := small (true,false)
    have v3 := small (true,true)
    have cnt : v (false,false)+v (false,true)+v (true,false)+v (true,true) ≤
        3*L.length := count (S:=S) (w:=w) (x:=x) inj L
    have scaled := Nat.mul_le_mul_right (3^h) cnt
    simp only [Nat.add_mul, Nat.mul_assoc] at scaled
    constructor
    · omega
    · rw [Nat.pow_succ,Nat.pow_succ 3,←Nat.mul_assoc, Nat.mul_comm _ 3]
      omega

theorem period_bound {T P : Nat} (hp : 0<P) (per : ∀ t, T≤t → center (t+P)=center t)
    {h : Nat} (tr : Tree (fun _ => True) h) :
    h < T+P ∧ 4^h ≤ (T+P)*3^h := by
  have cover : Covers (fun _ => True) (List.range (T+P)) := by
    intro t _
    by_cases early : t<T
    · exact ⟨t,List.mem_range.mpr (by omega),fun _ => rfl⟩
    let r := (t-T)%P
    let q := (t-T)/P
    have hr : r<P := Nat.mod_lt _ hp
    have ht : t=T+r+q*P := by
      have e := Nat.mod_add_div (t-T) P
      dsimp [r,q]
      rw [Nat.mul_comm _ P]
      omega
    refine ⟨T+r,List.mem_range.mpr (by omega),?_⟩
    intro k
    rw [show t+k=T+r+k+q*P by omega]
    exact periodic_mul per q _ (by omega)
  simpa using bound tr _ cover

theorem problem1_of_unbounded_trees
    (growth : ∀ h, Tree (fun _ => True) h) : Rule30Prize.Problem1 := by
  rintro ⟨T,P,hp,per⟩
  exact Nat.lt_irrefl _ (period_bound hp per (growth (T+P))).1

end Ruliology.CellularAutomata.Rule30Orbit.WestTree

namespace Ruliology.CellularAutomata.Rule30Orbit.MarkerFork
open Rule30Jen Rule30Prize Rule30DrivenLeftComplexity WestTree

def Short (f : Nat → Bool) (d : Nat) :=
  (∀ k, 0<k → k<24 → f (d+k)=true) ∧ f (d+24)=false

def Long (f : Nat → Bool) (d : Nat) :=
  (∀ k, 0<k → k<45 → f (d+k)=true) ∧ f (d+45)=false

/-- Physical ticks. False denotes a pulse. A 45-tick gap forces
at least sixteen 24-tick gaps after it. -/
structure Track (f : Nat → Bool) : Prop where
  first : ∃ i<45, f i=false
  step : ∀ d, f d=false → Short f d ∨ Long f d
  after : ∀ d, f d=false → Long f d → ∀ j<16, Short f (d+45+24*j)

theorem last {f : Nat → Bool} (a : Track f) (w : Nat) (hw : 45 ≤ w) :
    ∃ d<w, f d=false ∧ ∀ k, d<k → k<w → f k=true := by
  obtain ⟨i,hi,ht⟩ := a.first
  have build : ∀ n, i<n → ∃ d<n, f d=false ∧ ∀ k, d<k → k<n → f k=true := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      intro hn
      cases h : f n with
      | false => exact ⟨n,by omega,h,by intros; omega⟩
      | true =>
        have neq : i ≠ n := fun e => by rw [e,h] at ht; contradiction
        obtain ⟨d,hd,hf,clear⟩ := ih (by omega)
        refine ⟨d,by omega,hf,fun k hk hk' => ?_⟩
        by_cases e : k=n
        · rwa [e]
        · exact clear k hk (by omega)
  exact build w (by omega)

/-- Resolve the last common pulse before a first difference. -/
theorem fork {f g : Nat → Bool} (a : Track f) (b : Track g) {w : Nat} (hw : 45 ≤ w)
    (past : ∀ k<w, f k=g k) (no : f w=true) (yes : g w=false) :
    ∃ d, w=d+24 ∧ f d=false ∧ Long f d ∧ Short g d := by
  obtain ⟨d,hd,fd,clear⟩ := last a w hw
  have gd : g d=false := (past d hd).symm.trans fd
  have cg (k) (hk : d<k) (kw : k<w) : g k=true := (past k kw).symm.trans (clear k hk kw)
  have ne (k) (dk : d<k) (kw : k≤w) : f k=true := by
    by_cases e : k=w
    · rwa [e]
    · exact clear k dk (by omega)
  rcases b.step d gd with s|l
  · have eq : w=d+24 := by
      by_cases e : w<d+24
      · have h := s.1 (w-d) (by omega) (by omega)
        rw [show d+(w-d)=w by omega,yes] at h
        contradiction
      · by_cases e' : d+24<w
        · have h := cg (d+24) (by omega) e'
          rw [s.2] at h
          contradiction
        · omega
    rcases a.step d fd with q|q
    · rw [eq,q.2] at no
      contradiction
    · exact ⟨d,eq,fd,q,s⟩
  · have eq : w=d+45 := by
      by_cases e : w<d+45
      · have h := l.1 (w-d) (by omega) (by omega)
        rw [show d+(w-d)=w by omega,yes] at h
        contradiction
      · by_cases e' : d+45<w
        · have h := cg (d+45) (by omega) e'
          rw [l.2] at h
          contradiction
        · omega
    rcases a.step d fd with q|q
    · have h := ne (d+24) (by omega) (by omega)
      rw [q.2] at h
      contradiction
    · rw [eq,q.2] at no
      contradiction

theorem lock {f : Nat → Bool} (a : Track f) {d : Nat} (fd : f d=false)
    (l : Long f d) (k : Nat) (hk : k<429) :
    f (d+24+k) = decide (k<21 ∨ (k-21)%24≠0) := by
  by_cases early : k<21
  · rw [show d+24+k=d+(24+k) by omega,l.1 _ (by omega) (by omega)]
    simp [early]
  let j := (k-21)/24
  let u := (k-21)%24
  have hj : j≤16 := by dsimp [j]; omega
  have hu : u<24 := by dsimp [u]; omega
  have eq : d+24+k=d+45+24*j+u := by dsimp [j,u]; omega
  have at_pulse : f (d+45+24*j)=false := by
    revert hj
    generalize j = z
    intro hj
    cases z with
    | zero => simpa using l.2
    | succ q =>
      have h := (a.after d fd l q (by omega)).2
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact h
  rw [eq]
  by_cases hz : u=0
  · rw [hz,Nat.add_zero,at_pulse]
    simp [early,show (k-21)%24=0 from hz]
  · have inner : f (d+45+24*j+u)=true := by
      rcases a.step _ at_pulse with s|r
      · exact s.1 _ (by omega) hu
      · exact r.1 _ (by omega) (by omega)
    rw [inner]
    simp [early,show (k-21)%24≠0 from hz]

def sample (i k : Nat) := orCol (i+k)

theorem long_child {i j t w : Nat} (hw : 45 ≤ w)
    (ai : Track (sample i)) (aj : Track (sample j)) (at' : Track (sample t))
    (it : Same i t) (jt : Same j t) (ip : low i w = low t w) (jp : low j w = low t w)
    (hi : sample i w=true) (hj : sample j w=true) (ht : sample t w=false) :
    low i (w+429) = low j (w+429) := by
  obtain ⟨d,e,fd,l,_⟩ := fork ai at' hw ((read it w).mp ip) hi ht
  obtain ⟨r,b,fr,q,_⟩ := fork aj at' hw ((read jt w).mp jp) hj ht
  have same : Same i j := fun k => (it k).trans (jt k).symm
  apply (extend same (ip.trans jp.symm)).mpr
  intro k hk
  rw [Nat.add_assoc,Nat.add_assoc j]
  change sample i (w+k) = sample j (w+k)
  have ei := lock ai fd l k hk
  have ej := lock aj fr q k hk
  rw [←e] at ei
  rw [←b] at ej
  exact ei.trans ej.symm

/-- One fork at depth w, with each child splitting again before depth w+429. -/
structure Double (w i j s t : Nat) : Prop where
  base : low i w = low s w
  left : low i (w+1) = low j (w+1)
  right : low s (w+1) = low t (w+1)
  split : low i (w+1) ≠ low s (w+1)
  splitL : low i (w+429) ≠ low j (w+429)
  splitR : low s (w+429) ≠ low t (w+429)

/-- Applies to the western rows of the actual singleton with aligned
center clocks. No general growth or recurrence hypothesis is needed. -/
theorem no_double {i j s t w : Nat} (hw : 45 ≤ w)
    (ai : Track (sample i)) (aj : Track (sample j))
    (as' : Track (sample s)) (at' : Track (sample t))
    (ij : Same i j) (hs : Same i s) (st : Same s t) : ¬ Double w i j s t := by
  intro h
  have ls := (read ij (w+1)).mp h.left
  have rs := (read st (w+1)).mp h.right
  have il : sample i w = sample j w := ls w (by omega)
  have sl : sample s w = sample t w := rs w (by omega)
  have dif : sample i w ≠ sample s w := by
    intro he
    apply h.split
    apply (extend hs h.base).mpr
    intro k hk
    rw [show k=0 by omega]
    exact he
  have jbase : low j w = low i w :=
    ((read ij w).mpr fun k hk => ls k (by omega)).symm
  have tbase : low t w = low s w :=
    ((read st w).mpr fun k hk => rs k (by omega)).symm
  cases a : sample i w with
  | true =>
    have b : sample s w=false := by cases e : sample s w <;> simp_all only [ne_eq,not_true_eq_false]
    exact h.splitL (long_child hw ai aj as' hs (fun k => (ij k).symm.trans (hs k))
      h.base (jbase.trans h.base) a (il.symm.trans a) b)
  | false =>
    have b : sample s w=true := by cases e : sample s w <;> simp_all only [ne_eq,not_true_eq_false]
    exact h.splitR (long_child hw as' at' ai (fun k => (hs k).symm)
      (fun k => (st k).symm.trans (hs k).symm) h.base.symm (tbase.trans h.base.symm)
      b (sl.symm.trans b) a)

private theorem phase {A i j : Nat} (wall : ∀ t, A ≤ t → center t = decide ((t-A)%3≠0))
    (hi : A≤i) (hj : A≤j) (e : i%3=j%3) : Same i j := by
  intro k
  rw [wall _ (by omega),wall _ (by omega),show (i+k-A)%3=(j+k-A)%3 by omega]

/-- A criterion on just four late ages from a common residue class modulo 3. -/
theorem exclude_branch
    (forks : ∀ A, ∃ i j s t w : Nat, A≤i ∧ A≤j ∧ A≤s ∧ A≤t ∧
      i%3=j%3 ∧ i%3=s%3 ∧ s%3=t%3 ∧ 45≤w ∧ Double w i j s t) :
    ¬ ∃ A, (∀ t, A≤t → center t = decide ((t-A)%3≠0)) ∧
      ∀ t, A≤t → Track (sample t) := by
  rintro ⟨A,wall,tr⟩
  obtain ⟨i,j,s,t,w,hi,hj,hs,ht,ij,is',st,hw,h⟩ := forks A
  exact no_double hw (tr i hi) (tr j hj) (tr s hs) (tr t ht)
    (phase wall hi hj ij) (phase wall hi hs is') (phase wall hs ht st) h

end Ruliology.CellularAutomata.Rule30Orbit.MarkerFork

namespace Ruliology.CellularAutomata.Rule30Orbit.Seed
open Rule30Jen Rule30Prize Rule30DrivenLeftComplexity Coupled WestTree

theorem singleton (t : Nat) : unpack (run 1 t) t = cell t := by
  have e : unpack (run 1 t) t = evolve (unpack 1 0) t := by simpa using run_sound 1 0 t
  rw [e]
  clear e
  induction t with
  | zero =>
    funext p
    by_cases z : p=0
    · subst p; rfl
    rw [evolve,cell,unpack]
    have one (k : Nat) : (1:Nat).testBit (k+1) = false := by
      rw [Nat.testBit_succ]; simp
    split
    · rename_i h
      rw [show ((0:Nat)+p : Int).toNat = (p.toNat-1)+1 by omega,one]
      simp [z]
    · simp [z]
  | succ t ih =>
    funext p
    rw [evolve,ih,cell]

end Ruliology.CellularAutomata.Rule30Orbit.Seed
