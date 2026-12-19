module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30CoincidentForks
public import Ruliology.CellularAutomata.Rule30CurtisHedlundShift
public import Ruliology.CellularAutomata.Rule30EastChannelCapacity
public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30Certificates.FarEastInfluenceTower

/-!
# Far-east Boolean influences on the Rule 30 center, offsets three and four

Unconditional statements about `Rule30Realization.evol x` for every row `x : Int → Bool`.
`infCount k N` is the number of the `2 ^ (2 * N + 1)` rows on `[-N, N]` (white outside,
`Rule30EastChannelCapacity.cfgOfBits`) for which flipping the cell at `N - k` changes the center
cell at time `N`; `infCount 2 = Rule30EastChannelCapacity.infCountNm2`.

## Main results

* `far_east_influence_three`: for every `N ≥ 2`,
  `9 * infCount 3 N = 2 * ((30 N - 62) 2^N + 90 + 26 (-1)^N)`, that is
  `Inf_{+(N-3)}(F_N) = ((30 N - 62) 2^N + 90 + 26 (-1)^N) / (9 * 4^N)`.
* `far_east_influence_four`: for every `N ≥ 5`,
  `infCount 4 N = 2 * ((2 N^2 - 8 N + 5) 2^N + 4 (4 N + 1))`, that is
  `Inf_{+(N-4)}(F_N) = ((2 N^2 - 8 N + 5) 2^N + 16 N + 4) / 4^N`.
* `count_eq_infCount`, the bridge, for every offset `d ≥ 1` and horizon `N`:
  `count (transition d) (readout d) (initial d) N = 2 ^ (d - 1) * infCount d N`, where `count`
  sums packed-state path weights (`Rule30Certificates.FarEastInfluenceTower`).

Together with `Rule30EastChannelCapacity.fareast_inf_Nm2_exact_physical`
(`Inf_{+(N-2)} = (2 N - 1) 2^{-N}`) and `Inf_{+N} = Inf_{+(N-1)} = 2^{-N}`, this gives the
influence of the first five cells from the east edge of the light cone in closed form.

## Method

Read the row along the ribbon `read x p k = evol x (k / 2) (p - k + k / 2)` west of `p = N - d`.
By left permutivity (`Rule30LightCone.evol_flip_leftmost`, `pivot`) the reads are a triangular change of variables
on the cells `p - 2N + 1, …, p` (`encode_unique`, `encode_exists`, `transfer`). The pair
`(x, flipSite p x)` then moves through packed states holding the `d` cells east of the ribbon
and their flipped differences (`step_matches`): the next state depends only on the current
state and two reads (`transition`). So the flip count is a sum of path weights over all read
words (`counts_controls`), one path family per assignment of the `d` cells east of `p`
(`sites_bits`). The ribbon starts at `p - 2N + 1 = -N - d + 1`, so its `d - 1` cells west of `-N`
lie outside the light cone of the center, which gives the factor `2 ^ (d - 1)` (`sites_const`,
`flip_local`).

The closed forms follow from the certificate data: on every packed state each count
satisfies a fixed linear recurrence (`propagate`, `count_rel`), checked by `decide` on local
tables, and the recurrences determine the closed forms from their seeds (`uniqueness`).

## Scope

No bearing on Problems 1–3. Offsets `d ≥ 5` are not treated here; the bridge
`count_eq_infCount` holds for all `d ≥ 1`, but each closed form needs its own certificate.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30FarEastInfluenceTower

open Rule30Jen (rule)
open Rule30Realization (evol)
open Rule30CoincidentForks (IsR30)
open Rule30CurtisHedlundShift (flipSite)
open Rule30EastChannelCapacity (evol_isR30 r30_lightcone_agree sumOverSites cfgOfBits infCountNm2)
open Rule30LightCone (evol_flip_leftmost)
open Rule30Certificates.FarEastInfluenceTower

/-! ## The read-out ribbon -/

/-- Interleave the leading base cell and its western neighbor at each tick.
    The leftmost ancestor of observation k is exactly p-k. -/
def read (f : Int → Bool) (p : Int) (k : Nat) :=
  evol f (k/2) (p-(k:Int)+↑(k/2))

/-- The read `read f p k` sees only the cells in `[p - k, p]`. -/
theorem causal {f g : Int → Bool} {p : Int} (k : Nat)
    (h : ∀ x, p - (k : Int) ≤ x → x ≤ p → f x = g x) : read f p k = read g p k :=
  r30_lightcone_agree (evol_isR30 f) (evol_isR30 g) (p - (k : Int)) p
    (fun x l r => h x l r) (k / 2) _ (by omega) (by omega)

theorem pivot {f g : Int → Bool} {p : Int} (k : Nat)
    (h : ∀ x>p-(k:Int),f x=g x) (flip : f (p-(k:Int))≠g (p-(k:Int))) :
    read f p k≠read g p k := by
  have hc : p-(k:Int)+↑(k/2)-↑(k/2)=p-(k:Int) := by omega
  have e := evol_flip_leftmost (x := f) (x' := g) (k/2) (p-(k:Int)+↑(k/2))
    (fun q l _ => (h q (by omega)).symm)
    (by rw [hc]; revert flip; cases f (p-(k:Int)) <;> cases g (p-(k:Int)) <;> decide)
  unfold read
  rw [e]
  cases evol f (k/2) (p-(k:Int)+↑(k/2)) <;> decide

theorem encode_unique (p : Int) (n : Nat) (f g : Int → Bool)
    (right : ∀ x>p,f x=g x) (observed : ∀ k<n,read f p k=read g p k) :
    ∀ x,p-(n:Int)<x → f x=g x := by
  induction n with
  | zero => simpa using right
  | succ n ih =>
    have prior := ih (fun k h => observed k (by omega))
    intro x l
    by_cases r : p-(n:Int)<x
    · exact prior x r
    have e : x=p-(n:Int) := by omega
    rw [e]
    apply Classical.byContradiction
    intro g0
    exact pivot n prior g0 (observed n (by omega))

theorem encode_exists (p : Int) (n : Nat) (base : Int → Bool) (target : Nat → Bool) :
    ∃ f : Int → Bool,
      (∀ x,(p<x ∨ x≤p-(n:Int)) → f x=base x) ∧
      ∀ k<n,read f p k=target k := by
  induction n with
  | zero => exact ⟨base,(fun _ _ => rfl),fun k a => by omega⟩
  | succ n ih =>
    obtain ⟨f,a,b⟩ := ih
    by_cases r : read f p n=target n
    · refine ⟨f,fun x h => a x ?_,fun k l => ?_⟩
      · omega
      by_cases e : k=n
      · simpa only [e] using r
      exact b _ (by omega)
    let g (x : Int) := if x=p-(n:Int) then !f x else f x
    have eq : ∀ x>p-(n:Int),f x=g x := by
      intro x l
      simp [g,show x≠ p-(n:Int) by omega]
    have a0 : f (p-(n:Int))≠g (p-(n:Int)) := by simp [g]
    have flip := pivot n eq a0
    have binary (a b c : Bool) : a≠b → a≠c → b=c := by
      cases a <;> cases b <;> cases c <;> simp
    have goal := binary _ _ _ flip r
    refine ⟨g,fun x h => ?_,fun k l => ?_⟩
    · dsimp only [g]
      rw [ite_eq_right (by omega)]
      exact a x (by omega)
    by_cases e : k=n
    · simpa only [e] using goal
    exact (causal k (fun x m _ => eq x (by omega))).symm.trans (b _ (by omega))

/-! ## Coupled packed states along the ribbon -/

/-- The changed cell starts at p; the left side remains identical
    strictly west of the moving support boundary p-t. -/
theorem exterior {X Y : Nat → Int → Bool} (hX : IsR30 X) (hY : IsR30 Y) (p : Int)
    (h : ∀ x<p,X 0 x=Y 0 x) : ∀ (t : Nat) (x : Int),x<p-↑t → X t x=Y t x := by
  intro t
  induction t with
  | zero => exact fun x l => h x (by omega)
  | succ t ih =>
    intro x l
    rw [hX,hY,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

def StateMatches (d s : Nat) (X Y : Nat → Int → Bool) (p : Int) (t : Nat) :=
  (∀ j≤d,delta d s j=(X t (p-↑t+↑j) ^^ Y t (p-↑t+↑j))) ∧
  (∀ j<d,s.testBit (d-1-j)=X t (p-↑t+↑(j+1)))

theorem bit_single (b : Bool) (m i : Nat) :
    (b.toNat <<< m).testBit i=(decide (i=m) && b) := by
  cases b
  · simp
  · rw [Bool.toNat_true,Nat.shiftLeft_eq,Nat.one_mul]
    by_cases h : i=m
    · subst i; simp
    simp [h, Nat.testBit_two_pow_of_ne (Ne.symm h)]

theorem bit_fold (l : List Nat) (f : Nat → Nat) (a i : Nat) :
    (l.foldl (fun a j => a ||| f j) a).testBit i=true ↔
      a.testBit i=true ∨ ∃ j∈l,(f j).testBit i=true := by
  induction l generalizing a with
  | nil => simp
  | cons j l ih =>
    rw [List.foldl_cons,ih,Nat.testBit_or,Bool.or_eq_true]
    simp only [List.mem_cons]
    grind

def gate (d s e j : Nat) : Bool × Bool :=
  let u := e.testBit 1
  let b := baseBit d s (e.testBit 0)
  let left := if j=0 then u else b (j-1)
  let ld := if j=0 then false else delta d s (j-1)
  let next := left ^^ (b j || b (j+1))
  let altered := (left ^^ ld) ^^ ((b j ^^ delta d s j) || (b (j+1) ^^ delta d s (j+1)))
  (next ^^ altered,next)

theorem unfold_transition (d s e : Nat) :
    transition d s e = (List.range d).foldl
      (fun a j => a ||| ((gate d s e j).1.toNat <<< (2*d-1-j))
          ||| ((gate d s e j).2.toNat <<< (d-1-j)))
      (((e.testBit 1 || e.testBit 0) ^^ (e.testBit 1 || (e.testBit 0 ^^ delta d s 0))).toNat <<< (2*d)) :=
  rfl

theorem classify_bits (d s e : Nat) :
    (transition d s e).testBit (2*d) =
      ((e.testBit 1 || e.testBit 0) ^^ (e.testBit 1 || (e.testBit 0 ^^ delta d s 0))) ∧
    (∀ j<d,(transition d s e).testBit (2*d-1-j)=(gate d s e j).1) ∧
    (∀ j<d,(transition d s e).testBit (d-1-j)=(gate d s e j).2) := by
  have shape (i : Nat) :
      (transition d s e).testBit i=true ↔
        (i=2*d ∧ ((e.testBit 1 || e.testBit 0) ^^ (e.testBit 1 || (e.testBit 0 ^^ delta d s 0)))=true) ∨
        ∃ j<d,(i=2*d-1-j ∧ (gate d s e j).1=true) ∨
          (i=d-1-j ∧ (gate d s e j).2=true) := by
    rw [unfold_transition]
    rw [show (fun a j => a ||| ((gate d s e j).1.toNat <<< (2*d-1-j)) |||
    ((gate d s e j).2.toNat <<< (d-1-j))) =
    (fun a j => a ||| (((gate d s e j).1.toNat <<< (2*d-1-j)) |||
    ((gate d s e j).2.toNat <<< (d-1-j)))) by funext a j; rw [Nat.or_assoc]]
    rw [bit_fold]
    simp only [bit_single,Nat.testBit_or,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,List.mem_range]
  refine ⟨?_,?_,?_⟩
  · apply Bool.eq_iff_iff.mpr
    rw [shape]
    constructor
    · rintro (⟨_,x⟩|⟨j,h,(⟨k,_⟩|⟨k,_⟩)⟩) <;> first | exact x | omega
    exact fun h => Or.inl ⟨rfl,h⟩
  · intro j h
    apply Bool.eq_iff_iff.mpr
    rw [shape]
    constructor
    · rintro (⟨k,_⟩|⟨i,l,(⟨k,q⟩|⟨k,q⟩)⟩)
      · omega
      · rwa [show i=j by omega] at q
      omega
    exact fun q => Or.inr ⟨j,h,Or.inl ⟨rfl,q⟩⟩
  intro j h
  apply Bool.eq_iff_iff.mpr
  rw [shape]
  constructor
  · rintro (⟨k,_⟩|⟨i,l,(⟨k,q⟩|⟨k,q⟩)⟩)
    · omega
    · omega
    rwa [show i=j by omega] at q
  exact fun q => Or.inr ⟨j,h,Or.inr ⟨rfl,q⟩⟩

theorem step_matches {X Y : Nat → Int → Bool} (hX : IsR30 X) (hY : IsR30 Y)
    (p : Int) (outside : ∀ x<p,X 0 x=Y 0 x) (t d s e : Nat)
    (m : StateMatches d s X Y p t)
    (c : e.testBit 0=X t (p-↑t)) (u : e.testBit 1=X t (p-↑t-1)) :
    StateMatches d (transition d s e) X Y p (t+1) := by
  let q := p-(t:Int)
  have l1 := exterior hX hY p outside t (q-1) (by omega)
  have l2 := exterior hX hY p outside t (q-2) (by omega)
  obtain ⟨z,a,b⟩ := classify_bits d s e
  have sg (f : Nat → Int → Bool) (h : IsR30 f) (i : Nat) :
      f (t+1) (p-↑(t+1)+↑i)=
        (f t (q+↑i-2) ^^ (f t (q+↑i-1) || f t (q+↑i))) := by
    rw [h]
    rw [show p-↑(t+1)+↑i-1=q+↑i-2 by omega,
      show p-↑(t+1)+↑i=q+↑i-1 by omega,
      show q+↑i-1+1=q+↑i by omega]
    rfl
  have reset (j : Nat) (l : j≤d) : baseBit d s (e.testBit 0) j=X t (q+j) := by
    cases j with
    | zero => simp [baseBit,q,c]
    | succ j => exact m.2 j (by omega)
  have dy (j : Nat) (l : j≤d) :
      (baseBit d s (e.testBit 0) j ^^ delta d s j)=Y t (q+j) := by
    rw [reset j l,m.1 j l]
    change (X t (q+j) ^^ (X t (q+j) ^^ Y t (q+j)))=Y t (q+j)
    cases X t (q+j) <;> cases Y t (q+j) <;> rfl
  have lx (j : Nat) (l : j<d) :
      (if j=0 then e.testBit 1 else baseBit d s (e.testBit 0) (j-1)) =
       X t (q+↑(j+1)-2) := by
    by_cases zero : j=0
    · subst j
      rw [ite_eq_left rfl,show q+↑(0+1:Nat)-2=q-1 by omega]
      exact u
    rw [ite_eq_right zero,reset (j-1) (by omega),show q+↑(j-1)=q+↑(j+1)-2 by omega]
  have ly (j : Nat) (l : j<d) :
      ((if j=0 then e.testBit 1 else baseBit d s (e.testBit 0) (j-1)) ^^
        (if j=0 then false else delta d s (j-1))) = Y t (q+↑(j+1)-2) := by
    by_cases zero : j=0
    · subst j
      rw [ite_eq_left rfl,ite_eq_left rfl,Bool.xor_false,u,show q+↑(0+1:Nat)-2=q-1 by omega]
      exact l1
    rw [ite_eq_right zero,ite_eq_right zero,dy (j-1) (by omega),show q+↑(j-1)=q+↑(j+1)-2 by omega]
  have bx (j : Nat) (l : j<d) : (gate d s e j).2=X (t+1) (p-↑(t+1)+↑(j+1)) := by
    rw [sg X hX]
    dsimp only [gate]
    rw [lx j l,reset j (by omega),reset (j+1) (by omega),
      show q+↑(j+1)-1=q+↑j by omega]
  have by' (j : Nat) (l : j<d) :
      (gate d s e j).1=(X (t+1) (p-↑(t+1)+↑(j+1)) ^^ Y (t+1) (p-↑(t+1)+↑(j+1))) := by
    rw [←bx j l,sg Y hY]
    dsimp only [gate]
    rw [ly j l,dy j (by omega),dy (j+1) (by omega),show q+↑(j+1)-1=q+↑j by omega]
  constructor
  · intro j h
    cases j with
    | zero =>
      rw [delta,Nat.sub_zero,z,sg X hX,sg Y hY]
      have dq := dy 0 (by omega)
      simp only [baseBit,Int.natCast_zero,Int.add_zero] at dq
      simp only [Int.natCast_zero,Int.add_zero]
      rw [←dq,u,c,l1,←l2]
      have cancellation (a b c : Bool) : (b ^^ c) = ((a ^^ b) ^^ (a ^^ c)) := by
        cases a <;> cases b <;> cases c <;> rfl
      exact cancellation _ _ _
    | succ j =>
      rw [delta,show 2*d-(j+1)=2*d-1-j by omega,a _ (by omega),by' _ (by omega)]
  intro j h
  rw [b _ h,bx _ h]

/-! ## From the physical ribbon to packed-state path counts -/

def draw (f : Int → Bool) (p : Int) (t : Nat) : Nat :=
  (read f p (2*t)).toNat + 2*(read f p (2*t+1)).toNat

theorem draw_bits (f : Int → Bool) (p : Int) (t : Nat) :
    (draw f p t).testBit 0=evol f t (p-↑t) ∧
    (draw f p t).testBit 1=evol f t (p-↑t-1) := by
  unfold draw read
  rw [show 2*t/2=t by omega,show (2*t+1)/2=t by omega,
      show p-↑(2*t)+↑t=p-↑t by omega,show p-↑(2*t+1)+↑t=p-↑t-1 by omega]
  cases evol f t (p-↑t) <;> cases evol f t (p-↑t-1) <;> decide

def run (d : Nat) (f : Int → Bool) (p : Int) : Nat → Nat → Nat → Nat
  | 0,_,s => s
  | n+1,t,s => run d f p n (t+1) (transition d s (draw f p t))

theorem iterate (d : Nat) (f : Int → Bool) (p : Int) (n t s : Nat)
    (m : StateMatches d s (evol f) (evol (flipSite p f)) p t) :
    StateMatches d (run d f p n t s) (evol f) (evol (flipSite p f)) p (t+n) := by
  induction n generalizing t s with
  | zero => exact m
  | succ n ih =>
    rw [run,show t+(n+1)=t+1+n by omega]
    have draw := draw_bits f p t
    apply ih
    exact step_matches (evol_isR30 f) (evol_isR30 (flipSite p f)) p
      (fun x l => by simp [evol,flipSite,show x≠p by omega]) t d s _ m draw.1 draw.2

theorem initial_state (d : Nat) (f : Int → Bool) (p : Int) (q : Nat) (l : q<2^d)
    (m : ∀ j<d,q.testBit (d-1-j)=f (p+↑(j+1))) :
    StateMatches d (2^(2*d)+q) (evol f) (evol (flipSite p f)) p 0 := by
  have w : q<2^(2*d) := Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) (by omega))
  have code : 2^(2*d)+q=2^(2*d)*1+q := by omega
  constructor
  · intro j hj
    unfold delta
    rw [code,Nat.testBit_two_pow_mul_add _ w]
    simp only [evol,Int.natCast_zero,Int.sub_zero]
    by_cases eq : j=0
    · subst j
      simp [flipSite]
    have small : 2*d-j<2*d := by omega
    have large : d≤2*d-j := by omega
    rw [ite_eq_left small,Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) large))]
    simp [flipSite,show p+(j:Int)≠p by omega]
  intro j hj
  rw [code,Nat.testBit_two_pow_mul_add _ w,ite_eq_left (by omega),m j hj]
  simp [evol]

theorem reads_flip (d N : Nat) (f : Int → Bool) (q : Nat) (l : q<2^d)
    (m : ∀ j<d,q.testBit (d-1-j)=f ((↑N-↑d)+↑(j+1))) :
    (readout d (run d f (↑N-↑d) N 0 (2^(2*d)+q))=1) ↔
      evol f N 0≠evol (flipSite (↑N-↑d) f) N 0 := by
  have a := (iterate d f (↑N-↑d) N 0 (2^(2*d)+q) (initial_state d f _ q l m)).1 d (by omega)
  rw [delta,show 2*d-d=d by omega,Nat.zero_add,
    show (↑N: Int)-↑d-↑N+↑d=0 by omega] at a
  rw [readout,a]
  cases evol f N 0 <;> cases evol (flipSite (↑N-↑d) f) N 0 <;> decide

def words : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => [0,1,2,3].flatMap fun i => (words n).map (i::·)

def follow (d : Nat) : List Nat → Nat → Nat
  | [],s => s
  | i::is,s => follow d is (transition d s i)

theorem sum_append (a b : List Int) : sum (a ++ b) = sum a + sum b := by
  induction a with
  | nil => simp [sum]
  | cons x l ih => rw [List.cons_append, sum, sum, ih]; omega

theorem counts_controls (d n s : Nat) :
    pathSum (transition d) (readout d) n s=
      sum ((words n).map fun w => readout d (follow d w s)) := by
  induction n generalizing s with
  | zero => simp [pathSum,words,follow,sum]
  | succ n ih =>
    rw [pathSum]
    simp only [words,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,sum_append,
      List.map_map,Function.comp_def,follow,ih]
    omega

theorem run_follow (d : Nat) (f : Int → Bool) (p : Int)
    (w : List Nat) (s t : Nat)
    (h : ∀ k<w.length,draw f p (t+k)=w.getD k 0) :
    run d f p w.length t s=follow d w s := by
  induction w generalizing s t with
  | nil => rfl
  | cons x w ih =>
    simp only [List.length_cons,run,follow]
    rw [show draw f p t=x from h 0 (by simp)]
    apply ih
    intro k a
    have f := h (k+1) (by simp;omega)
    rwa [show t+(k+1)=t+1+k by omega] at f

/-! ## Sums over light-cone rows

`sumOverSites k a f g` (from `Rule30EastChannelCapacity`) sums `g` over the `2 ^ k` rows that
agree with `f` off the sites `a, …, a + k - 1`. The lemmas below turn such a sum over the free
cells of the ribbon into a sum over the reads `read f p 0, …, read f p (k - 1)`, and the sum over
the cells east of `p` into a sum over the packed initial states. -/

/-- Sum of `H` over all Boolean lists of length `k`. -/
def readSum : Nat → (List Bool → Int) → Int
  | 0, H => H []
  | k + 1, H => readSum k (fun r => H (r ++ [false]) + H (r ++ [true]))

theorem readSum_add (k : Nat) (F G : List Bool → Int) :
    readSum k (fun r => F r + G r) = readSum k F + readSum k G := by
  induction k generalizing F G with
  | zero => rfl
  | succ k ih =>
    show readSum k _ = readSum k _ + readSum k _
    rw [← ih]
    apply congrArg
    funext r
    dsimp only
    omega

theorem readSum_zero (k : Nat) : readSum k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show readSum k (fun _ => 0 + 0) = 0
    simpa using ih

theorem readSum_congr (k : Nat) (F G : List Bool → Int)
    (h : ∀ r : List Bool, r.length = k → F r = G r) : readSum k F = readSum k G := by
  induction k generalizing F G with
  | zero => exact h [] rfl
  | succ k ih =>
    apply ih
    intro r hr
    rw [h _ (by simp [hr]), h _ (by simp [hr])]

theorem readSum_cons (k : Nat) (H : List Bool → Int) :
    readSum (k + 1) H =
      readSum k (fun r => H (false :: r)) + readSum k (fun r => H (true :: r)) := by
  induction k generalizing H with
  | zero => rfl
  | succ k ih =>
    show readSum (k + 1) (fun r => H (r ++ [false]) + H (r ++ [true])) = _
    rw [ih]
    rfl

theorem readSum_sum (k : Nat) (qs : List Nat) (F : Nat → List Bool → Int) :
    readSum k (fun r => sum (qs.map (fun q => F q r))) =
      sum (qs.map (fun q => readSum k (F q))) := by
  induction qs with
  | nil => exact readSum_zero k
  | cons q qs ih =>
    show readSum k (fun r => F q r + sum (qs.map (fun q => F q r))) = readSum k (F q) + _
    rw [readSum_add, ih]

/-- Pair consecutive reads into the two-bit controls of `draw`. -/
def wordOf : List Bool → List Nat
  | a :: b :: r => (a.toNat + 2 * b.toNat) :: wordOf r
  | _ => []

theorem wordOf_length (N : Nat) (r : List Bool) (h : r.length = 2 * N) :
    (wordOf r).length = N := by
  induction N generalizing r with
  | zero =>
    match r, h with
    | [], _ => rfl
  | succ N ih =>
    match r, h with
    | a :: b :: r, h =>
      simp only [wordOf, List.length_cons]
      rw [ih r (by simp at h; omega)]

theorem wordOf_getD (N : Nat) (r : List Bool) (h : r.length = 2 * N) (t : Nat) (ht : t < N) :
    (wordOf r).getD t 0 = (r.getD (2 * t) false).toNat + 2 * (r.getD (2 * t + 1) false).toNat := by
  induction N generalizing r t with
  | zero => omega
  | succ N ih =>
    match r, h with
    | a :: b :: r, h =>
      cases t with
      | zero => simp [wordOf]
      | succ t =>
        simp only [wordOf, List.getD_cons_succ]
        rw [ih r (by simp at h; omega) t (by omega), show 2 * (t + 1) = 2 * t + 1 + 1 by omega]
        simp only [List.getD_cons_succ]

theorem words_readSum (N : Nat) (F : List Nat → Int) :
    sum ((words N).map F) = readSum (2 * N) (fun r => F (wordOf r)) := by
  induction N generalizing F with
  | zero => simp [words, readSum, wordOf, sum]
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, readSum_cons, readSum_cons, readSum_cons]
    simp only [words, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
      sum_append, List.map_map, Function.comp_def, ih, wordOf, Bool.toNat_false,
      Bool.toNat_true]
    simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
    omega

/-- A row agreeing with `b` off the cells `(p - k, p]` whose first `k` reads are `r`. -/
noncomputable def enc (p : Int) (k : Nat) (b : Int → Bool) (r : List Bool) : Int → Bool :=
  Classical.choose (encode_exists p k b (fun i => r.getD i false))

theorem enc_spec (p : Int) (k : Nat) (b : Int → Bool) (r : List Bool) :
    (∀ x, (p < x ∨ x ≤ p - (k : Int)) → enc p k b r x = b x) ∧
      ∀ i < k, read (enc p k b r) p i = r.getD i false :=
  Classical.choose_spec (encode_exists p k b (fun i => r.getD i false))

theorem getD_app_left (r s : List Bool) (i : Nat) (h : i < r.length) :
    (r ++ s).getD i false = r.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_last (r : List Bool) (x : Bool) : (r ++ [x]).getD r.length false = x := by
  simp [List.getD_eq_getElem?_getD]

theorem eq_of_reads (p : Int) (k : Nat) (f g : Int → Bool)
    (hf : ∀ x, (p < x ∨ x ≤ p - (k : Int)) → f x = g x)
    (hr : ∀ i < k, read f p i = read g p i) : f = g := by
  funext x
  by_cases h : p - (k : Int) < x
  · exact encode_unique p k f g (fun y hy => hf y (Or.inl hy)) hr x h
  · exact hf x (Or.inr (by omega))

/-- The reads are a triangular change of variables on the free cells. -/
theorem transfer (p : Int) (k : Nat) (b : Int → Bool) (G : (Int → Bool) → Int) :
    sumOverSites k (p - (k : Int) + 1) b G = readSum k (fun r => G (enc p k b r)) := by
  induction k generalizing b with
  | zero =>
    show G b = G (enc p 0 b [])
    congr 1
    exact eq_of_reads p 0 _ _ (fun x h => ((enc_spec p 0 b []).1 x h).symm)
      (fun i hi => absurd hi (Nat.not_lt_zero _))
  | succ k ih =>
    rw [show p - ((k + 1 : Nat) : Int) + 1 = p - (k : Int) by omega]
    show sumOverSites k (p - (k : Int) + 1) _ G + sumOverSites k (p - (k : Int) + 1) _ G = _
    rw [ih, ih, ← readSum_add]
    show readSum k _ = readSum k _
    apply readSum_congr
    intro r hr
    let bc (c : Bool) : Int → Bool := fun x => if x = p - (k : Int) then c else b x
    let E (c : Bool) := enc p k (bc c) r
    let xc (c : Bool) := read (E c) p k
    have sE (c : Bool) := enc_spec p k (bc c) r
    have claimA (c : Bool) : enc p (k + 1) b (r ++ [xc c]) = E c := by
      have sA := enc_spec p (k + 1) b (r ++ [xc c])
      apply eq_of_reads p (k + 1)
      · intro x hx
        rw [sA.1 x hx]
        dsimp only [E]
        rw [(sE c).1 x (by omega)]
        simp only [bc, show x ≠ p - (k : Int) by omega, ite_false]
      · intro i hi
        rw [sA.2 i hi]
        dsimp only [E]
        by_cases hik : i < k
        · rw [(sE c).2 i hik, getD_app_left _ _ _ (by omega)]
        · have : i = k := by omega
          subst this
          have e : (r ++ [xc c]).getD i false = xc c := by rw [← hr]; exact getD_app_last r (xc c)
          rw [e]
    have claimB : xc false ≠ xc true := by
      apply pivot k
      · apply encode_unique p k (E false) (E true)
        · intro x hx
          dsimp only [E]
          rw [(sE false).1 x (Or.inl hx), (sE true).1 x (Or.inl hx)]
          simp only [bc, show x ≠ p - (k : Int) by omega, ite_false]
        · intro i hi
          dsimp only [E]
          rw [(sE false).2 i hi, (sE true).2 i hi]
      · dsimp only [E]
        rw [(sE false).1 _ (Or.inr (Int.le_refl _)), (sE true).1 _ (Or.inr (Int.le_refl _))]
        simp [bc]
    show G (E false) + G (E true) = G (enc p (k + 1) b (r ++ [false])) + G (enc p (k + 1) b (r ++ [true]))
    rw [← claimA false, ← claimA true]
    revert claimB
    cases xc false <;> cases xc true <;> intro h <;> first | exact absurd rfl h | omega

/-- Cells `a, …, a + k - 1` overwritten with the bits of `q`, the most significant first. -/
def overwrite (a : Int) (k q : Nat) (f : Int → Bool) : Int → Bool :=
  fun x => if a ≤ x ∧ x < a + (k : Int) then q.testBit (k - 1 - (x - a).toNat) else f x

theorem sites_bits (k : Nat) (a : Int) (f : Int → Bool) (G : (Int → Bool) → Int) :
    sumOverSites k a f G = sum ((List.range (2 ^ k)).map (fun q => G (overwrite a k q f))) := by
  induction k generalizing a f with
  | zero =>
    show G f = G _ + 0
    rw [Int.add_zero]
    congr 1
    funext x
    simp [overwrite, show ¬(a ≤ x ∧ x < a) by omega]
  | succ k ih =>
    show sumOverSites k (a + 1) _ G + sumOverSites k (a + 1) _ G = _
    rw [ih, ih, Nat.pow_succ, Nat.mul_two, List.range_add, List.map_append, sum_append,
      List.map_map]
    congr 1
    · congr 1
      apply List.map_congr_left
      intro q hq
      have hq := List.mem_range.mp hq
      congr 1
      funext x
      unfold overwrite
      by_cases hx : x = a
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        show (if x = a then false else f x) = _
        rw [ite_eq_left hx, show k + 1 - 1 - (x - a).toNat = k by omega, Nat.testBit_lt_two_pow hq]
      by_cases hin : a + 1 ≤ x ∧ x < a + 1 + (k : Int)
      · rw [ite_eq_left hin, ite_eq_left (by omega)]
        congr 1
        omega
      · rw [ite_eq_right hin, ite_eq_right (by omega)]
        show (if x = a then false else f x) = f x
        rw [ite_eq_right hx]
    · congr 1
      apply List.map_congr_left
      intro q hq
      have hq := List.mem_range.mp hq
      simp only [Function.comp_def]
      congr 1
      funext x
      unfold overwrite
      by_cases hx : x = a
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        show (if x = a then true else f x) = _
        rw [ite_eq_left hx, show k + 1 - 1 - (x - a).toNat = k by omega, Nat.testBit_two_pow_add_eq,
          Nat.testBit_lt_two_pow hq]
        rfl
      by_cases hin : a + 1 ≤ x ∧ x < a + 1 + (k : Int)
      · rw [ite_eq_left hin, ite_eq_left (by omega),
          show k + 1 - 1 - (x - a).toNat = k - 1 - (x - (a + 1)).toNat by omega,
          Nat.testBit_two_pow_add_gt (by omega)]
      · rw [ite_eq_right hin, ite_eq_right (by omega)]
        show (if x = a then true else f x) = f x
        rw [ite_eq_right hx]

theorem sites_split (m n : Nat) (a : Int) (f : Int → Bool) (G : (Int → Bool) → Int) :
    sumOverSites (m + n) a f G =
      sumOverSites m a f (fun h => sumOverSites n (a + (m : Int)) h G) := by
  induction m generalizing a f with
  | zero => simp [sumOverSites]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega]
    show sumOverSites (m + n) (a + 1) _ G + sumOverSites (m + n) (a + 1) _ G =
      sumOverSites m (a + 1) _ _ + sumOverSites m (a + 1) _ _
    rw [ih, ih, show a + 1 + (m : Int) = a + ((m + 1 : Nat) : Int) by omega]

theorem sites_const (m : Nat) (a : Int) (f : Int → Bool) (F : (Int → Bool) → Int)
    (h : ∀ g : Int → Bool, (∀ x, a + (m : Int) ≤ x → g x = f x) → F g = F f) :
    sumOverSites m a f F = 2 ^ m * F f := by
  induction m generalizing a f with
  | zero => simp [sumOverSites]
  | succ m ih =>
    show sumOverSites m (a + 1) _ F + sumOverSites m (a + 1) _ F = _
    have side (c : Bool) :
        sumOverSites m (a + 1) (fun x => if x = a then c else f x) F = 2 ^ m * F f := by
      rw [ih]
      · rw [h (fun x => if x = a then c else f x) (fun x hx => by simp [show x ≠ a by omega])]
      · intro g hg
        rw [h g (fun x hx => by rw [hg x (by omega)]; simp [show x ≠ a by omega]),
          h (fun x => if x = a then c else f x) (fun x hx => by simp [show x ≠ a by omega])]
    rw [side false, side true, Int.pow_succ, Int.mul_comm ((2 : Int) ^ m) 2, Int.mul_assoc]
    omega

/-- Two rows agreeing on the cells `x ≥ -N` have the same flip indicator at time `N`. -/
theorem flip_local (N : Nat) (s : Int) (g h : Int → Bool) (hgh : ∀ x, -(N : Int) ≤ x → g x = h x) :
    (if evol g N 0 ≠ evol (flipSite s g) N 0 then (1 : Int) else 0) =
      (if evol h N 0 ≠ evol (flipSite s h) N 0 then (1 : Int) else 0) := by
  have c1 : evol g N 0 = evol h N 0 :=
    r30_lightcone_agree (evol_isR30 g) (evol_isR30 h) (-(N : Int)) N
      (fun x l _ => hgh x l) N 0 (by omega) (by omega)
  have c2 : evol (flipSite s g) N 0 = evol (flipSite s h) N 0 :=
    r30_lightcone_agree (evol_isR30 _) (evol_isR30 _) (-(N : Int)) N
      (fun x l _ => by
        show (if x = s then !g x else g x) = (if x = s then !h x else h x)
        rw [hgh x l]) N 0 (by omega) (by omega)
  rw [c1, c2]

/-- Number of the `2 ^ (2 * N + 1)` rows `cfgOfBits N w` on `[-N, N]` for which flipping the cell
at `N - k` changes the cell `evol x N 0`; `infCount 2 = infCountNm2`. The Boolean influence of site
`+(N - k)` on the center at time `N` is `infCount k N / 2 ^ (2 * N + 1)`. -/
def infCount (k N : Nat) : Nat :=
  ((List.range (2 ^ (2 * N + 1))).filter
    (fun w => decide (evol (cfgOfBits N w) N 0 ≠
      evol (flipSite ((N : Int) - (k : Int)) (cfgOfBits N w)) N 0))).length

theorem infCount_two (N : Nat) : infCount 2 N = infCountNm2 N := rfl

/-- Cells `a, …, a + k - 1` overwritten with the bits of `w`, the least significant first. -/
def fill (a : Int) (k w : Nat) (f : Int → Bool) : Int → Bool :=
  fun x => if a ≤ x ∧ x < a + (k : Int) then w.testBit (x - a).toNat else f x

theorem sum_even_odd (n : Nat) (H : Nat → Int) :
    sum ((List.range (2 * n)).map H) =
      sum ((List.range n).map (fun q => H (2 * q))) + sum ((List.range n).map (fun q => H (2 * q + 1))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.range_succ, List.range_succ,
      List.range_succ]
    simp only [List.map_append, sum_append, List.map_cons, List.map_nil, sum, ih]
    omega

theorem sites_bits_lsb (k : Nat) (a : Int) (f : Int → Bool) (G : (Int → Bool) → Int) :
    sumOverSites k a f G = sum ((List.range (2 ^ k)).map (fun w => G (fill a k w f))) := by
  induction k generalizing a f with
  | zero =>
    show G f = G _ + 0
    rw [Int.add_zero]
    congr 1
    funext x
    simp [fill, show ¬(a ≤ x ∧ x < a) by omega]
  | succ k ih =>
    show sumOverSites k (a + 1) _ G + sumOverSites k (a + 1) _ G = _
    rw [ih, ih, Nat.pow_succ, Nat.mul_comm, sum_even_odd]
    have shape (c : Bool) (q : Nat) :
        fill (a + 1) k q (fun x => if x = a then c else f x) = fill a (k + 1) (2 * q + c.toNat) f := by
      funext x
      unfold fill
      by_cases hx : x = a
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        show (if x = a then c else f x) = _
        rw [ite_eq_left hx, hx, show (a - a).toNat = 0 by omega, Nat.testBit_zero]
        cases c <;> simp <;> omega
      by_cases hin : a + 1 ≤ x ∧ x < a + 1 + (k : Int)
      · rw [ite_eq_left hin, ite_eq_left (by omega), show (x - a).toNat = ((x - (a + 1)).toNat).succ by omega,
          Nat.testBit_succ, show (2 * q + c.toNat) / 2 = q by cases c <;> simp <;> omega]
      · rw [ite_eq_right hin, ite_eq_right (by omega)]
        show (if x = a then c else f x) = f x
        rw [ite_eq_right hx]
    simp only [shape, Bool.toNat_false, Bool.toNat_true, Nat.add_zero]

theorem sum_indicator (l : List Nat) (P : Nat → Prop) [DecidablePred P] :
    sum (l.map (fun w => if P w then (1 : Int) else 0)) = ((l.filter (fun w => decide (P w))).length : Int) := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    rw [List.map_cons, sum, ih, List.filter_cons]
    by_cases h : P w
    · simp [h]; omega
    · simp [h]

/-- `infCount` as a sum over the light-cone rows. -/
theorem infCount_eq_sites (k N : Nat) :
    (infCount k N : Int) = sumOverSites (2 * N + 1) (-(N : Int)) (fun _ => false)
      (fun x => if evol x N 0 ≠ evol (flipSite ((N : Int) - (k : Int)) x) N 0 then 1 else 0) := by
  rw [sites_bits_lsb]
  have e (w : Nat) : fill (-(N : Int)) (2 * N + 1) w (fun _ => false) = cfgOfBits N w := by
    funext x
    unfold fill cfgOfBits
    by_cases h : -(N : Int) ≤ x ∧ x ≤ (N : Int)
    · rw [ite_eq_left (by omega), ite_eq_left h, show x - -(N : Int) = x + (N : Int) by omega]
    · rw [ite_eq_right (by omega), ite_eq_right h]
  simp only [e]
  rw [sum_indicator]
  rfl

/-- **Physical bridge.** For every offset `d ≥ 1` and horizon `N`, the packed-state path count
`count (transition d) (readout d) (initial d) N` is `2 ^ (d - 1)` times the number of light-cone
rows whose flip at site `N - d` changes the center at time `N`. -/
theorem count_eq_infCount (d N : Nat) (hd : 1 ≤ d) :
    count (transition d) (readout d) (initial d) N = 2 ^ (d - 1) * (infCount d N : Int) := by
  rw [infCount_eq_sites]
  let p : Int := (N : Int) - (d : Int)
  let G : (Int → Bool) → Int := fun x => if evol x N 0 ≠ evol (flipSite p x) N 0 then 1 else 0
  let zero : Int → Bool := fun _ => false
  -- the packed-state side, one initial state per right prefix q
  have hcount : count (transition d) (readout d) (initial d) N =
      sum ((List.range (2 ^ d)).map (fun q =>
        readSum (2 * N) (fun r => readout d (follow d (wordOf r) (2 ^ (2 * d) + q))))) := by
    unfold count initial
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro q _
    simp only [Function.comp_def]
    rw [counts_controls, words_readSum]
  -- each code is the flip indicator of the unique row with those reads and that right prefix
  have hcode (r : List Bool) (hr : r.length = 2 * N) (q : Nat) (hq : q < 2 ^ d) :
      readout d (follow d (wordOf r) (2 ^ (2 * d) + q)) =
        G (overwrite (p + 1) d q (enc p (2 * N) zero r)) := by
    let R := overwrite (p + 1) d q (enc p (2 * N) zero r)
    have sE := enc_spec p (2 * N) zero r
    have hreads (i : Nat) (hi : i < 2 * N) : read R p i = r.getD i false := by
      rw [← sE.2 i hi]
      apply causal
      intro x _ hx
      simp only [R, overwrite, show ¬(p + 1 ≤ x ∧ x < p + 1 + (d : Int)) by omega, ite_false]
    have hbits : ∀ j < d, q.testBit (d - 1 - j) = R ((N : Int) - (d : Int) + ((j + 1 : Nat) : Int)) := by
      intro j hj
      simp only [R, overwrite, p, show (N : Int) - (d : Int) + 1 ≤ (N : Int) - (d : Int) + ((j + 1 : Nat) : Int) ∧
        (N : Int) - (d : Int) + ((j + 1 : Nat) : Int) < (N : Int) - (d : Int) + 1 + (d : Int) by omega]
      congr 1
      omega
    have hrun := run_follow d R p (wordOf r) (2 ^ (2 * d) + q) 0 (fun k hk => by
      rw [wordOf_length N r hr] at hk
      rw [Nat.zero_add, wordOf_getD N r hr k hk, draw, hreads _ (by omega), hreads _ (by omega)])
    rw [wordOf_length N r hr] at hrun
    rw [← hrun]
    have hflip := reads_flip d N R q hq hbits
    change readout d (run d R ((N : Int) - (d : Int)) N 0 (2 ^ (2 * d) + q)) = G R
    simp only [G, p]
    by_cases hc : evol R N 0 ≠ evol (flipSite ((N : Int) - (d : Int)) R) N 0
    · rw [ite_eq_left hc]; exact hflip.mpr hc
    · rw [ite_eq_right hc]
      have h0 : readout d (run d R ((N : Int) - (d : Int)) N 0 (2 ^ (2 * d) + q)) ≠ 1 :=
        fun h1 => hc (hflip.mp h1)
      have key : ∀ b : Bool, ((b.toNat : Nat) : Int) ≠ 1 → ((b.toNat : Nat) : Int) = 0 := by decide
      unfold readout at h0 ⊢
      exact key _ h0
  rw [hcount]
  simp only [← readSum_sum]
  rw [readSum_congr (2 * N) _ (fun r => sumOverSites d (p + 1) (enc p (2 * N) zero r) G)
    (fun r hr => by
      rw [sites_bits]
      congr 1
      apply List.map_congr_left
      intro q hq
      exact hcode r hr q (List.mem_range.mp hq))]
  rw [← transfer p (2 * N) zero (fun b => sumOverSites d (p + 1) b G)]
  rw [show p + 1 = p - ((2 * N : Nat) : Int) + 1 + ((2 * N : Nat) : Int) by omega,
    ← sites_split, show 2 * N + d = (d - 1) + (2 * N + 1) by omega, sites_split,
    show p - ((2 * N : Nat) : Int) + 1 + ((d - 1 : Nat) : Int) = -(N : Int) by omega]
  rw [sites_const (d - 1) _ zero _ (fun g hg => by
    show sumOverSites (2 * N + 1) (-(N : Int)) g G = sumOverSites (2 * N + 1) (-(N : Int)) zero G
    rw [sites_bits, sites_bits]
    congr 1
    apply List.map_congr_left
    intro q _
    apply flip_local
    intro x hx
    unfold overwrite
    by_cases hin : -(N : Int) ≤ x ∧ x < -(N : Int) + ((2 * N + 1 : Nat) : Int)
    · rw [ite_eq_left hin, ite_eq_left hin]
    · rw [ite_eq_right hin, ite_eq_right hin]
      exact hg x (by omega))]

/-! ## Closed forms -/

/-- `9 * c n` for the offset-`3` count `c`, from `n = 2`. -/
def formula3 (n : Nat) : Int :=
  8 * ((30 * (n : Int) - 62) * 2 ^ n + 90 + 26 * (-1) ^ n)

/-- The offset-`4` count, from `n = 5`. -/
def formula4 (n : Nat) : Int :=
  16 * ((2 * (n : Int) * (n : Int) - 8 * (n : Int) + 5) * 2 ^ n + 4 * (4 * (n : Int) + 1))

namespace K3
open Rule30Certificates.FarEastInfluenceTower.K3

def c := count adj obs inputs

theorem formula_rel (n : Nat) : linear coeff formula3 n = 0 := by
  simp only [coeff, linear, formula3, Int.natCast_add, Int.pow_succ]
  grind

theorem recurrence (n : Nat) (l : 2 ≤ n) : linear coeff c n = 0 := by
  apply count_rel
  intro s m
  have live : reach s := of_decide_eq_true (List.all_eq_true.mp inside s m)
  have q := propagate adj reach obs
    (fun j hj a b => stays ⟨a, fit a b⟩ b ⟨j, hj⟩) coeff 2 annihilator (n - 2) s live
  rwa [show 2 + (n - 2) = n by omega] at q

theorem scaled_closed_form (n : Nat) (l : 2 ≤ n) : 9 * c n = formula3 n := by
  have h : ∀ n ≥ 2, linear ([-4, 4, 3, -4] ++ [1]) (fun j => 9 * c j) n = 0 := by
    intro n p
    rw [lin_mul, show ([-4, 4, 3, -4] ++ [1] : List Int) = coeff by rfl, recurrence _ p, Int.mul_zero]
  have seed : ∀ i : Fin 4, 9 * c (2 + i.val) = formula3 (2 + i.val) := by
    rintro ⟨i, b⟩
    rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega with rfl | rfl | rfl | rfl
    · rw [show (2 : Nat) + 0 = 2 by decide, show c 2 = 96 from value2]; decide
    · rw [show (2 : Nat) + 1 = 3 by decide, show c 3 = 256 from value3]; decide
    · rw [show (2 : Nat) + 2 = 4 by decide, show c 4 = 928 from value4]; decide
    · rw [show (2 : Nat) + 3 = 5 by decide, show c 5 = 2560 from value5]; decide
  exact uniqueness _ _ [-4, 4, 3, -4] 2 h (fun n _ => formula_rel n)
    (fun j b => seed ⟨j, b⟩) n l

end K3

namespace K4
open Rule30Certificates.FarEastInfluenceTower.K4

def c := count adj obs inputs

theorem formula_rel (n : Nat) : linear coeff formula4 n = 0 := by
  simp only [coeff, linear, formula4, Int.natCast_add, Int.pow_succ]
  grind

theorem recurrence (n : Nat) (l : 5 ≤ n) : linear coeff c n = 0 := by
  apply count_rel
  intro s m
  have live : reach s := of_decide_eq_true (List.all_eq_true.mp inside s m)
  have q := propagate adj reach obs
    (fun j hj a b => stays ⟨a, fit a b⟩ b ⟨j, hj⟩) coeff 5 annihilator (n - 5) s live
  rwa [show 5 + (n - 5) = n by omega] at q

theorem closed_form (n : Nat) (l : 5 ≤ n) : c n = formula4 n := by
  have seed : ∀ i : Fin 6, c (5 + i.val) = formula4 (5 + i.val) := by
    rintro ⟨i, b⟩
    rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega with
      rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (5 : Nat) + 0 = 5 by decide, show c 5 = 9024 from value5]; decide
    · rw [show (5 : Nat) + 1 = 6 by decide, show c 6 = 31296 from value6]; decide
    · rw [show (5 : Nat) + 2 = 7 by decide, show c 7 = 98112 from value7]; decide
    · rw [show (5 : Nat) + 3 = 8 by decide, show c 8 = 284736 from value8]; decide
    · rw [show (5 : Nat) + 4 = 9 by decide, show c 9 = 780608 from value9]; decide
    · rw [show (5 : Nat) + 5 = 10 by decide, show c 10 = 2050624 from value10]; decide
  exact uniqueness _ _ [-8, 20, -10, -13, 17, -7] 5 recurrence (fun n _ => formula_rel n)
    (fun j b => seed ⟨j, b⟩) n l

end K4

/-- **Influence of the fourth cell from the east edge.** For every `N ≥ 2`,
`9 * (infCount 3 N : Int) = 2 * ((30 N - 62) 2^N + 90 + 26 (-1)^N)`, so
`Inf_{+(N-3)} = ((30 N - 62) 2^N + 90 + 26 (-1)^N) / (9 * 4^N)`. -/
theorem far_east_influence_three (N : Nat) (hN : 2 ≤ N) :
    9 * (infCount 3 N : Int) = 2 * ((30 * (N : Int) - 62) * 2 ^ N + 90 + 26 * (-1) ^ N) := by
  have h := K3.scaled_closed_form N hN
  have e := count_eq_infCount 3 N (by decide)
  change 9 * count (transition 3) (readout 3) (initial 3) N = formula3 N at h
  rw [e] at h
  unfold formula3 at h
  rw [show (2 : Int) ^ (3 - 1) = 4 by decide] at h
  omega

/-- **Influence of the fifth cell from the east edge.** For every `N ≥ 5`,
`(infCount 4 N : Int) = 2 * ((2 N^2 - 8 N + 5) 2^N + 4 (4 N + 1))`, so
`Inf_{+(N-4)} = ((2 N^2 - 8 N + 5) 2^N + 16 N + 4) / 4^N`. -/
theorem far_east_influence_four (N : Nat) (hN : 5 ≤ N) :
    (infCount 4 N : Int) = 2 * ((2 * (N : Int) * (N : Int) - 8 * (N : Int) + 5) * 2 ^ N +
      4 * (4 * (N : Int) + 1)) := by
  have h := K4.closed_form N hN
  have e := count_eq_infCount 4 N (by decide)
  change count (transition 4) (readout 4) (initial 4) N = formula4 N at h
  rw [e] at h
  unfold formula4 at h
  rw [show (2 : Int) ^ (4 - 1) = 8 by decide] at h
  omega

end Ruliology.CellularAutomata.Rule30FarEastInfluenceTower
