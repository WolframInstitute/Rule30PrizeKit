module

public import Ruliology.CellularAutomata.Rule30AutomatonGroupSubgroups

/-!
# Finite-state powers of Rule 30

In the frame of the right tip, a 2-adic time acts on every finite
prefix by the corresponding power of the white-boundary generator.
Such a power can be computed by a finite-state machine on even one
cylinder if and only if the time is an ordinary integer of either sign.

More generally, below any vertex, a machine agreeing with any signed
group word on the portrait through relative depth 2*(N-1), for N a power
of two, needs at least min(u,N-u) states, where u is the exponent sum
modulo N. Agreement on just the binomial stencils suffices.

We use Mateo Molina et al., Rule30AutomatonGroupFractal,
for the binomial law and Rule30AutomatonGroupSubgroups for the level
order bound. The state bound uses an invertible triangular minor
in a matrix built from the stencil sums.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30FiniteStateTime

open Ruliology.CellularAutomata.Rule30AutomatonGroupFractal
open Ruliology.CellularAutomata.Rule30AutomatonGroupSubgroups
open Ruliology.CellularAutomata.Rule30AutomatonGroupFractal.State

set_option autoImplicit false

/-! ## A rank bound over the two-element field -/

private def add {S : Type} (v w : S → Bool) : S → Bool := fun s => v s ^^ w s

private def Linear {S : Type} (h : (S → Bool) → Bool) : Prop :=
  ∀ v w, h (add v w) = (h v ^^ h w)

/-- Triangular tests on n vectors supported on L require at least n coordinates.
We eliminate a coordinate of the last vector. -/
private theorem triangular {S : Type} (h : Nat → (S → Bool) → Bool)
    (lin : ∀ i, Linear (h i)) (n : Nat) (v : Nat → S → Bool) (L : List S)
    (support : ∀ i, i < n → ∀ s, v i s = true → s ∈ L)
    (diag : ∀ i, i < n → h i (v i) = true)
    (off : ∀ i j, i < j → j < n → h i (v j) = false) : n ≤ L.length := by
  induction n generalizing v L with
  | zero => omega
  | succ n ih =>
    have ex : ∃ s, v n s = true := by
      apply Classical.byContradiction
      intro hn
      have eq : add (v n) (v n) = v n := by
        funext s
        have f : v n s ≠ true := fun e => hn ⟨s,e⟩
        simp [add, Bool.eq_false_iff.mpr f]
      have e := lin n (v n) (v n)
      rw [eq, diag n (by omega)] at e
      contradiction
    obtain ⟨s,hs⟩ := ex
    obtain ⟨l,r,er⟩ := List.append_of_mem (support n (by omega) s hs)
    let u := fun i => if v i s then add (v i) (v n) else v i
    have test (i j : Nat) (hi : i < n) : h i (u j) = h i (v j) := by
      unfold u
      split
      · rw [lin i, off i n hi (by omega), Bool.xor_false]
      · rfl
    have fin (i : Nat) (hi : i < n) (x : S) (hx : u i x = true) : x ∈ l ++ r := by
      have ne : x ≠ s := by
        rintro rfl
        cases e : v i x <;> simp [u,add,e,hs] at hx
      have m : x ∈ L := by
        cases e : v i x with
        | true => exact support i (by omega) x e
        | false =>
          apply support n (by omega)
          cases h' : v n x
          · cases b : v i s <;> simp [u,add,b,e,h'] at hx
          · rfl
      simpa [er, ne] using m
    have bd := ih u (l ++ r) fin (fun i hi => (test i i hi).trans (diag i (by omega)))
      (fun i j ij hj => (test i j (by omega)).trans (off i j ij (by omega)))
    simp only [er,List.length_append,List.length_cons] at *
    omega


/-! ## The finite-state model and the stencil sums -/

/-- A Moore machine reads the prefix, then reports the output on the
next white input. For a binary tree automorphism this determines the
output on a black input too, by complementation. -/
structure Machine where
  S : Type
  states : List S
  all : ∀ s, s ∈ states
  start : S
  go : S → Bool → S
  flag : S → Bool

def Machine.read (M : Machine) (s : M.S) : List Bool → M.S
  | [] => s
  | d :: p => M.read (M.go s d) p

def Machine.bit (M : Machine) (p : List Bool) : Bool := M.flag (M.read M.start p)

private theorem read_append (M : Machine) (p q : List Bool) (s : M.S) :
    M.read s (p ++ q) = M.read (M.read s p) q := by
  induction p generalizing s with
  | nil => rfl
  | cons d p ih => exact ih _

private def advance (M : Machine) (v : M.S → Bool) (s : M.S) : Bool :=
  v (M.go (M.go s false) false) ^^ v (M.go (M.go s false) true)

private def column (M : Machine) : Nat → M.S → Bool
  | 0 => M.flag
  | j+1 => advance M (column M j)

private def test (M : Machine) : Nat → (M.S → Bool) → Bool
  | 0, v => stencilSum 0 (fun p => v (M.read M.start p))
  | i+1, v => test M i (advance M v)

private theorem perm (x y z t : Bool) :
    ((x ^^ y) ^^ (z ^^ t)) = ((x ^^ z) ^^ (y ^^ t)) := by
  cases x <;> cases y <;> cases z <;> cases t <;> rfl

private theorem lin_test (M : Machine) (i : Nat) : Linear (test M i) := by
  induction i with
  | zero =>
    intro v w
    simp only [test,stencilSum,add]
    rw [perm (v _) (w _) (v _) (w _), perm (v _) (w _) (v _) (w _), perm]
  | succ i ih =>
    intro v w
    have a : advance M (add v w) = add (advance M v) (advance M w) :=
      funext fun s => perm _ _ _ _
    simp only [test,a,ih _ _]

private theorem stencils (M : Machine) (i j : Nat) :
    test M i (column M j) = stencilSum (i+j) M.bit := by
  have push (k l : Nat) : stencilSum (k+l) M.bit =
      stencilSum k (fun p => column M l (M.read M.start p)) := by
    induction l generalizing k with
    | zero => rfl
    | succ l ih =>
      rw [show k+(l+1) = (k+1)+l by omega,ih,stencilSum]
      simp only [read_append,Machine.read,column,advance]
  induction i generalizing j with
  | zero => exact (push 0 j).symm
  | succ i ih =>
    rw [test,← show column M (j+1) = advance M (column M j) from rfl,ih]
    rw [show i+(j+1) = i+1+j by omega]

/-- A one followed by d-1 zeros exhibits an invertible d by d minor
if its position u (counting from one) is at least d. -/
theorem state_test (M : Machine) (u d : Nat) (hd : d ≤ u)
    (peak : ∀ n, n+1 = u → stencilSum n M.bit = true)
    (gap : ∀ n, u < n+1 → n+1 < u+d → stencilSum n M.bit = false) :
    d ≤ M.states.length := by
  apply triangular (fun i => test M (u-1-i)) (fun i => lin_test M _) d (column M)
    M.states (fun _ _ s _ => M.all s)
  · intro i hi
    rw [stencils]
    exact peak _ (by omega)
  · intro i j ij hj
    rw [stencils]
    exact gap _ (by omega) (by omega)



/-! ## Reduction of the signed binomial law modulo a power of two -/

/-- Pascal applied a power of two times gives two terms. -/
private theorem jump (k : Nat) (z : Int) (j : Nat) :
    binomialParity (z + ↑((2:Nat)^k)) j =
      (binomialParity z j ^^
        if 2^k ≤ j then binomialParity z (j-2^k) else false) := by
  induction k generalizing z j with
  | zero =>
    cases j with
    | zero => simp
    | succ j => simpa using signed_pascal z j
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_two,Int.natCast_add,← Int.add_assoc,ih,ih,ih]
    by_cases h : 2^k ≤ j
    · by_cases h' : 2^k ≤ j-2^k
      · simp only [ite_eq_left h,ite_eq_left h',ite_eq_left (show 2^k+2^k ≤ j by omega),Nat.sub_sub]
        generalize binomialParity z j = x, binomialParity z (j-2^k) = y,
          binomialParity z (j-(2^k+2^k)) = w
        cases x <;> cases y <;> cases w <;> rfl
      · simp [h,h',show ¬ 2^k+2^k ≤ j by omega]
    · simp [h,show ¬ 2^k+2^k ≤ j by omega]

private theorem shift (k : Nat) (z : Int) (j : Nat) (hj : j < 2^k) (m : Int) :
    binomialParity (z + ↑((2:Nat)^k)*m) j = binomialParity z j := by
  have step (y : Int) : binomialParity (y + ↑((2:Nat)^k)) j = binomialParity y j := by
    rw [jump]
    simp [Nat.not_le.mpr hj]
  have pos (n : Nat) : binomialParity (z + ↑((2:Nat)^k)*↑n) j = binomialParity z j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.natCast_succ,Int.mul_add,Int.mul_one,← Int.add_assoc,step,ih]
  cases m with
  | ofNat n => exact pos n
  | negSucc n =>
    have neg (l : Nat) : binomialParity (z - ↑((2:Nat)^k)*↑l) j = binomialParity z j := by
      induction l with
      | zero => simp
      | succ l ih =>
        rw [Int.natCast_succ,Int.mul_add,Int.mul_one,← step (z - _)]
        rw [show z - (↑((2:Nat)^k)*↑l + ↑((2:Nat)^k)) + ↑((2:Nat)^k) =
          z - ↑((2:Nat)^k)*↑l by omega,ih]
    rw [show Int.negSucc n = -↑(n+1 : Nat) by omega,Int.mul_neg,← Int.sub_eq_add_neg]
    exact neg _

private theorem pascal_diag (u : Nat) : chooseParity u u = true ∧
    ∀ j, u < j → chooseParity u j = false := by
  induction u with
  | zero => exact ⟨rfl,fun j h => by cases j <;> first | rfl | omega⟩
  | succ u ih =>
    constructor
    · rw [chooseParity,ih.1,ih.2 _ (by omega)]
      rfl
    · intro j hj
      cases j with
      | zero => omega
      | succ j => rw [chooseParity,ih.2 _ (by omega),ih.2 _ (by omega)]; rfl

/-- The machine reports just the same stencil parities below p as w.
Pointwise correctness on the tested addresses is sufficient. -/
def Matches (M : Machine) (w : List State) (p : List Bool) (N : Nat) : Prop :=
  ∀ n, n+1 < N → stencilSum n M.bit = moment n w p

/-- The number of states required to match the signed word at dyadic
precision is at least the distance of its exponent sum to that modulus. -/
theorem signed_state_bound (M : Machine) (w : List State) (p : List Bool)
    (k u : Nat) (hu : u < 2^k)
    (res : ∃ z : Int, exponentSum w = ↑u + ↑((2:Nat)^k)*z)
    (fit : Matches M w p (2^k)) :
    min u (2^k-u) ≤ M.states.length := by
  obtain ⟨z,hz⟩ := res
  have eval (n : Nat) (hn : n+1 < 2^k) : stencilSum n M.bit = chooseParity u (n+1) := by
    rw [fit _ hn,moment_binomial,hz,shift _ _ _ hn]
    rfl
  apply state_test M u _ (Nat.min_le_left _ _)
  · intro n hn
    rw [eval _ (by omega),hn]
    exact (pascal_diag u).1
  · intro n lo hi
    rw [eval _ (by omega)]
    exact (pascal_diag u).2 _ lo


/-! ## Limits of signed actions -/

/-- A 2-adic integer represented by compatible least residues. -/
structure Address where
  val : Nat → Nat
  lt : ∀ k, val k < 2^k
  compat : ∀ k l, k ≤ l → val l % 2^k = val k

/-- The integer t or the integer -t in the dyadic completion. -/
def Ordinary (s : Address) : Prop :=
  ∃ t : Nat, (∀ k, s.val k = t % 2^k) ∨ (∀ k, (s.val k + t) % 2^k = 0)

/-- Each portrait depth and exponent precision can be matched together
by one signed group word. -/
def Approximates (f : List Bool → Bool) (s : Address) : Prop :=
  ∀ k B : Nat, ∃ w : List State,
    (∃ z : Int, exponentSum w = ↑(s.val k) + ↑((2:Nat)^k)*z) ∧
    ∀ p : List Bool, p.length ≤ B → f p = portrait w p

/-- The addresses in the order-n binomial stencil of Rule30AutomatonGroupFractal. -/
inductive Sample : Nat → List Bool → Prop
  | pair (x y : Bool) : Sample 0 [x,y]
  | more {n : Nat} {w : List Bool} : Sample n w → (b : Bool) →
      Sample (n+1) (w ++ [false,b])

private theorem sample_length {n : Nat} {p : List Bool} (h : Sample n p) :
    p.length = 2*(n+1) := by
  induction h with
  | pair => rfl
  | more _ _ ih => simp only [List.length_append,List.length_cons,List.length_nil]; omega

private theorem stencil_eq (n : Nat) (f g : List Bool → Bool)
    (h : ∀ p, Sample n p → f p = g p) : stencilSum n f = stencilSum n g := by
  induction n generalizing f g with
  | zero => simp only [stencilSum,h _ (.pair _ _)]
  | succ n ih =>
    simp only [stencilSum]
    apply ih
    intro p hp
    rw [h _ (.more hp false),h _ (.more hp true)]

/-- A finite test on the stencil addresses below any specified prefix.
The machine starts at that prefix and reads only the additional bits. -/
theorem limit_state_bound {f : List Bool → Bool} {s : Address} (app : Approximates f s)
    (M : Machine) (p : List Bool) (k : Nat)
    (ok : ∀ n, n+1 < 2^k → ∀ q, Sample n q → M.bit q = f (p ++ q)) :
    min (s.val k) (2^k - s.val k) ≤ M.states.length := by
  obtain ⟨w,r,hit⟩ := app k (p.length + 2*2^k)
  apply signed_state_bound M w p k _ (s.lt k) r
  intro n hn
  unfold moment
  apply stencil_eq
  intro q hq
  rw [ok n hn q hq, hit _ (by rw [List.length_append,sample_length hq]; omega)]

private theorem reduce (a i j : Nat) (ij : i ≤ j) :
    (a % 2^j) % 2^i = a % 2^i := by
  apply Nat.mod_mod_of_dvd
  exact Nat.pow_dvd_pow 2 ij

private theorem neg_reduce (s : Address) (i j t : Nat) (ij : i ≤ j) :
    (s.val i + t) % 2^i = (s.val j + t) % 2^i := by
  rw [← s.compat i j ij,Nat.mod_add_mod]

private theorem bounded (s : Address) (b : Nat)
    (h : ∀ k, min (s.val k) (2^k - s.val k) ≤ b) :
    ∃ t ≤ b, (∀ k, s.val k = t % 2^k) ∨ (∀ k, (s.val k + t) % 2^k = 0) := by
  let m := b+b+1
  have big : b+b < 2^m := by have := Nat.lt_two_pow_self (n := m); omega
  have dich (j : Nat) (mj : m ≤ j) :
      (s.val m ≤ b ∧ s.val j = s.val m) ∨
      (b < s.val m ∧ 2^j - s.val j ≤ b ∧ 2^j - s.val j = 2^m - s.val m) := by
    have r := h j
    have hj := s.lt j
    have hm := s.lt m
    by_cases low : s.val j ≤ b
    · have e := s.compat _ _ mj
      rw [Nat.mod_eq_of_lt (by omega)] at e
      omega
    have c := neg_reduce s m j (2^j - s.val j) mj
    rw [Nat.add_sub_of_le (by omega),Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 mj)] at c
    let t := s.val m + (2^j - s.val j)
    have cp : t % 2^m = 0 := c
    have a : 0 < t ∧ t < 2^m + 2^m := by unfold t; omega
    have e : t = 2^m := by
      by_cases lt : t < 2^m
      · rw [Nat.mod_eq_of_lt lt] at cp; omega
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at cp
      omega
    unfold t at e
    omega
  by_cases small : s.val m ≤ b
  · refine ⟨s.val m,small,Or.inl ?_⟩
    intro k
    have e := dich (max m k) (by omega)
    rw [← s.compat k (max m k) (by omega),show s.val (max m k) = s.val m by omega]
  · have e := h m
    refine ⟨2^m - s.val m,by omega,Or.inr ?_⟩
    intro k
    let j := max m k
    have l := dich j (by unfold j; omega)
    have hj := s.lt j
    rw [neg_reduce s k j _ (by unfold j; omega),
        show s.val j + (2^m - s.val m) = 2^j by omega]
    exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by unfold j; omega))

/-- In the closure of the signed group, a finite machine below one
prefix forces the limiting exponent to be an ordinary integer, bounded
in absolute value by the machine size. -/
theorem finite_state_exponent {f : List Bool → Bool} {s : Address}
    (app : Approximates f s) (M : Machine) (p : List Bool)
    (ok : ∀ n q, Sample n q → M.bit q = f (p ++ q)) :
    ∃ t ≤ M.states.length, (∀ k, s.val k = t % 2^k) ∨ (∀ k, (s.val k + t) % 2^k = 0) :=
  bounded s _ (fun k => limit_state_bound app M p k (fun n _ => ok n))



/-! ## The power of a group word with exponent sum one -/

/-- In particular g = [State.a] is Rule 30 with the two exterior
bits white, since genOfPair false false = State.a. -/
def timeFlag (g : List State) (s : Address) (q : List Bool) : Bool :=
  portrait (wordPower g (s.val (q.length+1))) q

private theorem extract (w : List State) (p : List Bool) :
    (act w (p ++ [false]))[p.length]? = some (portrait w p) := by
  induction p generalizing w with
  | nil => rfl
  | cons d p ih =>
    simpa only [List.cons_append,act,List.length_cons,List.getElem?_cons_succ,portrait,subword]
      using ih (below w d)

private theorem power_residue (w : List State) (a : Nat) (q : List Bool) :
    portrait (wordPower w a) q = portrait (wordPower w (a % 2^(q.length+1))) q := by
  apply Option.some.inj
  rw [← extract,← extract,power_mod (q.length+1) w a _ (by simp)]

private theorem exponent_power (g : List State) (one : exponentSum g = 1) (t : Nat) :
    exponentSum (wordPower g t) = ↑t := by
  have mul (u v : List State) : exponentSum (u ++ v) = exponentSum u + exponentSum v := by
    induction u with
    | nil => simp [exponentSum]
    | cons d u ih =>
      simp only [List.cons_append,exponentSum,ih]
      omega
  induction t with
  | zero => rfl
  | succ t ih => rw [wordPower,mul,one,ih]; omega

/-- A 2-adic power of an exponent-one word is a signed-action limit
with precisely this dyadic exponent. -/
theorem power_approximates (g : List State) (one : exponentSum g = 1) (s : Address) :
    Approximates (timeFlag g s) s := by
  intro k B
  let m := max k (B+1)
  refine ⟨wordPower g (s.val m),⟨↑(s.val m / 2^k),?_⟩,?_⟩
  · rw [exponent_power g one,← s.compat k m (by unfold m; omega),
        ← Int.natCast_mul,← Int.natCast_add,Nat.mod_add_div]
  · intro p hp
    rw [power_residue g (s.val m),s.compat _ _ (by unfold m; omega)]
    rfl

private theorem power_neg (g : List State) (s : Address) (t : Nat)
    (h : ∀ k, (s.val k + t) % 2^k = 0) (q : List Bool) :
    timeFlag g s q = portrait (undo (wordPower g t)) q := by
  let n := q.length + 1
  let x := q ++ [false]
  have e' := power_mod n g (t + s.val n) x (by simp [x,n])
  rw [Nat.add_comm t (s.val n),h, Nat.add_comm (s.val n) t, power_add,act_append,wordPower,act_nil] at e'
  have r := congrArg (act (undo (wordPower g t))) e'
  rw [undo_left] at r
  unfold timeFlag
  apply Option.some.inj
  rw [← extract,← extract]
  exact congrArg (fun l => l[q.length]?) r

private def words : Nat → List (List State)
  | 0 => [[]]
  | n+1 => [a,b,c,ai,bi,ci].flatMap (fun d => (words n).map (d :: ·))

private theorem words_cover (w : List State) : w ∈ words w.length := by
  induction w with
  | nil => simp [words]
  | cons d w ih =>
    rw [List.length_cons,words]
    exact List.mem_flatMap.mpr ⟨d,by cases d <;> simp,List.mem_map.mpr ⟨w,ih,rfl⟩⟩

private theorem size (w : List State) (d : Bool) : (below w d).length = w.length := by
  induction w with
  | nil => rfl
  | cons s w ih => simp only [below,List.length_cons,ih]

private theorem sub_size (w : List State) (q : List Bool) :
    (subword w q).length = w.length := by
  induction q generalizing w with
  | nil => rfl
  | cons b q ih => exact (ih (below w b)).trans (size w b)

private theorem realize (w : List State) (p : List Bool) :
    ∃ M : Machine, ∀ q, M.bit q = portrait w (p ++ q) := by
  let W := words w.length
  have mem (u : List State) (e : u.length = w.length) : u ∈ W := by
    unfold W
    rw [← e]
    exact words_cover u
  let A := {u : List State // u ∈ W}
  have go (u : A) (d : Bool) : below u.val d ∈ W := by
    have all (n : Nat) (v : List State) (hv : v ∈ words n) : v.length = n := by
      induction n generalizing v with
      | zero => simp [words] at hv; simp [hv]
      | succ n ih =>
        rw [words] at hv
        obtain ⟨d,_,r⟩ := List.mem_flatMap.mp hv
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp r
        rw [List.length_cons,ih z hz]
    exact mem _ ((size _ _).trans (all _ _ u.property))
  let M : Machine := ⟨A, W.attach, fun s => List.mem_attach W s,
    ⟨subword w p,mem _ (sub_size w p)⟩,
    fun u d => ⟨below u.val d, go u d⟩, fun u => output u.val false⟩
  have h (u : A) (q : List Bool) : (M.read u q).val = subword u.val q := by
    induction q generalizing u with
    | nil => rfl
    | cons b q ih => exact ih (M.go u b)
  have sub (v : List State) (r t : List Bool) :
      subword v (r ++ t) = subword (subword v r) t := by
    induction r generalizing v with
    | nil => rfl
    | cons d r ih => exact ih _
  refine ⟨M,fun q => ?_⟩
  change output (M.read M.start q).val false = output (subword w (p ++ q)) false
  rw [h,sub]

/-- On any single cylinder, even matching just the stencil addresses
requires the time to be an ordinary integer. Conversely every integer
time is finite-state on the full tree. The statement works for every
signed word of exponent sum one. -/
theorem finite_state_iff (g : List State) (one : exponentSum g = 1) (s : Address)
    (p : List Bool) :
    (∃ M : Machine, ∀ n q, Sample n q → M.bit q = timeFlag g s (p ++ q)) ↔ Ordinary s := by
  constructor
  · rintro ⟨M,hM⟩
    obtain ⟨t,_,h⟩ := finite_state_exponent (power_approximates g one s) M p hM
    exact ⟨t,h⟩
  · rintro ⟨t,pos | neg⟩
    · obtain ⟨M,m⟩ := realize (wordPower g t) p
      refine ⟨M,fun n q _ => ?_⟩
      rw [m,timeFlag,pos,power_residue g t]
    · obtain ⟨M,m⟩ := realize (undo (wordPower g t)) p
      exact ⟨M,fun _ q _ => (m q).trans (power_neg g s t neg _).symm⟩

/-- Actual right-edge Rule 30 with blank exterior. This version asks
for the entire output machine below the specified prefix. -/
theorem rule30_time_iff (s : Address) (p : List Bool) :
    (∃ M : Machine, ∀ q, M.bit q = timeFlag [genOfPair false false] s (p ++ q)) ↔
      Ordinary s := by
  let g := [genOfPair false false]
  constructor
  · rintro ⟨M,hm⟩
    exact (finite_state_iff g rfl s p).mp ⟨M,fun _ q _ => hm q⟩
  · rintro ⟨t,pos | neg⟩
    · obtain ⟨M,m⟩ := realize (wordPower g t) p
      refine ⟨M,fun q => ?_⟩
      rw [m,timeFlag,pos]
      exact power_residue g t _
    · obtain ⟨M,m⟩ := realize (undo (wordPower g t)) p
      exact ⟨M,fun q => (m q).trans (power_neg g s t neg _).symm⟩

end Ruliology.CellularAutomata.Rule30FiniteStateTime
