module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Diagonals
public import Ruliology.CellularAutomata.Rule30RightPeriods
public import Ruliology.CellularAutomata.Rule30Window
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Four possible center pasts from a singleton eastern row

Give sites 1 through u+1 of the single black seed at any age u ≥ 4.
Among all Rule 30 evolutions with this observation, at any matching date
t+3, there are at most four triples of center bits at t, t+1 and t+2
(`tip_uniform`). The competitors need not have finite support. The bound
is attained at u = 7 even for the entire strict east (`tip_sharp`).
If the observation stops at the black tip, u = 4 allows all eight triples
(`tip_all_eight`). No present center bit is supplied.

Scan the common word from east to west. Six old bits determine the three
earlier bits of a column. The 64 windows reduce to 20 states. The outer
nine diagonals repeat every 32 ticks by `Rule30RightPeriods.per_upper`
and `per_mono_le`. Starting with the first white beyond the tip and these
nine cells leaves either at most four states or a set covered by one of
16 groups. Each group emits at most four triples and the invariant survives
every further shared bit. Ages 4 to 8 use the shorter observations directly.
The kernel checks the finite tables. No conclusion on eventual periodicity
of the center follows here.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30TipPast

open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30RightPeriods Rule30Realization

set_option autoImplicit false
set_option maxHeartbeats 6000000

/-! ### A three-step cone
The least significant bit is the oldest bit in time or the westernmost in space.
The two neighboring six-bit windows overlap in five old sites.
-/

abbrev History := Nat → Int → Bool
def Law (x : History) :=
  ∀ t i, x (t+1) i = rule (x t (i-1)) (x t i) (x t (i+1))

def bits : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, f => (f 0).toNat + 2 * bits n (fun i => f (i+1))

def past (x : History) (t h : Nat) := bits h (fun i => x (t+i) 0)
def east (x : History) (a w : Nat) := bits w (fun i => x a (1+i))
def Joint (x : History) (t h w c y : Nat) :=
  past x t h = c ∧ east x (t+h) w = y

def hop (r : Nat) := r ^^^ ((r >>> 1) ||| (r >>> 2))
def spine : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, r => (r.testBit n).toNat + 2 * spine n (hop r)

def move : Nat → Nat → Nat
  | 0, r => r
  | n+1, r => move n (hop r)

def now (h w r : Nat) := move h r % 2^w

def Start (x : History) (t h w r : Nat) :=
  ∀ i : Nat, i<2*h+w → r.testBit i = x t (1-h+↑i)

variable {x : History} {t h w c y i r n : Nat}

theorem bits_lt (n : Nat) (f : Nat → Bool) : bits n f < 2^n := by
  induction n generalizing f with
  | zero => simp [bits]
  | succ n ih =>
    rw [bits,Nat.pow_succ]
    have a := ih (fun i => f (i+1))
    cases f 0 <;> simp <;> omega

theorem bits_get {f : Nat → Bool} (a : i<n) : (bits n f).testBit i = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [bits]
    cases i with
    | zero =>
      simp only [Nat.testBit_zero]
      cases f 0 <;> simp only [Bool.toNat] <;> simp
    | succ i =>
      rw [Nat.testBit_succ,show ((f 0).toNat + 2 * bits n (fun j => f (j+1)))/2 =
        bits n (fun j => f (j+1)) by
          have bound : (f 0).toNat ≤ 1 := by cases f 0 <;> decide
          omega]
      exact ih (f:=fun j => f (j+1)) (by omega)

theorem eq_mod {f : Nat → Bool} (a : ∀ i<n, r.testBit i = f i) :
    bits n f = r%2^n := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [← Nat.mod_eq_of_lt (bits_lt n f),Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases b : j<n
  · rw [a j b,bits_get b]
  rw [decide_eq_false b]
  rfl

theorem get_start (x : History) (t h w : Nat) :
    ∃ r<2^(2*h+w), Start x t h w r := by
  refine ⟨_,bits_lt (2*h+w) (fun i : Nat => x t (1-h+↑i)),?_⟩
  intro i a
  exact bits_get a

theorem advance (law : Law x) (a : Start x t (h+1) w r) :
    Start x (t+1) h w (hop r) := by
  intro i l
  rw [hop,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
    a i (by omega),a (1+i) (by omega),a (2+i) (by omega),law,rule]
  rw [show (1:Int)-↑(h+1)+↑i=1-↑h+↑i-1 by omega,
    show (1:Int)-↑(h+1)+↑(1+i)=1-↑h+↑i by omega,
    show (1:Int)-↑(h+1)+↑(2+i)=1-↑h+↑i+1 by omega]

theorem read (law : Law x) (a : Start x t h w r) :
    Joint x t h w (spine h r) (now h w r) := by
  induction h generalizing t r with
  | zero =>
    refine ⟨rfl,?_⟩
    exact eq_mod (r:=r) (n:=w) (f:=fun i : Nat => x t (1+i)) (by
      intro i b
      simpa using a i (by omega))
  | succ h ih =>
    obtain ⟨c,y⟩ := ih (advance law a)
    constructor
    · rw [past,bits,spine,a h (by omega),show (1:Int)-↑(h+1)+↑h=0 by omega]
      unfold past at c
      simp only [Nat.add_zero,Nat.add_comm _ 1,Nat.add_left_comm,Nat.add_assoc] at c ⊢
      rw [c]
    rw [show t+(h+1)=t+1+h by omega]
    exact y

def slide (x : History) (i : Nat) : History := fun t j => x t (↑i + j)
def localSix (x : History) (t i : Nat) := bits 6 (fun j : Nat => x t (↑i-2+↑j))
variable {x : History} {t i k s r : Nat} {b a : Bool}

theorem shifted (law : Law x) (i : Nat) : Law (slide x i) := by
  intro t j
  simp only [slide]
  rw [law,Int.add_assoc,Int.add_sub_assoc]

theorem link (law : Law x) (t i : Nat) :
    ∃ r<128, localSix x t i = r%64 ∧ localSix x t (i+1) = r/2 ∧
      now 3 1 r = (x (t+3) (↑i+1)).toNat ∧ past (slide x i) t 3 = spine 3 r := by
  obtain ⟨r,l,m⟩ := get_start (slide x i) t 3 1
  change r<128 at l
  obtain ⟨c,y⟩ := read (shifted law i) m
  refine ⟨r,l,?_,?_,?_,c⟩
  · apply eq_mod (n:=6)
    intro j h
    rw [m j (by omega)]
    unfold slide
    congr 1
    omega
  · have z : localSix x t (i+1) = (r/2)%2^6 := by
      apply eq_mod
      intro j h
      rw [← Nat.testBit_succ,m _ (by omega)]
      unfold slide
      congr 1
      omega
    exact z.trans (Nat.mod_eq_of_lt (by omega))
  rw [← y]
  simp [east,bits,slide]

/-! ### The westward scan
The tables are little-endian packed integers. Each of 64 windows has a
five-bit class. Each class has a three-bit output and two five-bit successors.
A group is a 20-bit mask. A transition code below 16 names a group, and
a larger code minus 16 lists four five-bit slots, with repetitions allowed.
The table names are used only through the checks below.
-/

def classes : Nat := 0x930b15a9286b0a41c1ee930b15a928398a41c033930b15a9286b0a41c1ee6b0a45a928398a418820

def labelTab : Nat := 0x5a10d816a7bca0

def jumpTab : Nat := 0x312584e516906f69148310410c904185856160e6156939460

def tipTab : Nat := 0xff9276e51d79678e41dfa26ef1177e650f813ff266ed117f648fc19fc25ef91378640e01

def primTab : Nat := 0x4105a00b2cd13124039770009a00c5dd041260397549e6800c45400006045b239659a2f54800004049343167880c444d616204134018bb8004d0e62e20311344a3901155800002048904a0982504c00000003175

def groups : Nat := 0x4864005980484502212808650049a00252811a108a440058822052810a3080548058a00492811230

def moves : Nat := 0x41849a717f5062280000f41049a6f6e80001a0000c4a0482716c800016000093cc482716e80000e000054a0599cc2c5249660000e412599cc5c4000040000030a389851c4000140000838e5898b2c40000c00004

def outputTab : Nat := 0x820018a400c203986118820398a4398202906200020000a439860390620182001ca401cc439462

def earlyTab : Nat := 0xc412906201cc439820398a431462

def field (z k j : Nat) := (z >>> (j*k))%2^k
def state (x : History) (t i : Nat) := field classes 5 (localSix x t i)
def emit (s : Nat) := field labelTab 3 s
def jump (b : Bool) (s : Nat) := field jumpTab 5 (20*b.toNat+s)
def InGroup (d s : Nat) : Bool := (field groups 20 d).testBit s
def succCode (d : Nat) (b : Bool) := field moves 21 (16*b.toNat+d)
def decoded (d : Nat) := field outputTab 20 d

def Contains (z s : Nat) := ∃ j : Fin 4, s=field z 5 j.val
def Packs (d s : Nat) := if d<16 then InGroup d s = true else Contains (d-16) s

instance (z s : Nat) : Decidable (Contains z s) := by unfold Contains; infer_instance
instance (d s : Nat) : Decidable (Packs d s) := by unfold Packs; infer_instance

theorem local_table : ∀ r : Fin 128, ∀ b : Bool, now 3 1 r.val=b.toNat →
    field classes 5 (r.val%64) < 20 ∧
    field classes 5 (r.val%64) = jump b (field classes 5 (r.val/2)) ∧
    emit (field classes 5 (r.val%64)) = spine 3 r.val := by decide +kernel

variable {x : History}

theorem transition (law : Law x) (t i : Nat) :
    state x t i < 20 ∧
    state x t i = jump (x (t+3) (↑i+1)) (state x t (i+1)) ∧
    emit (state x t i) = past (slide x i) t 3 := by
  obtain ⟨r,b,a,c,d,e⟩ := link law t i
  unfold state
  rw [a,c,e]
  exact local_table ⟨r,b⟩ _ d

theorem head (law : Law x) (t : Nat) : emit (state x t 0) = past x t 3 := by
  have e : slide x 0=x := by funext t i; simp [slide]
  rw [(transition law t 0).2.2,e]

theorem moves_ok : ∀ d : Fin 16, ∀ b : Bool, ∀ s : Fin 20, InGroup d.val s.val →
    Packs (succCode d.val b) (jump b s.val) := by decide +kernel

theorem outputs_ok : ∀ d : Fin 16, ∀ s : Fin 20, InGroup d.val s.val →
    Contains (decoded d.val) (emit s.val) := by decide +kernel

variable {α : Type} {f : α → Nat}
def Four (f : α → Nat) := ∃ g : Fin 4 → Nat, ∀ x, ∃ i, f x = g i
def Ready (f : α → Nat) :=
  Four f ∨ ∃ d : Fin 16, ∀ x, InGroup d.val (f x) = true

theorem mapped (ok : Four f) (k : Nat → Nat) : Four (fun x => k (f x)) := by
  obtain ⟨g,a⟩ := ok
  refine ⟨fun i => k (g i),?_⟩
  intro x
  obtain ⟨i,h⟩ := a x
  exact ⟨i,congrArg k h⟩

theorem small (z : Nat) (p : ∀ x, Contains z (f x)) : Four f :=
  ⟨fun i => field z 5 i.val,p⟩

theorem packed (d : Nat) (p : ∀ x, Packs d (f x)) : Ready f := by
  unfold Packs at p
  by_cases h : d<16
  · simp only [ite_eq_left h] at p
    exact Or.inr ⟨⟨d,h⟩,p⟩
  simp only [ite_eq_right h] at p
  exact Or.inl (small (d-16) p)

theorem next (ok : Ready f) (valid : ∀ x, f x<20) (b : Bool) :
    Ready (fun x => jump b (f x)) := by
  rcases ok with a|⟨d,g⟩
  · exact Or.inl (mapped a (jump b))
  exact packed (succCode d b) (fun i => moves_ok d b ⟨_,valid i⟩ (g i))

theorem finish (ok : Ready f) (valid : ∀ x, f x<20) :
    Four (fun x => emit (f x)) := by
  rcases ok with a|⟨d,g⟩
  · exact mapped a emit
  exact small (decoded d) (fun i => outputs_ok d ⟨_,valid i⟩ (g i))

/-! ### The singleton right edge and a common continuation -/

def rim (s i : Nat) : Bool := (field tipTab 9 s).testBit i

theorem rim_ok : ∀ s : Fin 32, ∀ j : Fin 9,
    (Rule30Window.row 32 s.val).testBit (32 + s.val - j.val) = rim s.val j.val := by
  decide +kernel

theorem phases (u j : Nat) (hj : j < 9) : cell u (↑u-↑j) = rim (u%32) j := by
  have p : Per 8 32 := per_upper 8 (by decide)
  have h := (per_mono_le (i := j) (by omega) p).mul (u / 32) (u % 32)
  rw [Nat.mul_comm (u / 32) 32, Nat.mod_add_div] at h
  have s : u % 32 < 32 := Nat.mod_lt _ (by decide)
  have tab := rim_ok ⟨u % 32,s⟩ ⟨j,hj⟩
  change (Rule30Window.row 32 (u%32)).testBit (32 + u%32 - j) = rim (u%32) j at tab
  rw [Rule30Window.row_testBit _ _ (by omega)] at tab
  change R j u = _
  rw [h]
  unfold R
  rw [show (↑(u%32):Int)-↑j = ↑(32+u%32-j : Nat)-(32:Nat) by omega]
  exact tab

/-- A compatible history can start on any row at any valid date. -/
structure Candidate (f : Nat → Bool) (w : Nat) where
  x : History
  t : Nat
  law : Law x
  data : ∀ j : Nat, j<w → x (t+3) (↑j+1) = f j

variable {f : Nat → Bool} {w n s k i : Nat}

def trace (i : Nat) (a : Candidate f w) := state a.x a.t i
def reading (a : Candidate f w) := past a.x a.t 3
def Few (f : Nat → Bool) (w : Nat) := Four (@reading f w)

theorem in_range (i : Nat) (a : Candidate f w) : trace i a < 20 :=
  (transition a.law a.t i).1

theorem left (small : i<w) (a : Candidate f w) :
    trace i a = jump (f i) (trace (i+1) a) := by
  rw [← a.data i small]
  exact (transition a.law a.t i).2.1

theorem to_reading (a : Candidate f w) : reading a = emit (trace 0 a) :=
  (head a.law a.t).symm

theorem west (room : i ≤ w) (ok : Ready (@trace f w i)) : Few f w := by
  induction i with
  | zero =>
    have r := finish ok (in_range 0)
    change Four (@reading f w)
    rw [show @reading f w=(fun a => emit (trace 0 a)) by funext a; exact to_reading a]
    exact r
  | succ i ih =>
    apply ih (by omega)
    rw [show @trace f w i=(fun a => jump (f i) (trace (i+1) a)) by
      funext a; exact left (by omega) a]
    exact next ok (in_range (i+1)) _

def run (s : Nat) : Nat → Nat → Nat
  | 0, u => jump false u
  | d+1, u => jump (rim s d) (run s d u)

def Ends (f : Nat → Bool) (k s n : Nat) :=
  f k=false ∧ ∀ d : Nat, d<n → f (k-1-d)=rim s d

theorem scan (right : k<w) (room : n ≤ k) (endp : Ends f k s n)
    (a : Candidate f w) :
    trace (k-n) a = run s n (trace (k+1) a) := by
  induction n with
  | zero => rw [Nat.sub_zero, left right,endp.1]; rfl
  | succ n ih =>
    rw [left (by omega),show k-(n+1)+1=k-n by omega,
      ih (by omega) ⟨endp.1,fun j h => endp.2 j (by omega)⟩,
      show k-(n+1)=k-1-n by omega,endp.2 _ (by omega),run]

theorem admission : ∀ j : Fin 32, ∀ p : Fin 20,
    Packs (field primTab 21 j.val) (run j.val 9 p.val) := by decide +kernel

theorem nine (large : 9 ≤ k) (right : k<w) (l : s<32) (endp : Ends f k s 9) : Few f w := by
  apply west (i:=k-9) (by omega)
  apply packed (field primTab 21 s)
  intro a
  rw [scan right large endp a]
  exact admission ⟨s,l⟩ ⟨_,in_range (k+1) a⟩

def line (u j : Nat) := cell u (↑j+1)

theorem suffix (u n : Nat) (h : n ≤ 9) (l : n ≤ u) :
    Ends (line u) u (u%32) n := by
  refine ⟨cell_eq_false_of_gt u _ (by omega),?_⟩
  intro j b
  unfold line
  rw [show (↑(u-1-j):Int)+1=↑u-↑j by omega,phases _ _ (by omega)]

theorem early : ∀ j : Fin 5, ∀ p : Fin 20, let u := 4+j.val
    Contains (field earlyTab 20 (j.val+1)) (emit (run u u p.val)) := by
  decide +kernel

theorem opening (u : Nat) (lo : 4 ≤ u) (hi : u ≤ 8) : Few (line u) (u+1) := by
  apply small (field earlyTab 20 (u-3))
  intro a
  have v := scan (show u<u+1 by omega) (Nat.le_refl _) (suffix u u (by omega) (by omega)) a
  rw [Nat.sub_self,Nat.mod_eq_of_lt (show u<32 by omega)] at v
  have q := early ⟨u-4,by omega⟩ ⟨_,in_range (u+1) a⟩
  dsimp only at q
  rw [show 4+(u-4)=u by omega,show u-4+1=u-3 by omega] at q
  rw [to_reading,v]
  exact q

/-- Even arbitrary competing fields see at most four triples. -/
theorem four (u : Nat) (lo : 4 ≤ u) : Few (line u) (u+1) := by
  by_cases small : u ≤ 8
  · exact opening u lo small
  exact nine (k:=u) (by omega) (by omega) (by omega) (suffix u 9 (by decide) (by omega))

/-- At any singleton age at least four, one list of four codes works for every
competing history and every matching date. Bit zero is the oldest center bit. -/
theorem tip_uniform (u : Nat) (lo : 4 ≤ u) :
    ∃ g : Fin 4 → Nat, ∀ x : History, Law x → ∀ t : Nat,
      (∀ i : Nat, 1 ≤ i → i ≤ u + 1 → x (t+3) i=cell u i) →
      ∃ j, past x t 3=g j := by
  obtain ⟨g,ok⟩ := four u lo
  refine ⟨g,?_⟩
  intro x law t eqs
  apply ok ⟨x,t,law,?_⟩
  intro j h
  unfold line
  rw [show (↑j:Int)+1=↑(j+1:Nat) by omega]
  exact eqs _ (by omega) (by omega)

/-! ### Sharpness and the need for a white cell beyond the tip -/

def simple (s : Nat) := evol (fun j => s.testBit (j+2).toNat)
def choose4 (c : Nat) := [512,255,274,36,123,14,67,157][c]!

theorem demo4 : ∀ c : Fin 8, let x := simple (choose4 c.val)
    past x 0 3=c.val ∧ ∀ j : Fin 4, x 3 (↑j.val+1)=line 4 j.val := by decide +kernel

/-- Stopping at the black tip at age four admits every triple. -/
theorem tip_all_eight (c : Fin 8) :
    ∃ x, Law x ∧ past x 0 3=c.val ∧ ∀ i : Nat, 1 ≤ i → i ≤ 4 → x 3 i=cell 4 i := by
  obtain ⟨a,b⟩ := demo4 c
  refine ⟨simple (choose4 c.val),fun _ _ => rfl,a,?_⟩
  intro i lo hi
  have k := b ⟨i-1,by omega⟩
  simp only [line,show (↑(i-1:Nat):Int)+1=↑i by omega] at k
  exact k

def code (c : Nat) := [4649,68,5771,3559][c]!
def old (c : Nat) (j : Int) :=
  if j<5 then (code c).testBit (j+2).toNat
  else (code c).testBit (7+(j-5).toNat%3)

theorem seven_finite : ∀ c : Fin 4, let x := evol (old c.val)
    past x 0 3=c.val+2 ∧ ∀ j : Fin 10, x 3 (↑j.val+1)=line 7 j.val := by decide +kernel

theorem repeat_tail {x : History} (law : Law x) (k : Int)
    (eq : ∀ j : Int, k ≤ j → x 0 (j+3)=x 0 j) (n : Nat) :
    ∀ j : Int, k+n ≤ j → x n (j+3)=x n j := by
  induction n with
  | zero => simpa using eq
  | succ n ih =>
    intro j l
    rw [law,law,show j+3-1=j-1+3 by omega,show j+3+1=j+1+3 by omega,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem white_east (c : Nat) (j : Int) (lo : 8 ≤ j) :
    evol (old c) 3 (j+3)=evol (old c) 3 j := by
  apply repeat_tail (x:=evol (old c)) (fun _ _ => rfl) 5 _ 3 j (by omega)
  intro i l
  simp only [evol,old,ite_eq_right (show ¬i+3<5 by omega),ite_eq_right (show ¬i<5 by omega)]
  rw [show (i+3-5).toNat%3=(i-5).toNat%3 by omega]

/-- Four alternative triples survive even if we give the entire
semi-infinite eastern row of the singleton at age seven. -/
theorem tip_sharp (c : Fin 4) :
    ∃ x, Law x ∧ past x 0 3=c.val+2 ∧ ∀ i : Nat, 1 ≤ i → x 3 i=cell 7 i := by
  obtain ⟨a,b⟩ := seven_finite c
  refine ⟨evol (old c.val),fun _ _ => rfl,a,?_⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro l
    by_cases hi : i ≤ 10
    · have k := b ⟨i-1,by omega⟩
      simp only [line,show (↑(i-1:Nat):Int)+1=↑i by omega] at k
      exact k
    have u := white_east c.val (↑(i-3:Nat)) (by omega)
    rw [show (↑(i-3:Nat):Int)+3=↑i by omega] at u
    rw [u,ih _ (by omega) (by omega),cell_eq_false_of_gt _ _ (by omega),cell_eq_false_of_gt _ _ (by omega)]

end Ruliology.CellularAutomata.Rule30TipPast
