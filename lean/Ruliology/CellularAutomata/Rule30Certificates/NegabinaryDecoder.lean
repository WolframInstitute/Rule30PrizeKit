module

public import Ruliology.CellularAutomata.Rule30Jen

/-! The thirteen-stream band of `Rule30NegabinaryTripling`. `thirteen` reduces aperiodicity of some `101`
indicator among thirteen consecutive columns to a backward decoder (`Decoder`) by pigeonhole and `Rule30Jen`.
`decoder` proves the decoder at every column: six consecutive `101` records of the thirteen interior sites of a
fifteen-cell window, with its next terminal state (the first fourteen cells and the OR of the last two), determine
the terminal state one tick earlier. The proof of `base` uses four bit-sliced checks by `decide +kernel`. Each
cell position of all 32,768 terminal rows is one bit of one integer, and the lemmas after it read one bit back as
the statement for one row and tie rows to Rule 30's cells. -/

@[expose] public section

/-! A local backward decoder implies that every thirteen
consecutive columns include one whose 101 indicator is not eventually periodic. -/
namespace Ruliology.CellularAutomata.Rule30NegabinaryTripling.Pulse
open Ruliology.CellularAutomata.Rule30Jen


def pulse (t : Nat) (i : Int) : Bool :=
  cell t (i-1) && !cell t i && cell t (i+1)

def block : Nat → Nat → Int → Nat
  | 0, _, _ => 0
  | n+1, t, x => (cell t x).toNat + 2 * block n t (x+1)

def word (t : Nat) (x : Int) : Nat := block 15 t x
def norm (w : Nat) : Nat := w % 16384 + 16384 * ((w / 8192 % 2) ||| (w / 16384 % 2))

def labels : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, w => (if w%8 = 5 then 1 else 0) + 2 * labels n (w/2)

def mask (w : Nat) := labels 13 w

def Decoder (x : Int) : Prop :=
  ∀ a b : Nat, 5 ≤ a → 5 ≤ b →
  (∀ k : Nat, k ≤ 5 → mask (word (a-k) x) = mask (word (b-k) x)) →
  norm (word (a+1) x) = norm (word (b+1) x) → norm (word a x) = norm (word b x)

theorem label_step (n t : Nat) (x : Int) :
    labels (n+1) (block (n+3) t x) =
      (pulse t (x+1)).toNat + 2 * labels n (block (n+2) t (x+1)) := by
  rw [labels, block]
  have drop : ((cell t x).toNat + 2 * block (n+2) t (x+1))/2 = block (n+2) t (x+1) := by
    cases cell t x <;> simp <;> omega
  rw [drop]
  congr 1
  rw [block, block]
  simp only [pulse, Int.add_sub_cancel]
  cases cell t x <;> cases cell t (x+1) <;> cases cell t (x+1+1) <;>
    simp <;> omega

theorem labels_eq (n t u : Nat) (x : Int)
    (h : ∀ i : Int, x+1 ≤ i → i ≤ x+n → pulse t i = pulse u i) :
    labels n (block (n+2) t x) = labels n (block (n+2) u x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [label_step, label_step, h (x+1) (by omega) (by omega),
      ih (x+1) (fun i h₁ h₂ => h i (by omega) (by omega))]

theorem common (x : Int) (n : Nat)
    (h : ∀ i : Int, x+1 ≤ i → i ≤ x+n → EventuallyPeriodic (fun t => pulse t i)) :
    ∃ T P : Nat, 0 < P ∧ ∀ i : Int, x+1 ≤ i → i ≤ x+n →
      ∀ t : Nat, T ≤ t → pulse (t+P) i = pulse t i := by
  induction n with
  | zero => exact ⟨0, 1, by decide, fun i hi hj => by omega⟩
  | succ n ih =>
    obtain ⟨T,P,hP,e⟩ := ih (fun i a b => h i a (by omega))
    obtain ⟨U,Q,hQ,f⟩ := h (x+n+1) (by omega) (by omega)
    refine ⟨max T U, P*Q, Nat.mul_pos hP hQ, ?_⟩
    intro i a b t ht
    by_cases j : i = x+n+1
    · subst i
      exact periodic_mul (f := fun t => pulse t (x+n+1)) (T := U) (P := Q) f P t (by omega)
    · rw [Nat.mul_comm]
      exact periodic_mul (f := fun t => pulse t i) (e i a (by omega)) Q t (by omega)

theorem pair (x : Int) (t u : Nat) (h : norm (word t x) = norm (word u x)) :
    cell t x = cell u x ∧ cell t (x+1) = cell u (x+1) := by
  have low : word t x % 4 = word u x % 4 := by unfold norm at h; omega
  change ((cell t x).toNat + 2*((cell t (x+1)).toNat + 2*block 13 t (x+1+1))) % 4 =
    ((cell u x).toNat + 2*((cell u (x+1)).toNat + 2*block 13 u (x+1+1))) % 4 at low
  cases e : cell t x <;> cases f : cell u x <;>
    cases g : cell t (x+1) <;> cases l : cell u (x+1) <;>
    simp [e, f, g, l] at low <;> first | exact ⟨rfl, rfl⟩ | omega

/-- Beyond any start, one bounded interval excludes all shifts up to M. -/
theorem bounds (x : Int) (N M : Nat) :
    ∃ T : Nat, N ≤ T ∧ ∀ d : Nat, 0 < d → d ≤ M →
      ∃ t : Nat, N ≤ t ∧ t ≤ T ∧ norm (word (t+d) x) ≠ norm (word t x) := by
  induction M with
  | zero => exact ⟨N, Nat.le_refl _, fun d hd h => by omega⟩
  | succ m ih =>
    obtain ⟨T,ht,f⟩ := ih
    have diff : ∃ t : Nat, N ≤ t ∧ norm (word (t+(m+1)) x) ≠ norm (word t x) := by
      apply Classical.byContradiction
      intro no
      have same (t) (e : N ≤ t) : norm (word (t+(m+1)) x) = norm (word t x) :=
        Classical.byContradiction fun ne => no ⟨t, e, ne⟩
      exact not_adjacent x ⟨N,m+1,by omega,fun t e => (pair x _ _ (same t e)).1⟩
        ⟨N,m+1,by omega,fun t e => (pair x _ _ (same t e)).2⟩
    obtain ⟨s,hs,g⟩ := diff
    refine ⟨max s T, by omega, ?_⟩
    intro d hd h
    by_cases z : d = m+1
    · subst d; exact ⟨s,hs,by omega,g⟩
    · obtain ⟨t,e,b,c⟩ := f d hd (by omega)
      exact ⟨t,e,by omega,c⟩

def bits : Nat → Nat → Int → List Bool
  | 0, _, _ => []
  | n+1, t, x => cell t x :: bits n t (x+1)

theorem bits_len (n t : Nat) (x : Int) : (bits n t x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [bits, List.length_cons, ih]

theorem bits_eq (n t u : Nat) (x : Int) (h : bits n t x = bits n u x) :
    block n t x = block n u x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [bits, List.cons.injEq] at h
    rw [block, block, h.1, ih _ h.2]

theorem thirteen (x : Int) (decode : Decoder x) :
    ∃ i : Int, x+1 ≤ i ∧ i ≤ x+13 ∧ ¬EventuallyPeriodic (fun t => pulse t i) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨N,P,hP,e⟩ := common x 13 (fun i a b =>
    Classical.byContradiction fun ne => no ⟨i,a,by omega,ne⟩)
  have shift (k t : Nat) (h : N ≤ t) : mask (word (t+k*P) x) = mask (word t x) :=
    labels_eq 13 _ _ x (fun i a b =>
      periodic_mul (f := fun t => pulse t i) (e i a b) k t h)
  obtain ⟨T,_,contr⟩ := bounds x (N+5) (2^15*P)
  obtain ⟨i,j,lt,le,eq⟩ := pigeonhole 15 (fun k => bits 15 (T+k*P) x)
    (fun _ => bits_len _ _ _)
  let d := (j-i)*P
  have pos : 0 < d := Nat.mul_pos (by omega) hP
  have big : d ≤ 2^15*P := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨s,hs,hs',ne⟩ := contr d pos big
  have start : norm (word (T+i*P+d) x) = norm (word (T+i*P) x) := by
    have id : T+i*P+d = T+j*P := by
      unfold d
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right P (Nat.le_of_lt lt)
      omega
    rw [id]
    exact congrArg norm (bits_eq 15 _ _ x eq).symm
  have back (r : Nat) (hr : r ≤ T+i*P) (lo : N+5 ≤ T+i*P-r) :
      norm (word (T+i*P-r+d) x) = norm (word (T+i*P-r) x) := by
    induction r with
    | zero => exact start
    | succ r ih =>
      apply decode _ _ (by omega) (by omega)
      · intro k hk
        rw [show T+i*P-(r+1)+d-k = T+i*P-(r+1)-k+d by omega]
        exact shift (j-i) _ (by omega)
      · rw [show T+i*P-(r+1)+d+1 = T+i*P-r+d by omega,
            show T+i*P-(r+1)+1 = T+i*P-r by omega]
        exact ih (by omega) (by omega)
  apply ne
  have h := back (T+i*P-s) (by omega) (by omega)
  rwa [show T+i*P-(T+i*P-s) = s by omega] at h

/-! The decoder certificate. Every cell position of all 2^15 rows of a width-15 window is
held in one 32,768-bit integer. The four checks split the first two choices and retain every row.
The lemmas after `base` read one bit back as the statement for one row and tie rows to Rule 30's cells. -/


structure Ops (α : Type) where
  xor : α → α → α
  or : α → α → α
  and : α → α → α
  not : α → α
  zero : α
  one : α

def bOps : Ops Bool := ⟨Bool.xor, (· || ·), (· && ·), (! ·), false, true⟩
def ALL : Nat := 2^32768 - 1
def nOps : Ops Nat := ⟨(· ^^^ ·), (· ||| ·), (· &&& ·), (· ^^^ ALL), 0, ALL⟩

variable {α : Type}

def go (O : Ops α) : List α → α → α → List α → List α
  | [], _, _, acc => acc
  | b :: bs, p1, p2, acc => go O bs (O.xor b (O.or p1 p2)) p1 (O.xor b (O.or p1 p2) :: acc)

def pred (O : Ops α) (n : List α) (c e : α) : List α := go O (n.drop 1).reverse c e [c]

def ind (O : Ops α) : List α → List α
  | a :: b :: c :: rest => O.and a (O.and (O.not b) c) :: ind O (b :: c :: rest)
  | _ => []

def allEq (O : Ops α) : List α → List α → α
  | a :: as, b :: bs => O.and (O.not (O.xor a b)) (allEq O as bs)
  | _, _ => O.one

def anyDiff (O : Ops α) : List α → List α → α
  | a :: as, b :: bs => O.or (O.xor a b) (anyDiff O as bs)
  | _, _ => O.zero

def at' (z : α) : List α → Nat → α
  | [], _ => z
  | a :: _, 0 => a
  | _ :: as, k+1 => at' z as k

def normDiff (O : Ops α) (x y : List α) : α :=
  O.or (anyDiff O (x.take 14) (y.take 14))
    (O.xor (O.or (at' O.zero x 13) (at' O.zero x 14)) (O.or (at' O.zero y 13) (at' O.zero y 14)))

def all2 (g : Nat → Nat) : Nat := g 0 &&& g ALL

def deadS : Nat → Nat → List Nat → List Nat → Nat
  | 0, L, x, y => (L &&& allEq nOps (ind nOps x) (ind nOps y)) ^^^ ALL
  | n+1, L, x, y =>
    let L2 := L &&& allEq nOps (ind nOps x) (ind nOps y)
    bif L2 == 0 then ALL else
      (L2 ^^^ ALL) ||| all2 fun c => all2 fun e => all2 fun c' => all2 fun e' =>
        deadS n L2 (pred nOps x c e) (pred nOps y c' e')

def colD (k : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => colD k m ||| ((if k = m then 2^(2^m) - 1 else colD k m) <<< 2^m)

def cols : List Nat := (List.range 15).map (fun k => colD k 15)

def caseOk (a c e c' e' : Nat) : Bool :=
  let s := cols.take 14 ++ [at' 0 cols 14 ^^^ a]
  let x := pred nOps cols c e
  let y := pred nOps s c' e'
  let valid := if a = 0 then ALL else at' 0 cols 13
  let L := valid &&& normDiff nOps x y
  ((L ^^^ ALL) ||| deadS 5 L x y) == ALL

def allCases : Bool :=
  [0, ALL].all fun a => [0, ALL].all fun c => [0, ALL].all fun e =>
    [0, ALL].all fun c' => [0, ALL].all fun e' => caseOk a c e c' e'

-- Split the first two binary choices. Each proof still tests all 32768 rows.
private theorem branches {g : Nat → Bool} {a b : Nat} (l : g a = true) (r : g b = true) :
    [a, b].all g = true := by
  rw [List.all_eq_true]
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · exact l
  · exact r

private def group (a c : Nat) := [0, ALL].all fun e =>
  [0, ALL].all fun c' => [0, ALL].all fun e' => caseOk a c e c' e'

section
set_option Elab.async false
set_option maxRecDepth 100000
private theorem group00 : group 0 0 = true := by decide +kernel
private theorem group01 : group 0 ALL = true := by decide +kernel
private theorem group10 : group ALL 0 = true := by decide +kernel
private theorem group11 : group ALL ALL = true := by decide +kernel
end

theorem base : allCases = true := by
  unfold allCases
  apply branches
  · apply branches
    · exact group00
    · exact group01
  · apply branches
    · exact group10
    · exact group11

/-! ### Homomorphisms of the circuit -/

structure Hom {β : Type} (O : Ops α) (P : Ops β) (f : α → β) : Prop where
  xor : ∀ a b, f (O.xor a b) = P.xor (f a) (f b)
  or : ∀ a b, f (O.or a b) = P.or (f a) (f b)
  and : ∀ a b, f (O.and a b) = P.and (f a) (f b)
  not : ∀ a, f (O.not a) = P.not (f a)
  zero : f O.zero = P.zero
  one : f O.one = P.one

section
variable {β : Type} {O : Ops α} {P : Ops β} {f : α → β}

theorem go_hom (h : Hom O P f) : ∀ (bs : List α) (p1 p2 : α) (acc : List α),
    (go O bs p1 p2 acc).map f = go P (bs.map f) (f p1) (f p2) (acc.map f)
  | [], _, _, _ => rfl
  | b :: bs, p1, p2, acc => by
    simp only [go, List.map_cons]
    rw [go_hom h bs, List.map_cons, h.xor, h.or]

theorem pred_hom (h : Hom O P f) (n : List α) (c e : α) :
    (pred O n c e).map f = pred P (n.map f) (f c) (f e) := by
  simp only [pred]
  rw [go_hom h]
  simp [List.map_reverse]

theorem ind_hom (h : Hom O P f) : ∀ l : List α, (ind O l).map f = ind P (l.map f)
  | a :: b :: c :: rest => by
    have ih := ind_hom h (b :: c :: rest)
    simp only [List.map_cons] at ih ⊢
    simp only [ind, List.map_cons, h.and, h.not, ih]
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl

theorem allEq_hom (h : Hom O P f) : ∀ xs ys : List α,
    f (allEq O xs ys) = allEq P (xs.map f) (ys.map f)
  | a :: as, b :: bs => by
    simp only [allEq, List.map_cons, h.and, h.not, h.xor, allEq_hom h as bs]
  | [], _ => by simp [allEq, h.one]
  | _ :: _, [] => by simp [allEq, h.one]

theorem anyDiff_hom (h : Hom O P f) : ∀ xs ys : List α,
    f (anyDiff O xs ys) = anyDiff P (xs.map f) (ys.map f)
  | a :: as, b :: bs => by
    simp only [anyDiff, List.map_cons, h.or, h.xor, anyDiff_hom h as bs]
  | [], _ => by simp [anyDiff, h.zero]
  | _ :: _, [] => by simp [anyDiff, h.zero]

theorem at_hom (z : α) : ∀ (l : List α) (k : Nat), f (at' z l k) = at' (f z) (l.map f) k
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: as, k+1 => by simp only [at', List.map_cons]; exact at_hom z as k

theorem normDiff_hom (h : Hom O P f) (x y : List α) :
    f (normDiff O x y) = normDiff P (x.map f) (y.map f) := by
  simp only [normDiff]
  rw [h.or, h.xor, h.or, h.or, anyDiff_hom h, at_hom (f := f), at_hom (f := f), at_hom (f := f),
    at_hom (f := f), h.zero, List.map_take, List.map_take]
end

/-! ### Reading one bit of every sliced integer -/

def bit (r : Nat) (N : Nat) : Bool := N.testBit r

theorem ALL_bit (r : Nat) (hr : r < 32768) : ALL.testBit r = true := by
  simp [ALL, Nat.testBit_two_pow_sub_one, hr]

theorem hom_bit (r : Nat) (hr : r < 32768) : Hom nOps bOps (bit r) where
  xor a b := Nat.testBit_xor a b r
  or a b := Nat.testBit_or a b r
  and a b := Nat.testBit_and a b r
  not a := by
    show (a ^^^ ALL).testBit r = !(a.testBit r)
    rw [Nat.testBit_xor, ALL_bit r hr]; cases a.testBit r <;> rfl
  zero := Nat.zero_testBit r
  one := ALL_bit r hr

def allB (g : Bool → Bool) : Bool := g false && g true

def deadB : Nat → List Bool → List Bool → Bool
  | 0, x, y => !allEq bOps (ind bOps x) (ind bOps y)
  | n+1, x, y => !allEq bOps (ind bOps x) (ind bOps y) ||
      allB fun c => allB fun e => allB fun c' => allB fun e' =>
        deadB n (pred bOps x c e) (pred bOps y c' e')

theorem deadS_bit (r : Nat) (hr : r < 32768) : ∀ (n L : Nat) (x y : List Nat),
    bit r (deadS n L x y) = (!bit r L || deadB n (x.map (bit r)) (y.map (bit r)))
  | 0, L, x, y => by
    have h := hom_bit r hr
    have e := allEq_hom h (ind nOps x) (ind nOps y)
    rw [ind_hom h, ind_hom h] at e
    simp only [deadS, deadB]
    change bit r ((L &&& _) ^^^ ALL) = _
    simp only [bit] at e ⊢
    rw [Nat.testBit_xor, Nat.testBit_and, ALL_bit r hr, e]
    cases L.testBit r <;> cases allEq bOps (ind bOps (x.map (bit r))) (ind bOps (y.map (bit r))) <;> rfl
  | n+1, L, x, y => by
    have h := hom_bit r hr
    have e := allEq_hom h (ind nOps x) (ind nOps y)
    rw [ind_hom h, ind_hom h] at e
    have p := fun (z : List Nat) (c d : Nat) => pred_hom h z c d
    have b0 : bit r 0 = false := Nat.zero_testBit r
    have b1 : bit r ALL = true := ALL_bit r hr
    have ih : ∀ L x y, (deadS n L x y).testBit r =
        (!L.testBit r || deadB n (x.map (bit r)) (y.map (bit r))) := deadS_bit r hr n
    have hb : ∀ N, bit r N = N.testBit r := fun _ => rfl
    simp only [deadS, deadB]
    generalize hE : allEq nOps (ind nOps x) (ind nOps y) = E at e ⊢
    rw [hb E] at e
    cases hz : (L &&& E == 0)
    · simp only [Bool.cond_false]
      rw [hb]
      simp only [all2, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, ALL_bit r hr, ih]
      simp only [p, b0, b1]
      rw [← e, hb L]
      cases L.testBit r <;> cases E.testBit r <;> simp [allB]
    · simp only [Bool.cond_true]
      have z : L &&& E = 0 := by simpa using hz
      have zb : (L &&& E).testBit r = false := by rw [z]; exact Nat.zero_testBit r
      rw [Nat.testBit_and] at zb
      rw [hb, hb L, ALL_bit r hr, ← e]
      cases hl : L.testBit r <;> cases he : E.testBit r <;> simp_all

/-! ### The sliced columns and the base step -/

theorem colD_bit (k : Nat) : ∀ m r, (colD k m).testBit r = (decide (r < 2^m) && r.testBit k)
  | 0, r => by
    cases r with
    | zero => simp [colD]
    | succ r => simp [colD]
  | m+1, r => by
    rw [colD, Nat.testBit_or, Nat.testBit_shiftLeft, colD_bit k m r]
    by_cases hr : r < 2^m
    · have h2 : r < 2^(m+1) := by rw [Nat.pow_succ]; omega
      have h3 : ¬ (r ≥ 2^m) := by omega
      simp [hr, h2, h3]
    · obtain ⟨r', rfl⟩ : ∃ r', r = 2^m + r' := ⟨r - 2^m, by omega⟩
      have hsub : 2^m + r' - 2^m = r' := by omega
      have hge : decide (2^m + r' ≥ 2^m) = true := by simp
      simp only [hr, decide_false, Bool.false_and, Bool.false_or, hsub, hge, Bool.true_and]
      have hp : 2^(m+1) = 2^m + 2^m := by rw [Nat.pow_succ]; omega
      by_cases hk : k = m
      · subst hk
        rw [if_pos rfl, Nat.testBit_two_pow_sub_one]
        by_cases h' : r' < 2^k
        · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h']
          simp [h', hp]
        · have : ¬ (2^k + r' < 2^(k+1)) := by omega
          simp [h', this]
      · rw [if_neg hk, colD_bit k m r']
        by_cases h' : r' < 2^m
        · have : 2^m + r' < 2^(m+1) := by omega
          simp only [h', this, decide_true, Bool.true_and]
          rcases Nat.lt_or_gt_of_ne hk with hlt | hgt
          · exact (Nat.testBit_two_pow_add_gt hlt r').symm
          · have hmk : 2^(m+1) ≤ 2^k := Nat.pow_le_pow_right (by decide) hgt
            rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
        · have : ¬ (2^m + r' < 2^(m+1)) := by omega
          simp [h', this]

def row (r : Nat) : List Bool := (List.range 15).map r.testBit
def alt (r : Nat) (a : Bool) : List Bool := (row r).take 14 ++ [xor (r.testBit 14) a]

theorem cols_bit (r : Nat) (hr : r < 32768) : cols.map (bit r) = row r := by
  simp only [cols, row, List.map_map]
  apply List.map_congr_left
  intro k _
  simp [bit, colD_bit, show r < 2^15 by omega]

theorem at_getD (z : α) : ∀ (l : List α) (k : Nat), at' z l k = l.getD k z
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: as, k+1 => by simp [at', at_getD z as k]

theorem at_map_range (z : α) (g : Nat → α) (n k : Nat) (hk : k < n) :
    at' z ((List.range n).map g) k = g k := by
  rw [at_getD]; simp [hk]

theorem at_row (r k : Nat) (hk : k < 15) : at' false (row r) k = r.testBit k :=
  at_map_range _ _ 15 k hk

def lift (b : Bool) : Nat := if b then ALL else 0

theorem bit_lift (r : Nat) (hr : r < 32768) (b : Bool) : bit r (lift b) = b := by
  cases b
  · exact Nat.zero_testBit r
  · exact ALL_bit r hr

theorem ALL_ne : ALL ≠ 0 := by
  intro h
  have := ALL_bit 0 (by decide)
  rw [h] at this
  exact absurd this (by decide)

theorem case_sound (r : Nat) (hr : r < 32768) (a c e c' e' : Bool)
    (hok : caseOk (lift a) (lift c) (lift e) (lift c') (lift e') = true) :
    (!((if a then r.testBit 13 else true) &&
        normDiff bOps (pred bOps (row r) c e) (pred bOps (alt r a) c' e')) ||
      deadB 5 (pred bOps (row r) c e) (pred bOps (alt r a) c' e')) = true := by
  have h := hom_bit r hr
  dsimp only [caseOk] at hok
  have hv := congrArg (bit r) (Nat.eq_of_beq_eq_true hok)
  rw [show bit r ALL = true from ALL_bit r hr] at hv
  have hx : (pred nOps cols (lift c) (lift e)).map (bit r) = pred bOps (row r) c e := by
    rw [pred_hom h, cols_bit r hr, bit_lift r hr, bit_lift r hr]
  have hy : (pred nOps (cols.take 14 ++ [at' 0 cols 14 ^^^ lift a]) (lift c') (lift e')).map (bit r)
      = pred bOps (alt r a) c' e' := by
    have hx14 : bit r (at' 0 cols 14 ^^^ lift a) = xor (r.testBit 14) a := by
      rw [show bit r (at' 0 cols 14 ^^^ lift a) = xor (bit r (at' 0 cols 14)) (bit r (lift a)) from
        Nat.testBit_xor _ _ _, at_hom (f := bit r), cols_bit r hr, bit_lift r hr]
      rw [show bit r 0 = false from Nat.zero_testBit r, at_row r 14 (by decide)]
    rw [pred_hom h, bit_lift r hr, bit_lift r hr]
    congr 1
    rw [List.map_append, List.map_take, cols_bit r hr, List.map_cons, List.map_nil, hx14]
    rfl
  have hval : bit r (if lift a = 0 then ALL else at' 0 cols 13) = (if a then r.testBit 13 else true) := by
    cases a
    · show bit r (if (0:Nat) = 0 then ALL else at' 0 cols 13) = true
      rw [if_pos rfl]; exact ALL_bit r hr
    · show bit r (if ALL = 0 then ALL else at' 0 cols 13) = r.testBit 13
      rw [if_neg ALL_ne, at_hom (f := bit r), cols_bit r hr]
      exact at_row r 13 (by decide)
  have hb : ∀ N, bit r N = N.testBit r := fun _ => rfl
  rw [hb, Nat.testBit_or, Nat.testBit_xor, ALL_bit r hr, ← hb, ← hb, deadS_bit r hr, hx, hy] at hv
  rw [hb, Nat.testBit_and, ← hb, ← hb, hval, normDiff_hom h, hx, hy] at hv
  revert hv
  cases (if a then r.testBit 13 else true) <;>
    cases normDiff bOps (pred bOps (row r) c e) (pred bOps (alt r a) c' e') <;> simp

theorem all_lift {g : Nat → Bool} (h : [0, ALL].all g = true) (b : Bool) : g (lift b) = true := by
  rw [List.all_eq_true] at h
  exact h _ (by cases b <;> simp [lift])

theorem finiteB (r : Nat) (hr : r < 32768) (a c e c' e' : Bool) (hv : a = true → r.testBit 13 = true) :
    normDiff bOps (pred bOps (row r) c e) (pred bOps (alt r a) c' e') = false ∨
      deadB 5 (pred bOps (row r) c e) (pred bOps (alt r a) c' e') = true := by
  have hok : caseOk (lift a) (lift c) (lift e) (lift c') (lift e') = true :=
    all_lift (all_lift (all_lift (all_lift (all_lift base a) c) e) c') e'
  have s := case_sound r hr a c e c' e' hok
  have va : (if a then r.testBit 13 else true) = true := by cases a <;> simp_all
  rw [va] at s
  revert s
  cases normDiff bOps (pred bOps (row r) c e) (pred bOps (alt r a) c' e') <;> simp

/-! ### From cells to rows -/

def rowB (t : Nat) (x : Int) : List Bool := (List.range 15).map (fun (k : Nat) => cell t (x + (k : Int)))

theorem back (t : Nat) (j : Int) : xor (cell (t+1) j) (cell t j || cell t (j+1)) = cell t (j-1) := by
  show xor (rule (cell t (j-1)) (cell t j) (cell t (j+1))) (cell t j || cell t (j+1)) = _
  simp only [rule]
  cases cell t (j-1) <;> cases cell t j <;> cases cell t (j+1) <;> rfl

theorem go_cells (t : Nat) (x : Int) : ∀ (m : Nat) (acc : List Bool),
    go bOps (((List.range m).map (fun k => cell (t+1) (x + ((k+1 : Nat) : Int)))).reverse)
      (cell t (x + (m : Int))) (cell t (x + ((m+1 : Nat) : Int))) acc =
    (List.range m).map (fun (k : Nat) => cell t (x + (k : Int))) ++ acc
  | 0, acc => by simp [go]
  | m+1, acc => by
    rw [List.range_succ, List.map_append, List.reverse_append]
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append]
    have hp : bOps.xor (cell (t+1) (x + ((m+1 : Nat) : Int)))
        (bOps.or (cell t (x + ((m+1 : Nat) : Int))) (cell t (x + ((m+1+1 : Nat) : Int)))) =
        cell t (x + (m : Int)) := by
      have h := back t (x + ((m+1 : Nat) : Int))
      rw [show x + ((m+1 : Nat) : Int) + 1 = x + ((m+1+1 : Nat) : Int) by omega,
        show x + ((m+1 : Nat) : Int) - 1 = x + (m : Int) by omega] at h
      exact h
    rw [go, hp, go_cells t x m]
    simp [List.map_append, List.append_assoc]

theorem row_pred (t : Nat) (x : Int) :
    pred bOps (rowB (t+1) x) (cell t (x + ((14 : Nat) : Int))) (cell t (x + ((15 : Nat) : Int))) =
      rowB t x := by
  have hd : (rowB (t+1) x).drop 1 =
      (List.range 14).map (fun k => cell (t+1) (x + ((k+1 : Nat) : Int))) := by
    simp only [rowB, List.range_succ_eq_map, List.map_cons, List.drop_succ_cons, List.drop_zero,
      List.map_map]
    rfl
  simp only [pred, hd]
  rw [go_cells t x 14]
  simp only [rowB]
  rw [show List.range 15 = List.range 14 ++ [14] from List.range_succ, List.map_append]
  rfl

/-! ### Blocks, norms and masks -/

theorem block_testBit : ∀ (n t : Nat) (x : Int) (k : Nat),
    (block n t x).testBit k = (decide (k < n) && cell t (x + (k : Int)))
  | 0, t, x, k => by simp [block]
  | n+1, t, x, 0 => by
    simp only [block, Nat.testBit_zero]
    rw [show x + ((0:Nat):Int) = x by omega]
    cases cell t x <;> simp <;> omega
  | n+1, t, x, k+1 => by
    simp only [block, Nat.testBit_succ]
    have : ((cell t x).toNat + 2 * block n t (x+1)) / 2 = block n t (x+1) := by
      cases cell t x <;> simp <;> omega
    rw [this, block_testBit n t (x+1) k, show x + 1 + (k : Int) = x + ((k+1 : Nat) : Int) by omega]
    simp

theorem block_lt : ∀ (n t : Nat) (x : Int), block n t x < 2^n
  | 0, _, _ => by simp [block]
  | n+1, t, x => by
    have := block_lt n t (x+1)
    simp only [block, Nat.pow_succ]
    cases cell t x <;> simp <;> omega

theorem block_hi : ∀ (n t : Nat) (x : Int),
    block (n+1) t x = block n t x + 2^n * (cell t (x + (n : Int))).toNat
  | 0, t, x => by simp [block]
  | n+1, t, x => by
    have ih := block_hi n t (x+1)
    rw [show x + 1 + (n : Int) = x + ((n+1 : Nat) : Int) by omega] at ih
    show (cell t x).toNat + 2 * block (n+1) t (x+1) =
      ((cell t x).toNat + 2 * block n t (x+1)) + 2^(n+1) * (cell t (x + ((n+1 : Nat) : Int))).toNat
    rw [ih, Nat.pow_succ]
    cases cell t (x + ((n+1 : Nat) : Int)) <;> simp <;> omega

theorem norm_word (t : Nat) (x : Int) : norm (word t x) =
    block 14 t x + 16384 * ((cell t (x + ((13 : Nat) : Int))).toNat ||| (cell t (x + ((14 : Nat) : Int))).toNat) := by
  have h15 : block 15 t x = block 14 t x + 2^14 * (cell t (x + ((14 : Nat) : Int))).toNat :=
    block_hi 14 t x
  have h14 : block 14 t x = block 13 t x + 2^13 * (cell t (x + ((13 : Nat) : Int))).toNat :=
    block_hi 13 t x
  have hl := block_lt 13 t x
  have a1 := Bool.toNat_le (cell t (x + ((13 : Nat) : Int)))
  have b1 := Bool.toNat_le (cell t (x + ((14 : Nat) : Int)))
  show (block 15 t x) % 16384 + 16384 * ((block 15 t x / 8192 % 2) ||| (block 15 t x / 16384 % 2)) = _
  generalize (cell t (x + ((13 : Nat) : Int))).toNat = a at *
  generalize (cell t (x + ((14 : Nat) : Int))).toNat = b at *
  simp only [show (2:Nat)^14 = 16384 by rfl, show (2:Nat)^13 = 8192 by rfl] at h15 h14 hl
  have e1 : block 15 t x % 16384 = block 14 t x := by omega
  have e2 : block 15 t x / 8192 % 2 = a := by omega
  have e3 : block 15 t x / 16384 % 2 = b := by omega
  rw [e1, e2, e3]

theorem toNat_inj {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all

theorem toNat_or (a b : Bool) : (a.toNat ||| b.toNat) = (a || b).toNat := by
  cases a <;> cases b <;> rfl

theorem block_eq_iff (n t u : Nat) (x : Int) :
    block n t x = block n u x ↔ ∀ k < n, cell t (x + (k : Int)) = cell u (x + (k : Int)) := by
  constructor
  · intro h k hk
    have := congrArg (fun N => N.testBit k) h
    simp only [block_testBit, hk, decide_true, Bool.true_and] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [block_testBit, block_testBit]
    by_cases hk : k < n
    · simp [hk, h k hk]
    · simp [hk]

theorem norm_eq_iff (t u : Nat) (x : Int) : norm (word t x) = norm (word u x) ↔
    (∀ k : Nat, k < 14 → cell t (x + (k : Int)) = cell u (x + (k : Int))) ∧
    (cell t (x + ((13 : Nat) : Int)) || cell t (x + ((14 : Nat) : Int))) =
      (cell u (x + ((13 : Nat) : Int)) || cell u (x + ((14 : Nat) : Int))) := by
  rw [norm_word, norm_word, toNat_or, toNat_or, ← block_eq_iff]
  have ht := block_lt 14 t x
  have hu := block_lt 14 u x
  simp only [show (2:Nat)^14 = 16384 by rfl] at ht hu
  constructor
  · intro h
    have h1 : block 14 t x = block 14 u x := by omega
    refine ⟨h1, ?_⟩
    have h2 : (cell t (x + ((13 : Nat) : Int)) || cell t (x + ((14 : Nat) : Int))).toNat =
      (cell u (x + ((13 : Nat) : Int)) || cell u (x + ((14 : Nat) : Int))).toNat := by omega
    exact toNat_inj h2
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

theorem labels_inj (t u : Nat) : ∀ (n : Nat) (x : Int),
    labels n (block (n+2) t x) = labels n (block (n+2) u x) →
      ∀ k < n, pulse t (x + (k : Int) + 1) = pulse u (x + (k : Int) + 1)
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n+1, x, h, k, hk => by
    rw [label_step, label_step] at h
    have p1 := Bool.toNat_le (pulse t (x+1))
    have p2 := Bool.toNat_le (pulse u (x+1))
    have hp : (pulse t (x+1)).toNat = (pulse u (x+1)).toNat := by omega
    have hl : labels n (block (n+2) t (x+1)) = labels n (block (n+2) u (x+1)) := by omega
    cases k with
    | zero => simpa using toNat_inj hp
    | succ k =>
      have := labels_inj t u n (x+1) hl k (by omega)
      rwa [show x + 1 + (k : Int) + 1 = x + ((k+1 : Nat) : Int) + 1 by omega] at this

theorem ind_map (g : Nat → Bool) : ∀ (n s : Nat),
    ind bOps ((List.range' s (n+2)).map g) =
      (List.range' s n).map (fun k => g k && (!g (k+1) && g (k+2)))
  | 0, s => by simp [List.range'_succ, ind]
  | n+1, s => by
    have ih := ind_map g n (s+1)
    simp only [List.range'_succ, List.map_cons] at ih ⊢
    rw [ind, ih]
    rfl

theorem allEq_self : ∀ xs : List Bool, allEq bOps xs xs = true
  | [] => rfl
  | a :: as => by
    show bOps.and (bOps.not (bOps.xor a a)) (allEq bOps as as) = true
    rw [allEq_self as]; cases a <;> rfl

theorem pulse_at (t : Nat) (x : Int) (k : Nat) : pulse t (x + (k : Int) + 1) =
    (cell t (x + (k : Int)) && (!cell t (x + ((k+1 : Nat) : Int)) && cell t (x + ((k+2 : Nat) : Int)))) := by
  simp only [pulse, Bool.and_assoc]
  rw [show x + (k : Int) + 1 - 1 = x + (k : Int) by omega,
    show x + (k : Int) + 1 = x + ((k+1 : Nat) : Int) by omega,
    show x + ((k+1 : Nat) : Int) + 1 = x + ((k+2 : Nat) : Int) by omega]

theorem mask_glue (t u : Nat) (x : Int) (h : mask (word t x) = mask (word u x)) :
    allEq bOps (ind bOps (rowB t x)) (ind bOps (rowB u x)) = true := by
  have hp := labels_inj t u 13 x h
  have e : ind bOps (rowB t x) = ind bOps (rowB u x) := by
    simp only [rowB, List.range_eq_range']
    rw [ind_map _ 13, ind_map _ 13]
    apply List.map_congr_left
    intro k hk
    rw [List.mem_range'_1] at hk
    have := hp k (by omega)
    rw [pulse_at, pulse_at] at this
    exact this
  rw [e]; exact allEq_self _

theorem allB_false (g : Bool → Bool) (b : Bool) (h : g b = false) : allB g = false := by
  cases b <;> simp [allB, h]

theorem alive (x : Int) : ∀ (n t u : Nat), n ≤ t → n ≤ u →
    (∀ k ≤ n, mask (word (t-k) x) = mask (word (u-k) x)) → deadB n (rowB t x) (rowB u x) = false
  | 0, t, u, _, _, h => by
    have := mask_glue t u x (h 0 (Nat.le_refl 0))
    simp [deadB, this]
  | n+1, t, u, ht, hu, h => by
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
    have e := mask_glue (t'+1) (u'+1) x (h 0 (Nat.zero_le _))
    have ih := alive x n t' u' (by omega) (by omega) (fun k hk => by
      have := h (k+1) (by omega)
      rwa [show t' + 1 - (k+1) = t' - k by omega, show u' + 1 - (k+1) = u' - k by omega] at this)
    simp only [deadB, e, Bool.not_true, Bool.false_or]
    apply allB_false _ (cell t' (x + ((14 : Nat) : Int)))
    apply allB_false _ (cell t' (x + ((15 : Nat) : Int)))
    apply allB_false _ (cell u' (x + ((14 : Nat) : Int)))
    apply allB_false _ (cell u' (x + ((15 : Nat) : Int)))
    show deadB n (pred bOps (rowB (t'+1) x) _ _) (pred bOps (rowB (u'+1) x) _ _) = false
    rw [row_pred, row_pred]
    exact ih

/-! ### The decoder at every column -/

theorem row_word (t : Nat) (x : Int) : row (word t x) = rowB t x := by
  simp only [row, rowB]
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  show (block 15 t x).testBit k = _
  rw [block_testBit]
  simp [hk]

theorem take14 (t : Nat) (x : Int) :
    (rowB t x).take 14 = (List.range 14).map (fun (k : Nat) => cell t (x + (k : Int))) := by
  simp only [rowB]
  rw [show List.range 15 = List.range 14 ++ [14] from List.range_succ, List.map_append]
  simp

theorem anyDiff_false : ∀ xs ys : List Bool, xs.length = ys.length →
    anyDiff bOps xs ys = false → xs = ys
  | [], [], _, _ => rfl
  | a :: as, b :: bs, hl, h => by
    have h' : (xor a b || anyDiff bOps as bs) = false := h
    rw [Bool.or_eq_false_iff] at h'
    have hab : a = b := by revert h'; cases a <;> cases b <;> simp
    rw [hab, anyDiff_false as bs (by simpa using hl) h'.2]
  | [], _ :: _, hl, _ => absurd hl (by simp)
  | _ :: _, [], hl, _ => absurd hl (by simp)

theorem normDiff_false (t u : Nat) (x : Int) (h : normDiff bOps (rowB t x) (rowB u x) = false) :
    norm (word t x) = norm (word u x) := by
  have h' : (anyDiff bOps ((rowB t x).take 14) ((rowB u x).take 14) ||
      xor (at' false (rowB t x) 13 || at' false (rowB t x) 14)
        (at' false (rowB u x) 13 || at' false (rowB u x) 14)) = false := h
  rw [Bool.or_eq_false_iff, take14, take14] at h'
  have e := anyDiff_false _ _ (by simp) h'.1
  rw [List.map_inj_left] at e
  have o := h'.2
  simp only [rowB] at o
  rw [at_map_range _ _ 15 13 (by decide), at_map_range _ _ 15 14 (by decide),
    at_map_range _ _ 15 13 (by decide), at_map_range _ _ 15 14 (by decide)] at o
  apply (norm_eq_iff t u x).2
  refine ⟨fun k hk => e k (List.mem_range.2 hk), ?_⟩
  revert o
  cases (cell t (x + ((13 : Nat) : Int)) || cell t (x + ((14 : Nat) : Int))) <;>
    cases (cell u (x + ((13 : Nat) : Int)) || cell u (x + ((14 : Nat) : Int))) <;> simp

theorem decoder (x : Int) : Decoder x := by
  intro a b ha hb hm hn
  have hr : word (a+1) x < 32768 := block_lt 15 (a+1) x
  obtain ⟨hc, ho⟩ := (norm_eq_iff (a+1) (b+1) x).1 hn
  have hrow := row_word (a+1) x
  have hbit : ∀ k, k < 15 → (word (a+1) x).testBit k = cell (a+1) (x + (k : Int)) := by
    intro k hk
    show (block 15 (a+1) x).testBit k = _
    rw [block_testBit]
    simp [hk]
  have halt : alt (word (a+1) x)
      (xor (cell (a+1) (x + ((14 : Nat) : Int))) (cell (b+1) (x + ((14 : Nat) : Int)))) =
      rowB (b+1) x := by
    simp only [alt, hrow]
    rw [take14 (a+1) x, hbit 14 (by decide)]
    simp only [rowB]
    rw [show List.range 15 = List.range 14 ++ [14] from List.range_succ, List.map_append]
    congr 1
    · apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      exact hc k hk
    · cases cell (a+1) (x + ((14 : Nat) : Int)) <;> simp
  have hv : xor (cell (a+1) (x + ((14 : Nat) : Int))) (cell (b+1) (x + ((14 : Nat) : Int))) = true →
      (word (a+1) x).testBit 13 = true := by
    intro hx
    rw [hbit 13 (by decide)]
    have h13 := hc 13 (by decide)
    revert ho hx h13
    cases cell (a+1) (x + ((13 : Nat) : Int)) <;> cases cell (b+1) (x + ((13 : Nat) : Int)) <;>
      cases cell (a+1) (x + ((14 : Nat) : Int)) <;> cases cell (b+1) (x + ((14 : Nat) : Int)) <;> simp
  rcases finiteB (word (a+1) x) hr _ (cell a (x + ((14 : Nat) : Int))) (cell a (x + ((15 : Nat) : Int)))
      (cell b (x + ((14 : Nat) : Int))) (cell b (x + ((15 : Nat) : Int))) hv with h | h
  · rw [hrow, halt, row_pred, row_pred] at h
    exact normDiff_false a b x h
  · rw [hrow, halt, row_pred, row_pred, alive x 5 a b ha hb hm] at h
    exact absurd h (by decide)

/-- Among any thirteen consecutive columns, one 101 stream is not eventually periodic. -/
theorem thirteen_streams (x : Int) :
    ∃ i : Int, x+1 ≤ i ∧ i ≤ x+13 ∧ ¬EventuallyPeriodic (fun t => pulse t i) :=
  thirteen x (decoder x)

end Ruliology.CellularAutomata.Rule30NegabinaryTripling.Pulse
