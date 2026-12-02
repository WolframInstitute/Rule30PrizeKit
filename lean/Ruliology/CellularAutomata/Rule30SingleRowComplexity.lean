module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Diagonals
public import Ruliology.CellularAutomata.Rule30RightPeriods
public import Ruliology.CellularAutomata.Rule30FiniteDiagonals

/-!
Sharp single-row spatial-factor upper bounds for the Rule 60 and Rule 90
singletons, and a strictly larger single-row lower bound for Rule 30.
Widths count the full contiguous factor, including vacuum padding.
The proof of the linear caps counts the common zero word just once
across the parity alignments of interleaving and duplication.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SingleRowComplexity

open Rule30Jen Rule30Diagonals Rule30RightPeriods

/-- Whole-line Rule 90 singleton evolution `r90Cell t p`. -/
def r90Cell : Nat → Int → Bool
  | 0, p => p == 0
  | t + 1, p => xor (r90Cell t (p - 1)) (r90Cell t (p + 1))

/-- Spatial window of length `L` starting at position `p` in row `t` of a 2D CA `f`. -/
def rowWindow (f : Nat → Int → Bool) (t : Nat) (p : Int) (L : Nat) : List Bool :=
  (List.range L).map (fun i : Nat => f t (p + (i : Int)))

/-- Rule 60 in coordinates where the left edge stays at zero. -/
def row60 (t : Nat) (i : Int) : Bool := r90Cell t (2*i-(t:Int))

def interleave (x : Int → Bool) (i : Int) : Bool :=
  if i%2 = 0 then x (i/2) else false

def duplicate (x : Int → Bool) (i : Int) : Bool := x (i/2)

private theorem row60_step (t : Nat) (i : Int) :
    row60 (t+1) i = (row60 t (i-1) ^^ row60 t i) := by
  unfold row60
  rw [Int.natCast_succ, r90Cell,
    show 2*i-((t:Int)+1)-1=2*(i-1)-(t:Int) by omega,
    show 2*i-((t:Int)+1)+1=2*i-(t:Int) by omega]

private theorem row60_step_two (t : Nat) (i : Int) :
    row60 (t+2) i = (row60 t (i-2) ^^ row60 t i) := by
  rw [show t+2=(t+1)+1 by omega, row60_step, row60_step, row60_step,
    show i-1-1=i-2 by omega]
  cases row60 t (i-2) <;> cases row60 t (i-1) <;> cases row60 t i <;> rfl

theorem row60_even (t : Nat) (i : Int) :
    row60 (2*t) i = interleave (row60 t) i := by
  induction t generalizing i with
  | zero =>
    unfold interleave row60
    simp only [Nat.mul_zero, Int.ofNat_zero, Int.sub_zero, r90Cell]
    by_cases h : i % 2 = 0
    · have hiff : (2*(i/2) == 0) = (2*i == 0) := by
        by_cases z : i=0
        · subst i; rfl
        · rw [beq_false_of_ne (by omega : 2*(i/2) ≠ 0),
            beq_false_of_ne (by omega : 2*i ≠ 0)]
      rw [ite_eq_left h, hiff]
    · rw [ite_eq_right h]
      exact beq_false_of_ne (by omega)
  | succ t ih =>
    rw [show 2*(t+1)=2*t+2 by omega, row60_step_two, ih, ih]
    unfold interleave
    rw [show (i-2)%2=i%2 by omega, show (i-2)/2=i/2-1 by omega]
    split
    · symm; exact row60_step t (i/2)
    · rfl

theorem row60_odd (t : Nat) (i : Int) : row60 (2*t+1) i = duplicate (row60 t) i := by
  rw [row60_step, row60_even, row60_even]
  unfold interleave duplicate
  by_cases h : i%2=0
  · rw [ite_eq_left h, ite_eq_right (by omega : (i-1)%2 ≠ 0), Bool.false_xor]
  · rw [ite_eq_right h, ite_eq_left (by omega : (i-1)%2=0), Bool.xor_false,
      show (i-1)/2=i/2 by omega]

theorem row90_interleaved (t : Nat) (i : Int) :
    r90Cell t (i-(t:Int)) = interleave (row60 t) i := by
  by_cases even : i%2=0
  · rw [interleave, ite_eq_left even, row60, show 2*(i/2)=i by omega]
  · rw [interleave, ite_eq_right even]
    induction t generalizing i with
    | zero =>
      simp only [Int.ofNat_zero, Int.sub_zero, r90Cell]
      exact beq_false_of_ne (by omega)
    | succ t ih =>
      rw [Int.natCast_succ, r90Cell,
        show i-((t:Int)+1)-1=(i-2)-(t:Int) by omega,
        show i-((t:Int)+1)+1=i-(t:Int) by omega,
        ih (i-2) (by omega), ih i even]
      rfl

private def word (x : Int → Bool) (p : Int) (n : Nat) : List Bool :=
  List.ofFn (fun j : Fin n => x (p+(j.val:Int)))

private def zeros (n : Nat) : List Bool := List.replicate n false

/-- Count a shared all-zero factor separately from the other candidates. -/
private def Covers (x : Int → Bool) (n cap : Nat) : Prop :=
  ∃ words : List (List Bool), words.length ≤ cap ∧ ∀ p : Int,
    word x p n = zeros n ∨ word x p n ∈ words

private def readout (n : Nat) (pick : Nat → Option Nat) (w : List Bool) : List Bool :=
  List.ofFn fun j : Fin n => (pick j).elim false (fun k => w[k]?.getD false)

private theorem readout_zeros (n m : Nat) (pick : Nat → Option Nat) :
    readout n pick (zeros m) = zeros n := by
  apply List.ext_getElem (by simp [readout, zeros])
  intro i hi _
  simp only [readout, List.getElem_ofFn, zeros, List.getElem_replicate]
  cases h : pick i with
  | none => rfl
  | some k =>
    rw [Option.elim, List.getElem?_replicate]
    split <;> rfl

private theorem readout_word (x : Int → Bool) (p : Int) (n m : Nat)
    (pick : Nat → Option Nat) (fit : ∀ i < n, ∀ k, pick i = some k → k < m) :
    readout n pick (word x p m) =
      List.ofFn (fun i : Fin n => (pick i).elim false (fun k => x (p+(k:Int)))) := by
  apply List.ext_getElem (by simp [readout])
  intro i hi _
  simp only [readout, List.getElem_ofFn]
  cases h : pick i with
  | none => rfl
  | some k =>
    have hk : k < m := fit i (by simpa [readout] using hi) k h
    simp only [Option.elim, word, List.getElem?_ofFn, hk, dite_true, Option.getD_some]

private theorem covers_of_alignments {x y : Int → Bool} {n m₀ m₁ c₀ c₁ : Nat}
    (c0 : Covers x m₀ c₀) (c1 : Covers x m₁ c₁)
    (pick₀ pick₁ : Nat → Option Nat)
    (geom : ∀ p, ∃ q, word y p n = readout n pick₀ (word x q m₀) ∨
      word y p n = readout n pick₁ (word x q m₁)) : Covers y n (c₀+c₁) := by
  obtain ⟨L0,h0,all0⟩ := c0
  obtain ⟨L1,h1,all1⟩ := c1
  refine ⟨L0.map (readout n pick₀) ++ L1.map (readout n pick₁),
    by simp only [List.length_append, List.length_map]; omega, ?_⟩
  intro p
  obtain ⟨q,h | h⟩ := geom p
  · rcases all0 q with z | mem
    · left; rw [h,z,readout_zeros]
    · right; rw [h]; exact List.mem_append_left _ (List.mem_map_of_mem mem)
  · rcases all1 q with z | mem
    · left; rw [h,z,readout_zeros]
    · right; rw [h]; exact List.mem_append_right _ (List.mem_map_of_mem mem)


private def parityPick (r i : Nat) : Option Nat :=
  if i%2 = r then some (i/2) else none

private theorem interleave_geom (x : Int → Bool) (n : Nat) (p : Int) :
    ∃ q, word (interleave x) p n = readout n (parityPick 0) (word x q ((n+1)/2)) ∨
      word (interleave x) p n = readout n (parityPick 1) (word x q (n/2)) := by
  by_cases even : p%2 = 0
  · refine ⟨p/2,Or.inl ?_⟩
    rw [readout_word]
    · apply congrArg List.ofFn
      funext j
      have parity : (p+(j.val:Int))%2 = 0 ↔ j.val%2=0 := by omega
      simp only [interleave,parityPick,parity]
      split
      · congr 1; omega
      · rfl
    · intro i hi k hit
      simp only [parityPick] at hit
      split at hit
      · have : i/2=k := Option.some.inj hit
        omega
      · contradiction
  · refine ⟨p/2+1,Or.inr ?_⟩
    rw [readout_word]
    · apply congrArg List.ofFn
      funext j
      have parity : (p+(j.val:Int))%2 = 0 ↔ j.val%2=1 := by omega
      simp only [interleave,parityPick,parity]
      split
      · congr 1; omega
      · rfl
    · intro i hi k hit
      simp only [parityPick] at hit
      split at hit
      · have : i/2=k := Option.some.inj hit
        omega
      · contradiction

private def dupPick (r i : Nat) : Option Nat := some ((r+i)/2)

private theorem duplicate_geom (x : Int → Bool) (n : Nat) (p : Int) :
    ∃ q, word (duplicate x) p n = readout n (dupPick 0) (word x q ((n+1)/2)) ∨
      word (duplicate x) p n = readout n (dupPick 1) (word x q ((n+2)/2)) := by
  refine ⟨p/2,?_⟩
  by_cases even : p%2 = 0
  · left
    rw [readout_word]
    · apply congrArg List.ofFn
      funext j
      simp only [duplicate,dupPick,Nat.zero_add,Option.elim]
      congr 1; omega
    · intro i hi k hit
      have : (0+i)/2=k := Option.some.inj hit
      omega
  · right
    rw [readout_word]
    · apply congrArg List.ofFn
      funext j
      simp only [duplicate,dupPick,Option.elim]
      congr 1; omega
    · intro i hi k hit
      have : (1+i)/2=k := Option.some.inj hit
      omega

private def span (t : Nat) : Nat :=
  if ht : t = 0 then 1 else if t%2=0 then 1 else 2*span (t/2)
termination_by t
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

private theorem span_pos (t : Nat) : 0 < span t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rw [span]
    split
    · decide
    split
    · decide
    · exact Nat.mul_pos (by decide) (ih (t/2) (Nat.div_lt_self (by omega) (by decide)))

private theorem parts (t : Nat) :
    ∃ y : Int → Bool, ∀ i, row60 t i = y (i/(span t:Int)) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases zero : t=0
    · subst t
      refine ⟨row60 0,?_⟩
      intro i; simp [show span 0 = 1 by rw [span]; rfl]
    by_cases even : t%2=0
    · have hspan : span t=1 := by rw [span]; simp [zero,even]
      exact ⟨row60 t, fun i => by simp [hspan]⟩
    · have hspan : span t=2*span (t/2) := by rw [span]; simp [zero,even]
      obtain ⟨y,hy⟩ := ih (t/2) (Nat.div_lt_self (by omega) (by decide))
      refine ⟨y,fun i => ?_⟩
      have ht : t = 2*(t/2)+1 := by omega
      calc
        row60 t i = row60 (t/2) (i/2) := by
          exact (congrArg (fun u => row60 u i) ht).trans (row60_odd (t/2) i)
        _ = y ((i/2)/(span (t/2):Int)) := hy _
        _ = y (i/(span t:Int)) := by
          rw [Int.ediv_ediv, hspan, Int.natCast_mul]
          simp


private theorem covers_mono {x n b c} (h : Covers x n b) (le : b ≤ c) :
    Covers x n c := by
  obtain ⟨L,cap,all⟩ := h
  exact ⟨L,Nat.le_trans cap le,all⟩

private def profile (n k : Nat) (a b : Bool) : List Bool :=
  List.ofFn (fun i : Fin n => if i.val < k then a else b)

private theorem constant_profile (n k : Nat) (b : Bool) :
    profile n k b b = List.replicate n b := by
  apply List.ext_getElem (by simp [profile])
  intro i hi _
  simp [profile]

private theorem profile_beyond (n k : Nat) (a b : Bool) (fit : n ≤ k) :
    profile n k a b = List.replicate n a := by
  apply List.ext_getElem (by simp [profile])
  intro i hi _
  have lt : i < k := Nat.lt_of_lt_of_le (by simpa [profile] using hi) fit
  simp [profile,lt]

private theorem covers_short_stretch (y : Int → Bool) (B n : Nat)
    (pos : 0 < n) (fit : n ≤ B) :
    Covers (fun i => y (i/(B:Int))) n (2*n-1) := by
  let flips := List.range (n-1)
  let L := List.replicate n true ::
    (flips.map fun k => profile n (k+1) false true) ++
    (flips.map fun k => profile n (k+1) true false)
  refine ⟨L,by simp [L,flips]; omega,?_⟩
  intro p
  let q := p/(B:Int)
  let r := p%(B:Int)
  let k := ((B:Int)-r).toNat
  have bpos : 0 < (B:Int) := by omega
  have rlo : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have rhi : r < (B:Int) := Int.emod_lt_of_pos _ bpos
  have hpos : 0 < k := by dsimp [k]; omega
  have kc : (k:Int) = (B:Int)-r := by dsimp [k]; omega
  have splitP : p = r+q*(B:Int) := by
    simpa [r,q,Int.mul_comm] using (Int.emod_add_mul_ediv p B).symm
  have eq : word (fun i => y (i/(B:Int))) p n = profile n k (y q) (y (q+1)) := by
    apply congrArg List.ofFn
    funext j
    have div : (p+(j.val:Int))/(B:Int) = (r+(j.val:Int))/(B:Int)+q := by
      calc
        _ = (r+q*(B:Int)+(j.val:Int))/(B:Int) :=
          congrArg (fun v => (v+(j.val:Int))/(B:Int)) splitP
        _ = _ := by
          rw [show r+q*(B:Int)+(j.val:Int)=r+(j.val:Int)+q*(B:Int) by omega,
            Int.add_mul_ediv_right _ _ (by omega)]
    have hi := j.isLt
    change y ((p+(j.val:Int))/(B:Int)) = if j.val < k then y q else y (q+1)
    rw [div]
    by_cases h : j.val < k
    · rw [ite_eq_left h, Int.ediv_eq_zero_of_lt (by omega) (by omega), Int.zero_add]
    · have hsmall : r+(j.val:Int)-(B:Int) < (B:Int) := by omega
      have sub : (r+(j.val:Int))/(B:Int) = 1 := by
        rw [show r+(j.val:Int)=(r+(j.val:Int)-(B:Int))+1*(B:Int) by omega,
          Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) hsmall, Int.zero_add]
      rw [ite_eq_right h,sub,Int.add_comm 1 q]
  rw [eq]
  have yes : List.replicate n true ∈ L := List.mem_cons_self ..
  have no : List.replicate n false = zeros n := rfl
  by_cases hk : n ≤ k
  · rw [profile_beyond n k _ _ hk]
    cases y q
    · exact Or.inl no
    · exact Or.inr yes
  have hm : k-1 ∈ flips := List.mem_range.mpr (by omega)
  cases hq : y q <;> cases hn : y (q+1)
  · rw [constant_profile]; exact Or.inl no
  · right
    apply List.mem_cons_of_mem
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨k-1,hm,by congr 1; omega⟩
  · right
    apply List.mem_cons_of_mem
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨k-1,hm,by congr 1; omega⟩
  · rw [constant_profile]; exact Or.inr yes

private theorem covers_singleton (n : Nat) : Covers (row60 0) n n := by
  let single := fun k : Nat => List.ofFn (fun i : Fin n => decide (i.val=k))
  refine ⟨(List.range n).map single, by simp, fun p => ?_⟩
  have hb (i : Nat) : row60 0 (p+(i:Int)) = decide (p+(i:Int)=0) := by
    simp only [row60,Int.ofNat_zero,Int.sub_zero,r90Cell]
    by_cases hh : p+(i:Int)=0
    · rw [hh]; rfl
    · rw [beq_false_of_ne (by omega : 2*(p+(i:Int)) ≠ 0), decide_eq_false hh]
  by_cases fits : p ≤ 0 ∧ -(p:Int) < (n:Int)
  · let k := (-p).toNat
    have kc : (k:Int) = -p := by dsimp [k]; omega
    right
    apply List.mem_map.mpr
    refine ⟨k,List.mem_range.mpr (by omega),?_⟩
    apply congrArg List.ofFn
    funext i
    rw [hb]
    have eq : (p+(i.val:Int)=0) ↔ i.val=k := by omega
    simp only [eq]
  · left
    apply List.ext_getElem (by simp [word,zeros])
    intro i hi _
    have ii : i<n := by simpa [word] using hi
    simp only [word, List.getElem_ofFn, zeros, List.getElem_replicate, hb]
    exact decide_eq_false (by omega)


private def cap (t n : Nat) : Nat := if n ≤ span t then 2*n-1 else 2*n-2

private theorem cap_le (t n : Nat) : cap t n ≤ 2*n-1 := by
  unfold cap
  split <;> omega

private theorem interleave_cap {x : Int → Bool} {n : Nat} (wide : 2 ≤ n)
    (bounds : ∀ m, 0 < m → Covers x m (2*m-1)) :
    Covers (interleave x) n (2*n-2) :=
  covers_mono
    (covers_of_alignments (bounds ((n+1)/2) (by omega)) (bounds (n/2) (by omega))
      (parityPick 0) (parityPick 1) (interleave_geom x n)) (by omega)

private theorem row60_cover (t : Nat) : ∀ n, 0 < n → Covers (row60 t) n (cap t n) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro n pos
    by_cases small : n ≤ span t
    · obtain ⟨y,hy⟩ := parts t
      rw [cap,ite_eq_left small,show row60 t = (fun i => y (i/(span t:Int))) from funext hy]
      exact covers_short_stretch y (span t) n pos small
    rw [cap,ite_eq_right small]
    by_cases zero : t=0
    · subst t
      have hspan := span_pos 0
      exact covers_mono (covers_singleton n) (by omega)
    have hlt : t/2 < t := Nat.div_lt_self (by omega) (by decide)
    by_cases even : t%2=0
    · have hspan := span_pos t
      have ht : t = 2*(t/2) := by omega
      rw [show row60 t = interleave (row60 (t/2)) from
        funext (fun i => (congrArg (fun u => row60 u i) ht).trans (row60_even (t/2) i))]
      exact interleave_cap (by omega) fun m mp =>
        covers_mono (ih (t/2) hlt m mp) (cap_le _ _)
    · have hspan : span t=2*span (t/2) := by rw [span]; simp [zero,even]
      have ht : t = 2*(t/2)+1 := by omega
      rw [show row60 t = duplicate (row60 (t/2)) from
        funext (fun i => (congrArg (fun u => row60 u i) ht).trans (row60_odd (t/2) i))]
      have c0 := ih (t/2) hlt ((n+1)/2) (by omega)
      have c1 := ih (t/2) hlt ((n+2)/2) (by omega)
      rw [cap,ite_eq_right (by omega : ¬(n+1)/2 ≤ span (t/2))] at c0
      rw [cap,ite_eq_right (by omega : ¬(n+2)/2 ≤ span (t/2))] at c1
      exact covers_mono
        (covers_of_alignments c0 c1 (dupPick 0) (dupPick 1) (duplicate_geom _ _)) (by omega)

/-- Every Rule 60 singleton row has at most `2*n` factors of width `n`. -/
theorem rule60_single_row_le (t n : Nat) (pos : 0 < n) :
    ∃ L : List (List Bool), L.length ≤ 2*n ∧ ∀ p : Int, rowWindow row60 t p n ∈ L := by
  obtain ⟨L,hL,covers⟩ := row60_cover t n pos
  refine ⟨zeros n :: L,by have := cap_le t n; simp only [List.length_cons]; omega,?_⟩
  intro p
  have eq : rowWindow row60 t p n = word (row60 t) p n := by
    apply List.ext_getElem (by simp [rowWindow,word])
    intro i hi _
    simp [rowWindow,word]
  rw [eq]
  rcases covers p with z | mem
  · rw [z]; exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ mem

/-- Every Rule 90 singleton row has at most `2*n-1` factors of width
`n ≥ 2`, including both vacuum padding tails. -/
theorem rule90_single_row_le (t n : Nat) (wide : 2 ≤ n) :
    ∃ L : List (List Bool), L.length ≤ 2*n-1 ∧ ∀ p : Int, rowWindow r90Cell t p n ∈ L := by
  obtain ⟨L,hL,covers⟩ := interleave_cap (x := row60 t) wide fun m mp =>
    covers_mono (row60_cover t m mp) (cap_le _ _)
  refine ⟨zeros n :: L,by simp only [List.length_cons]; omega,?_⟩
  intro p
  have eq : rowWindow r90Cell t p n = word (interleave (row60 t)) (p+(t:Int)) n := by
    apply List.ext_getElem (by simp [rowWindow,word])
    intro i hi _
    simp only [rowWindow,word,List.getElem_map,List.getElem_range,List.getElem_ofFn]
    rw [← row90_interleaved t (p+(t:Int)+(i:Int))]
    congr 1; omega
  rw [eq]
  rcases covers (p+(t:Int)) with z | mem
  · rw [z]; exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ mem

private theorem periodic_mul_from {f : Nat → Bool} {T P : Nat}
    (hper : ∀ t, T ≤ t → f (t + P) = f t) (m t : Nat) (ht : T ≤ t) :
    f (t + m * P) = f t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, hper (t + m * P) (by omega), ih]

/-- Self-contained helper: mapping a `Nodup` list by an injective-on-members function preserves `Nodup`. -/
private theorem nodup_map_of_inj_on {α β : Type} {l : List α} {f : α → β}
    (hl : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ⟨hna, hnd⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hnd (fun x hx y hy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    obtain ⟨b, hb, hbeq⟩ := List.mem_map.mp hm
    have heq := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hbeq
    subst heq; exact hna hb

/-- Small autonomous 4-diagonal left crystal for `D 0, D 1, D 2, D 3` (period 8 from `t = 7`!). -/
private theorem leftDiag4_at_pow2_add_one (k : Nat) (hk : 3 ≤ k) :
    D 0 (2 ^ k + 1) = true ∧ D 1 (2 ^ k + 1) = true ∧
    D 2 (2 ^ k + 1) = false ∧ D 3 (2 ^ k + 1) = true := by
  have hD_per : ∀ d t, 2 ^ d - 1 ≤ t → D d (t + 2 ^ d) = D d t :=
    Ruliology.CellularAutomata.Rule30FiniteDiagonals.left_recurrence_uniform_period D
      (fun s => by rw [D_zero (s + 1), D_zero s])
      (fun s => by rw [D_one s, D_zero s]; rfl)
      D_step
  have h2k_ge : 8 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk; simpa using this
  have hdiv : 2 ^ k = 2 ^ (k - 3) * 8 := by
    rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add, show k - 3 + 3 = k by omega]
  have h1le : 1 ≤ 2 ^ (k - 3) := Nat.two_pow_pos (k - 3)
  have hsplit : 2 ^ k + 1 = 9 + (2 ^ (k - 3) - 1) * 8 := by
    rw [Nat.sub_mul, Nat.one_mul, ← hdiv]; omega
  have hD2_8 : ∀ t, 3 ≤ t → D 2 (t + 8) = D 2 t := fun t ht => by
    rw [show t + 8 = (t + 4) + 4 by omega, hD_per 2 (t + 4) (by omega), hD_per 2 t (by omega)]
  have hD2_val : D 2 (2 ^ k + 1) = D 2 9 := by
    rw [hsplit]; exact periodic_mul_from hD2_8 (2 ^ (k - 3) - 1) 9 (by omega)
  have hD3_val : D 3 (2 ^ k + 1) = D 3 9 := by
    rw [hsplit]; exact periodic_mul_from (fun t ht => hD_per 3 t ht) (2 ^ (k - 3) - 1) 9 (by omega)
  have h9_2 : D 2 9 = false := by decide
  have h9_3 : D 3 9 = true := by decide
  refine ⟨D_zero _, ?_, hD2_val.trans h9_2, hD3_val.trans h9_3⟩
  rw [show 2 ^ k + 1 = 2 ^ k + 1 from rfl]; exact D_one (2 ^ k)

/-- **All-Width Unconditional Single-Row Spatial Complexity Lower Bound (`singleton_single_row_ge_2w_plus_3`):**
For EVERY width `w ≥ 4`, the single row `t = 2^(max 3 (w + 3)) + 1` of the official Rule 30
singleton contains at least `2 * w + 3` pairwise distinct length-`(w + 1)` spatial words
(strictly exceeding Rule 90's proved cap `2 * w + 1` and Rule 60's `2 * w + 2` at
EVERY width `w ≥ 4`)! -/
theorem singleton_single_row_ge_2w_plus_3 (w : Nat) (hw : 4 ≤ w) :
    ∃ (t : Nat) (ps : List Int),
      (ps.map (fun p => rowWindow cell t p (w + 1))).Nodup ∧ ps.length = 2 * w + 3 := by
  let k := max 3 (w + 3)
  have hk3 : 3 ≤ k := Nat.le_max_left 3 (w + 3)
  have hkw : w + 3 ≤ k := Nat.le_max_right 3 (w + 3)
  obtain ⟨J, hkJ, _, hPerIff, _, _, _⟩ := rows_at_powers_of_two k
  have hJ : Per J (2 ^ k) := (hPerIff J).mpr (Nat.le_refl J)
  let t := 2 ^ k + 1
  -- Right island around 2^k: cell t (2^k + q) = (q ∈ {-1, 0, 1}) for all q ≥ -(w + 2)!
  have hR_val : ∀ q : Int, -((w + 2 : Nat) : Int) ≤ q →
      cell t (((2 ^ k : Nat) : Int) + q) = decide (q = -1 ∨ q = 0 ∨ q = 1) := by
    intro q hq
    by_cases hq1 : q ≤ 1
    · have hrest := row_restart hJ 1 q (by omega) hq1
      rw [hrest]
      by_cases hqm1 : q = -1
      · subst hqm1; decide
      · by_cases hq0 : q = 0
        · subst hq0; decide
        · by_cases hqp1 : q = 1
          · subst hqp1; decide
          · have hlt : q < -1 := by omega
            have hfalse : cell 1 q = false := cell_eq_false_of_lt 1 q (by omega)
            rw [hfalse]; simp [hqm1, hq0, hqp1]
    · have hgt : (t : Int) < ((2 ^ k : Nat) : Int) + q := by omega
      rw [cell_eq_false_of_gt t _ hgt]
      have hne : ¬(q = -1 ∨ q = 0 ∨ q = 1) := by omega
      simp [hne]
  -- Left edge crystal at t = 2^k + 1: D 0 = 1, D 1 = 1, D 2 = 0, D 3 = 1!
  have ⟨hD0, hD1, hD2, hD3⟩ := leftDiag4_at_pow2_add_one k hk3
  have hL_cell : ∀ d : Nat, cell t (-(t : Int) + (d : Int)) = D d t := by
    intro d; unfold D; rw [show -(t : Int) + (d : Int) = (d : Int) - (t : Int) by omega]
  -- Explicit list of (w - 1) left-edge positions and (w + 4) right-island positions:
  let psL : List Int := (List.range (w - 1)).map (fun a : Nat => -(t : Int) - (a : Int))
  let psR : List Int := (List.range (w + 4)).map (fun i : Nat => ((2 ^ k : Nat) : Int) - ((w + 2 : Nat) : Int) + (i : Int))
  refine ⟨t, psL ++ psR, ?_, ?_⟩
  · -- Prove Nodup of windows by proving bit-level distinguishability!
    have hget : ∀ (p : Int) (idx : Nat) (hidx : idx < w + 1),
        (rowWindow cell t p (w + 1))[idx]'(by simp [rowWindow, hidx]) = cell t (p + (idx : Int)) := by
      intro p idx hidx; simp [rowWindow]
    have hL_bit : ∀ a idx, a < w - 1 → idx < w + 1 →
        (idx < a → cell t (-(t : Int) - (a : Int) + (idx : Int)) = false) ∧
        (idx = a → cell t (-(t : Int) - (a : Int) + (idx : Int)) = true) ∧
        (idx = a + 1 → cell t (-(t : Int) - (a : Int) + (idx : Int)) = true) ∧
        (idx = a + 2 → cell t (-(t : Int) - (a : Int) + (idx : Int)) = false) ∧
        (idx = a + 3 → cell t (-(t : Int) - (a : Int) + (idx : Int)) = true) := by
      intro a idx ha hidx
      refine ⟨fun h => cell_eq_false_of_lt t _ (by omega), fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rw [show -(t : Int) - (a : Int) + (idx : Int) = -(t : Int) + ((0 : Nat) : Int) by omega, hL_cell 0, hD0]
      · rw [show -(t : Int) - (a : Int) + (idx : Int) = -(t : Int) + ((1 : Nat) : Int) by omega, hL_cell 1, hD1]
      · rw [show -(t : Int) - (a : Int) + (idx : Int) = -(t : Int) + ((2 : Nat) : Int) by omega, hL_cell 2, hD2]
      · rw [show -(t : Int) - (a : Int) + (idx : Int) = -(t : Int) + ((3 : Nat) : Int) by omega, hL_cell 3, hD3]
    have hR_bit : ∀ i idx, i < w + 4 → idx < w + 1 →
        cell t (((2 ^ k : Nat) : Int) - ((w + 2 : Nat) : Int) + (i : Int) + (idx : Int)) =
          decide (i + idx = w + 1 ∨ i + idx = w + 2 ∨ i + idx = w + 3) := by
      intro i idx hi hidx
      rw [show ((2 ^ k : Nat) : Int) - ((w + 2 : Nat) : Int) + (i : Int) + (idx : Int) =
          ((2 ^ k : Nat) : Int) + (((i + idx : Nat) : Int) - ((w + 2 : Nat) : Int)) by omega,
        hR_val _ (by omega)]
      have hiff : (((i + idx : Nat) : Int) - ((w + 2 : Nat) : Int) = -1 ∨
            ((i + idx : Nat) : Int) - ((w + 2 : Nat) : Int) = 0 ∨
            ((i + idx : Nat) : Int) - ((w + 2 : Nat) : Int) = 1) ↔
          (i + idx = w + 1 ∨ i + idx = w + 2 ∨ i + idx = w + 3) := by omega
      by_cases h : i + idx = w + 1 ∨ i + idx = w + 2 ∨ i + idx = w + 3
      · rw [decide_eq_true (hiff.mpr h), decide_eq_true h]
      · rw [decide_eq_false (mt hiff.mp h), decide_eq_false h]
    -- 1. psL maps injectively
    have hndL : (psL.map (fun p => rowWindow cell t p (w + 1))).Nodup := by
      rw [List.map_map]
      apply nodup_map_of_inj_on List.nodup_range
      intro a ha b hb heq
      have ha' := List.mem_range.mp ha
      have hb' := List.mem_range.mp hb
      apply Classical.byContradiction
      intro hne
      have hidx_eq : ∀ idx (hidx : idx < w + 1),
          cell t (-(t : Int) - (a : Int) + (idx : Int)) =
          cell t (-(t : Int) - (b : Int) + (idx : Int)) := by
        intro idx hidx
        have hlen : ∀ p, idx < (rowWindow cell t p (w + 1)).length := fun p => by
          simp [rowWindow, hidx]
        have h : (rowWindow cell t (-(t : Int) - (a : Int)) (w + 1))[idx]? =
            (rowWindow cell t (-(t : Int) - (b : Int)) (w + 1))[idx]? :=
          congrArg (fun l => l[idx]?) heq
        rw [List.getElem?_eq_getElem (hlen _), List.getElem?_eq_getElem (hlen _)] at h
        injection h with h
        rwa [hget _ idx hidx, hget _ idx hidx] at h
      by_cases hab : a < b
      · have h1 := hidx_eq a (by omega)
        rw [(hL_bit a a ha' (by omega)).2.1 rfl, (hL_bit b a hb' (by omega)).1 hab] at h1
        cases h1
      · have hba : b < a := by omega
        have h1 := hidx_eq b (by omega)
        rw [(hL_bit a b ha' (by omega)).1 hba, (hL_bit b b hb' (by omega)).2.1 rfl] at h1
        cases h1
    -- 2. psR maps injectively
    have hndR : (psR.map (fun p => rowWindow cell t p (w + 1))).Nodup := by
      rw [List.map_map]
      apply nodup_map_of_inj_on List.nodup_range
      intro i hi j hj heq
      have hi' := List.mem_range.mp hi
      have hj' := List.mem_range.mp hj
      have hbit : ∀ idx, idx < w + 1 →
          decide (i + idx = w + 1 ∨ i + idx = w + 2 ∨ i + idx = w + 3) =
          decide (j + idx = w + 1 ∨ j + idx = w + 2 ∨ j + idx = w + 3) := by
        intro idx hidx
        have hlen : ∀ p, idx < (rowWindow cell t p (w + 1)).length := fun p => by
          simp [rowWindow, hidx]
        have h : (rowWindow cell t (((2 ^ k : Nat) : Int) - ((w + 2 : Nat) : Int) + (i : Int)) (w + 1))[idx]? =
            (rowWindow cell t (((2 ^ k : Nat) : Int) - ((w + 2 : Nat) : Int) + (j : Int)) (w + 1))[idx]? :=
          congrArg (fun l => l[idx]?) heq
        rw [List.getElem?_eq_getElem (hlen _), List.getElem?_eq_getElem (hlen _)] at h
        injection h with h
        rw [hget _ idx hidx, hget _ idx hidx] at h
        rwa [hR_bit i idx hi' hidx, hR_bit j idx hj' hidx] at h
      apply Classical.byContradiction
      intro hne
      -- WLOG test the specific index where one window has `true` and the other has `false`!
      by_cases hij : i < j
      · by_cases hi0 : i = 0
        · by_cases hjw : j ≤ w + 1
          · have h := hbit (w + 1 - j) (by omega)
            have hT : j + (w + 1 - j) = w + 1 ∨ j + (w + 1 - j) = w + 2 ∨ j + (w + 1 - j) = w + 3 := Or.inl (by omega)
            have hF : ¬(i + (w + 1 - j) = w + 1 ∨ i + (w + 1 - j) = w + 2 ∨ i + (w + 1 - j) = w + 3) := by omega
            rw [decide_eq_false hF, decide_eq_true hT] at h; cases h
          · have h := hbit 0 (by omega)
            have hT : j + 0 = w + 1 ∨ j + 0 = w + 2 ∨ j + 0 = w + 3 := by omega
            have hF : ¬(i + 0 = w + 1 ∨ i + 0 = w + 2 ∨ i + 0 = w + 3) := by omega
            rw [decide_eq_false hF, decide_eq_true hT] at h; cases h
        · by_cases hjw : j ≤ w + 1
          · have h := hbit (w + 1 - j) (by omega)
            have hT : j + (w + 1 - j) = w + 1 ∨ j + (w + 1 - j) = w + 2 ∨ j + (w + 1 - j) = w + 3 := Or.inl (by omega)
            have hF : ¬(i + (w + 1 - j) = w + 1 ∨ i + (w + 1 - j) = w + 2 ∨ i + (w + 1 - j) = w + 3) := by omega
            rw [decide_eq_false hF, decide_eq_true hT] at h; cases h
          · by_cases hi_le : i ≤ w
            · have h := hbit 0 (by omega)
              have hT : j + 0 = w + 1 ∨ j + 0 = w + 2 ∨ j + 0 = w + 3 := by omega
              have hF : ¬(i + 0 = w + 1 ∨ i + 0 = w + 2 ∨ i + 0 = w + 3) := by omega
              rw [decide_eq_false hF, decide_eq_true hT] at h; cases h
            · have h := hbit (w + 3 - i) (by omega)
              have hT : i + (w + 3 - i) = w + 1 ∨ i + (w + 3 - i) = w + 2 ∨ i + (w + 3 - i) = w + 3 := Or.inr (Or.inr (by omega))
              have hF : ¬(j + (w + 3 - i) = w + 1 ∨ j + (w + 3 - i) = w + 2 ∨ j + (w + 3 - i) = w + 3) := by omega
              rw [decide_eq_true hT, decide_eq_false hF] at h; cases h
      · have hji : j < i := by omega
        by_cases hj0 : j = 0
        · by_cases hiw : i ≤ w + 1
          · have h := hbit (w + 1 - i) (by omega)
            have hT : i + (w + 1 - i) = w + 1 ∨ i + (w + 1 - i) = w + 2 ∨ i + (w + 1 - i) = w + 3 := Or.inl (by omega)
            have hF : ¬(j + (w + 1 - i) = w + 1 ∨ j + (w + 1 - i) = w + 2 ∨ j + (w + 1 - i) = w + 3) := by omega
            rw [decide_eq_true hT, decide_eq_false hF] at h; cases h
          · have h := hbit 0 (by omega)
            have hT : i + 0 = w + 1 ∨ i + 0 = w + 2 ∨ i + 0 = w + 3 := by omega
            have hF : ¬(j + 0 = w + 1 ∨ j + 0 = w + 2 ∨ j + 0 = w + 3) := by omega
            rw [decide_eq_true hT, decide_eq_false hF] at h; cases h
        · by_cases hiw : i ≤ w + 1
          · have h := hbit (w + 1 - i) (by omega)
            have hT : i + (w + 1 - i) = w + 1 ∨ i + (w + 1 - i) = w + 2 ∨ i + (w + 1 - i) = w + 3 := Or.inl (by omega)
            have hF : ¬(j + (w + 1 - i) = w + 1 ∨ j + (w + 1 - i) = w + 2 ∨ j + (w + 1 - i) = w + 3) := by omega
            rw [decide_eq_true hT, decide_eq_false hF] at h; cases h
          · by_cases hj_le : j ≤ w
            · have h := hbit 0 (by omega)
              have hT : i + 0 = w + 1 ∨ i + 0 = w + 2 ∨ i + 0 = w + 3 := by omega
              have hF : ¬(j + 0 = w + 1 ∨ j + 0 = w + 2 ∨ j + 0 = w + 3) := by omega
              rw [decide_eq_true hT, decide_eq_false hF] at h; cases h
            · have h := hbit (w + 3 - j) (by omega)
              have hT : j + (w + 3 - j) = w + 1 ∨ j + (w + 3 - j) = w + 2 ∨ j + (w + 3 - j) = w + 3 := Or.inr (Or.inr (by omega))
              have hF : ¬(i + (w + 3 - j) = w + 1 ∨ i + (w + 3 - j) = w + 2 ∨ i + (w + 3 - j) = w + 3) := by omega
              rw [decide_eq_false hF, decide_eq_true hT] at h; cases h
    -- 3. Disjointness between psL and psR windows!
    rw [List.map_append, List.nodup_append]
    refine ⟨hndL, hndR, ?_⟩
    intro x hx y hy hxy
    subst hxy
    obtain ⟨pL, hpL, rfl⟩ := List.mem_map.mp hx
    obtain ⟨pR, hpR, hEq⟩ := List.mem_map.mp hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hpL
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hpR
    have ha' := List.mem_range.mp ha
    have hi' := List.mem_range.mp hi
    have hbit : ∀ idx, idx < w + 1 →
        cell t (-(t : Int) - (a : Int) + (idx : Int)) =
        decide (i + idx = w + 1 ∨ i + idx = w + 2 ∨ i + idx = w + 3) := by
      intro idx hidx
      have hlen : ∀ p, idx < (rowWindow cell t p (w + 1)).length := fun p => by
        simp [rowWindow, hidx]
      have h : (rowWindow cell t (((2 ^ k : Nat) : Int) - ((w + 2 : Nat) : Int) + (i : Int)) (w + 1))[idx]? =
          (rowWindow cell t (-(t : Int) - (a : Int)) (w + 1))[idx]? :=
        congrArg (fun l => l[idx]?) hEq
      rw [List.getElem?_eq_getElem (hlen _), List.getElem?_eq_getElem (hlen _)] at h
      injection h with h
      rw [hget _ idx hidx, hget _ idx hidx] at h
      rw [← h, hR_bit i idx hi' hidx]
    -- At idx = a: LHS = true, so i + a ∈ {w + 1, w + 2, w + 3}!
    have hta := hbit a (by omega)
    rw [(hL_bit a a ha' (by omega)).2.1 rfl] at hta
    have hia : i + a = w + 1 ∨ i + a = w + 2 ∨ i + a = w + 3 := by
      simpa using hta.symm
    -- At idx = a + 1: LHS = true, so i + a + 1 ∈ {w + 1, w + 2, w + 3}, hence i + a ∈ {w + 1, w + 2}!
    have hta1 := hbit (a + 1) (by omega)
    rw [(hL_bit a (a + 1) ha' (by omega)).2.2.1 rfl] at hta1
    have hia1 : i + (a + 1) = w + 1 ∨ i + (a + 1) = w + 2 ∨ i + (a + 1) = w + 3 := by
      simpa using hta1.symm
    -- At idx = a + 2: LHS = false, so i + a + 2 ∉ {w + 1, w + 2, w + 3}, forcing i + a = w + 2!
    have hta2 := hbit (a + 2) (by omega)
    rw [(hL_bit a (a + 2) ha' (by omega)).2.2.2.1 rfl] at hta2
    have hia2 : ¬(i + (a + 2) = w + 1 ∨ i + (a + 2) = w + 2 ∨ i + (a + 2) = w + 3) := by
      simpa using hta2.symm
    have hia_eq : i + a = w + 2 := by omega
    -- Now split on a = 0 vs a ≥ 1:
    by_cases ha0 : a = 0
    · -- a = 0 ⇒ i = w + 2. Check idx = 3 (≤ w since w ≥ 4): LHS = D 3 = true, RHS = decide(w+5 ∈ {w+1,w+2,w+3}) = false!
      have ht3 := hbit 3 (by omega)
      rw [(hL_bit a 3 ha' (by omega)).2.2.2.2 (by omega)] at ht3
      have hF : ¬(i + 3 = w + 1 ∨ i + 3 = w + 2 ∨ i + 3 = w + 3) := by omega
      rw [decide_eq_false hF] at ht3; cases ht3
    · -- a ≥ 1: check idx = a - 1: LHS = false, RHS = decide(i + a - 1 = w + 1) = true!
      have htm1 := hbit (a - 1) (by omega)
      rw [(hL_bit a (a - 1) ha' (by omega)).1 (by omega)] at htm1
      have hT : i + (a - 1) = w + 1 ∨ i + (a - 1) = w + 2 ∨ i + (a - 1) = w + 3 := Or.inl (by omega)
      rw [decide_eq_true hT] at htm1; cases htm1
  · simp [psL, psR]; omega

end Ruliology.CellularAutomata.Rule30SingleRowComplexity
