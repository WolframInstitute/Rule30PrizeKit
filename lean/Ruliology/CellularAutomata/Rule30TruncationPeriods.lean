module

public import Ruliology.CellularAutomata.Rule30RecordTruncations

/-!
# The least eventual period at every cutoff of the binomial reconstruction

The two boundary streams are recovered by iterating E + E², where E shifts time.
A large dyadic iterate separates their periodic continuation from the finite errors.
The latter contribute a power of two computed by an XOR at offsets 0, 1, 3, 7, ...
The argument uses only streams, including at cutoffs between records.

Trevor Cappallo and OpenAI Codex, from Dot's two-pole observation at records.
The reconstruction and the spaced XOR transform are Tigran Nersissian's.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30TruncationPeriods
open Rule30Diagonals Rule30RecordTruncations
open Rule30RecordTruncations.Newton Rule30RecordTruncations.Slices

/-- The part of the truncation beginning at the cutoff. -/
def H (J : Nat) := dropN (G J) J

/-- Boundary bits at equal physical ages. -/
def A (J i : Nat) := D J (J+i)
def V : Nat → S
  | 0 => fun _ => false
  | j+1 => fun i => D j (j+1+i)

/-- Iterate the operator E + E². -/
def layer (f : S) : Nat → S
  | 0 => f
  | i+1 => M (layer f i) 1

theorem layers (f : S) (i j : Nat) : layer (layer f i) j = layer f (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [layer,ih,Nat.add_succ,layer]

theorem binary_jump (f : S) (k : Nat) : layer f (2^k) = M f (2^k) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ,Nat.mul_two,← layers,ih,ih,doubled,Nat.mul_two]

private theorem lift_B (a : S) (i : Nat) : layer (B a) i = B (dropN a i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [layer,ih,show 1=2^0 by rfl,jump]
    have e : dropN (dropN a i) (2^0) = dropN a (i+1) := by
      funext n; unfold dropN; rw [show n+2^0+i=n+(i+1) by omega]
    rw [e]

private theorem boundary (j i n : Nat) :
    layer (H (j+1)) i n =
    (layer (B (b (j+1))) i n ^^ layer (B (b j)) i (n+1) ^^ layer (B (b j)) i n) := by
  induction i generalizing n with
  | zero =>
    unfold H
    rw [layer,dropN,Nat.add_comm n,telescope]
    rfl
  | succ i ih =>
    simp only [layer,M,ih]
    simp [Bool.xor_comm,Bool.xor_left_comm]

/-- The terminal pair is read back from two adjacent samples of each layer. -/
theorem decode (J i : Nat) :
    layer (H J) i 0 = A J i ∧ (layer (H J) i 1 ^^ layer (H J) i 0) = V J i := by
  cases J with
  | zero =>
    have h : H 0 = B (src 0) := rfl
    simp [h,lift_B,B,dropN,A,V,src,D_zero]
  | succ j =>
    simp only [boundary,lift_B,B,dropN,sh,b,A,V,Nat.zero_add, Nat.add_comm 1 i,
      ← Nat.add_assoc]
    simp [Bool.xor_left_comm,Bool.xor_comm, Nat.add_comm, Nat.add_assoc]

private theorem ext_layers {f g : S} (h : ∀ i, layer f i 0 = layer g i 0 ∧
    (layer f i 1 ^^ layer f i 0) = (layer g i 1 ^^ layer g i 0)) : f = g := by
  suffices ∀ n i, layer f i n = layer g i n from funext (fun n => this n 0)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i
    match n with
    | 0 => exact (h i).1
    | 1 =>
      have e := (h i).2
      rw [(h i).1] at e
      simpa using e
    | n+2 =>
      have e := ih n (by omega) (i+1)
      simp only [layer,M,ih (n+1) (by omega) i] at e
      simpa using e

theorem translate_iff (J n p : Nat) :
    layer (H J) (n+p) = layer (H J) n ↔
    ∀ i, A J (n+i+p) = A J (n+i) ∧ V J (n+i+p) = V J (n+i) := by
  have e (m i : Nat) := decode J (m+i)
  constructor
  · intro h i
    specialize e (n+p) i
    rw [← layers,h,layers,show n+p+i=n+i+p by omega,(decode J (n+i)).2,
      (decode J (n+i)).1] at e
    exact ⟨e.1.symm,e.2.symm⟩
  · intro h
    apply ext_layers
    intro i
    rw [layers,layers,show n+p+i=n+i+p by omega]
    constructor
    · rw [(decode _ _).1,(decode _ _).1,(h i).1]
    · rw [(decode _ _).2,(decode _ _).2,(h i).2]

/-- Both terminal diagonals have settled by physical age J + n. -/
def Settled (J n : Nat) : Prop :=
  ∀ i, A J (n+i+Q J) = A J (n+i) ∧ V J (n+i+Q J) = V J (n+i)

theorem settles (J : Nat) : ∃ n, Settled J n := by
  obtain ⟨u,a⟩ := shared J J (by omega)
  obtain ⟨v,b'⟩ := shared J (J-1) (by omega)
  refine ⟨u+v,fun i => ?_⟩
  constructor
  · unfold A Q; rw [← Nat.add_assoc,a _ (by omega)]
  · cases J with
    | zero => rfl
    | succ j =>
      simp only [Nat.add_sub_cancel] at b'
      simp only [V,Q]
      rw [← Nat.add_assoc,b' _ (by omega)]

private theorem west (j u v : Nat) (h : ∀ i, D (j+1) (u+i) = D (j+1) (v+i))
    (g : ∀ i, D j (u+i) = D j (v+i)) :
    ∀ l ≤ j+1, ∀ i, D l (u+i) = D l (v+i) := by
  induction j with
  | zero =>
    intro l hl
    rcases (show l=0 ∨ l=1 by omega) with rfl|rfl
    · exact g
    · exact h
  | succ j ih =>
    have b' (i : Nat) : D j (u+i) = D j (v+i) := by
      have e := h (i+1)
      rw [← Nat.add_assoc,← Nat.add_assoc,D_step,D_step,g i,h i] at e
      simpa using e
    intro l hl
    by_cases e : l=j+2
    · subst l; exact h
    exact ih g b' l (by omega)

private theorem peak_bound (j p : Nat) (hp : 0 < p) (h : ∀ i ≤ j, Tail (D i) p) :
    Q j ≤ p := by
  unfold Q
  induction j with
  | zero => rw [peak]; exact (minimal 0).2.2 _ hp (h 0 (by omega))
  | succ j ih =>
    rw [peak]
    rcases Nat.le_total (peak j) (exponent (j+1)) with a|a
    · rw [Nat.max_eq_right a]; exact (minimal _).2.2 _ hp (h _ (by omega))
    · rw [Nat.max_eq_left a]; exact ih (fun i hi => h i (by omega))

theorem period_bound (J n p : Nat) (hp : 0 < p)
    (e : layer (H J) (n+p) = layer (H J) n) : Q J ≤ p := by
  have c := (translate_iff J n p).mp e
  have a (i : Nat) : D J (J+n+p+i) = D J (J+n+i) := by
    rw [show J+n+p+i=J+(n+i+p) by omega, Nat.add_assoc J n i]
    exact (c i).1
  apply peak_bound J p hp
  have all (l : Nat) (hl : l ≤ J) (i : Nat) :
      D l (J+n+p+i) = D l (J+n+i) := by
    cases J with
    | zero => have : l=0 := by omega
              subst l; exact a i
    | succ j =>
      refine west j _ _ a ?_ l hl i
      intro r
      rw [show j+1+n+p+r=j+1+(n+r+p) by omega,Nat.add_assoc (j+1) n r]
      exact (c r).2
  intro i hi
  refine ⟨J+n,fun m hm => ?_⟩
  simpa only [show J+n+p+(m-(J+n))=m+p by omega, Nat.add_sub_of_le hm] using
    all i hi (m-(J+n))

private theorem nonzero (J n : Nat) : layer (H J) n ≠ (fun _ => false) := by
  intro e
  have z (i : Nat) : A J (n+i) = false ∧ V J (n+i) = false := by
    have a := decode J (n+i)
    rw [← layers,e] at a
    have b' (m : Nat) : layer (fun _ => false) m = fun _ => false := by
      induction m with
      | zero => rfl
      | succ m ih => rw [layer,ih]; rfl
    rw [b'] at a
    exact ⟨a.1.symm,a.2.symm⟩
  cases J with
  | zero => have a := (z 0).1; simp [A,D_zero] at a
  | succ j =>
    have back (l : Nat) (s : ∀ i, D (l+1) (j+1+(n+i)) = false)
        (t : ∀ i, D l (j+1+(n+i)) = false) : False := by
      induction l with
      | zero => simpa [D_zero] using t 0
      | succ l ih =>
        apply ih t
        intro i
        have h := s (i+1)
        rw [← Nat.add_assoc n,← Nat.add_assoc,D_step,t i,s i] at h
        simpa using h
    exact back j (fun i => (z i).1) (fun i => (z i).2)

private theorem grow {f : S} {n p : Nat} (h : layer f (n+p) = layer f n)
    (m : Nat) (hm : n ≤ m) : layer f (m+p) = layer f m := by
  rw [show m+p=n+p+(m-n) by omega,← layers,h,layers,Nat.add_sub_of_le hm]

private theorem tower {f : S} {k : Nat} (h : M f (2^k) = f) (l : Nat) (le : k ≤ l) :
    M f (2^l) = f := by
  induction le with
  | refl => exact h
  | step _ ih => rw [Nat.pow_succ,← doubled,ih,ih]

theorem triple {f : S} {p : Nat} (h : M f p = f) : Per f (3*p) := by
  intro i
  have a := congrFun h i
  have b' := congrFun h (i+p)
  unfold M at a b'
  rw [show i+3*p=i+p+p+p by omega,← a,← b']
  simp [Bool.xor_comm]

private theorem triple_down {f : S} {k l : Nat} (le : k ≤ l)
    (h : M f (2^l) = f) (e : Per f (3*2^k)) : M f (2^k) = f := by
  have fix : M (M f (2^k)) (2^k) = M f (2^k) := by
    rw [doubled]
    funext i
    unfold M
    rw [show i+2^k*2+2^k*2=i+2^k+3*2^k by omega,e,show i+2^k*2=i+2^k+2^k by omega]
    exact Bool.xor_comm _ _
  have same (r : Nat) (hr : k ≤ r) : M f (2^r) = M f (2^k) := by
    induction hr with
    | refl => rfl
    | @step r hkr hh => rw [Nat.pow_succ,← doubled,hh,tower fix r hkr]
  exact (same l le).symm.trans h

private theorem tail_add {f g : S} {p : Nat} (a : Tail f p) (b' : Tail g p) :
    Tail (plus f g) p := by
  obtain ⟨s,u⟩ := a
  obtain ⟨t,v⟩ := b'
  exact ⟨s+t,fun i hi => by unfold plus; rw [u _ (by omega),v _ (by omega)]⟩

theorem tail_M {f : S} {p : Nat} (a : Tail f p) (l : Nat) : Tail (M f l) p := by
  obtain ⟨s,u⟩ := a
  refine ⟨s,fun i hi => ?_⟩
  unfold M
  rw [show i+p+l+l=i+l+l+p by omega,show i+p+l=i+l+p by omega,u _ (by omega),u _ (by omega)]

private theorem kill_odd {f : S} {k l : Nat} (h : Tail f (2^l))
    (e : Tail f (3*2^k)) : Tail f (2^k) := by
  by_cases le : l ≤ k
  · exact Rule30LeftUnbounded.EvPer.of_dvd h (Nat.pow_dvd_pow _ le)
  have reduce (n : Nat) (b' : k ≤ n) (v : Tail f (2^n)) : Tail f (2^k) := by
    induction b' with
    | refl => exact v
    | @step j hj ih =>
      apply ih
      obtain ⟨s,u⟩ := v
      have z := Rule30LeftUnbounded.EvPer.of_dvd e
        (Nat.mul_dvd_mul_left 3 (Nat.pow_dvd_pow 2 hj))
      obtain ⟨t,w⟩ := z
      refine ⟨s+t,fun i hi => ?_⟩
      rw [← u (i+2^j) (Nat.le_trans (Nat.le_trans (Nat.le_add_right s t) hi) (Nat.le_add_right _ _)),Nat.pow_succ,show i+2^j+2^j*2=i+3*2^j by omega,
        w _ (by omega)]
  exact reduce l (by omega) h

/-- XOR the first stream with the second at offsets 2^r - 1 for r < b. -/
def sparse (a c : S) (i : Nat) : Nat → Bool
  | 0 => a i
  | b'+1 => sparse a c i b' ^^ c (i+(2^b'-1))

private theorem predecessor (f : S) (k : Nat) :
    (layer f (2^k-1) 1 ^^ layer f (2^k-1) 0) = (f (2^k-1) ^^ f (2^(k+1)-1)) := by
  let g : S := fun i => f (i-1)
  have lift' (m i : Nat) : layer g m (i+1) = layer f m i := by
    induction m generalizing i with
    | zero => rfl
    | succ m ih =>
      simp only [layer,M]
      rw [ih (i+1),ih (i+1+1)]
  have e := congrFun (binary_jump g k) 0
  have pos := Nat.two_pow_pos k
  conv at e => lhs; rw [show 2^k=2^k-1+1 by omega,layer,M]
  rw [lift' _ 0,lift' _ 1] at e
  simp only [M,g,Nat.zero_add] at e
  rw [Bool.xor_comm,e,Nat.pow_succ,Nat.mul_two]

/-- The sparse cancellation test reads a single bit in the shifted layer. -/
theorem sparse_sample (f a c : S) (h : ∀ i, layer f i 0 = a i ∧
    (layer f i 1 ^^ layer f i 0) = c i) (i k : Nat) :
    sparse a c i k = layer f i (2^k-1) := by
  induction k with
  | zero => exact (h i).1.symm
  | succ k ih =>
    rw [sparse,ih,← (h _).2,← layers,predecessor]
    simp

private theorem at_layer {f : S} {p : Nat} (h : Tail f p) (n : Nat) :
    Tail (layer f n) p := by
  induction n with
  | zero => exact h
  | succ n ih => rw [layer]; exact tail_M ih 1

private theorem off_forward {f : S} {d : Nat} (z : layer f d = (fun _ => false))
    (n : Nat) (hn : d ≤ n) : layer f n = (fun _ => false) := by
  induction hn with
  | refl => exact z
  | step _ ih => rw [layer,ih]; rfl

private theorem zero_cycle (f : S) (l : Nat) (z : layer f (2^l) = (fun _ => false)) :
    ∀ i, 2^l ≤ i → f (i+2^l) = f i := by
  rw [binary_jump] at z
  intro i hi
  have e := congrFun z (i-2^l)
  simp only [M,Nat.sub_add_cancel hi] at e
  symm; simpa using e

private theorem nil_iff (f : S) (l : Nat) (z : layer f (2^l) = (fun _ => false))
    (k : Nat) :
    Tail f (2^k) ↔ ∀ i ≥ 2^k, layer f i (2^(l+1)-1) = false := by
  have hd := Nat.two_pow_pos l
  have off (i : Nat) : layer (layer f i) (2^l) = (fun _ => false) := by
    rw [layers]; exact off_forward z _ (by omega)
  constructor
  · intro t i hi
    obtain ⟨n,u⟩ := at_layer t (i-2^k)
    have ez (m : Nat) (hm : n ≤ m) : layer f i m = false := by
      rw [← Nat.sub_add_cancel hi,← layers,binary_jump,M]
      rw [u (m+2^k) (Nat.le_trans hm (Nat.le_add_right _ _))]; simp
    have a := Rule30LeftReset.periodic_iter (zero_cycle _ _ (off i)) n
      (2^(l+1)-1) (by rw [Nat.pow_succ];omega)
    rw [← a,ez _ (by have := Nat.mul_le_mul_left n hd; omega)]
  · intro tests
    have step (i : Nat) (hi : 2^k ≤ i) : ∀ m ≥ 2^(l+1)-1, layer f i m = false := by
      suffices ∀ b j, 2^k ≤ j → 2^l ≤ j+b → ∀ m ≥ 2^(l+1)-1, layer f j m = false from
        this (2^l) i hi (by omega)
      intro b
      induction b with
      | zero =>
        intro j _ hj m _
        rw [off_forward z j (by omega)]
      | succ b ih =>
        intro j hj hjb m hm
        induction hm with
        | refl => exact tests j hj
        | @step m h prev =>
          have c := zero_cycle _ _ (off j)
          have hm' : 2^l ≤ m := Nat.le_trans (show 2^l ≤ 2^(l+1)-1 by rw [Nat.pow_succ]; omega) h
          have ee := ih (j+1) (by omega) (by omega) (m+2^l-1) (by omega)
          rw [layer,M,Nat.sub_add_cancel (show 1 ≤ m+2^l by omega),
            show m+2^l+1=m+1+2^l by omega,c m hm',c (m+1) (by omega),prev] at ee
          simpa using ee
    refine ⟨2^(l+1)-1+2^k,fun i hi => ?_⟩
    have a := step (2^k) (by omega) (i-2^k) (by omega)
    rw [binary_jump,M] at a
    simp only [Nat.sub_add_cancel (show 2^k ≤ i by omega)] at a
    symm; simpa using a

/-- Error between the observed bit and its settled value one large dyadic jump later. -/
def error (f : S) (l i : Nat) := f i ^^ f (2^l+i)

/-- A test at boundary offset i. Only the original diagonals enter the test. -/
def test (J l i : Nat) := sparse (error (A J) l) (error (V J) l) i (l+1)

/-- Last nonzero test plus one, or zero when all tests vanish. -/
def last (e : S) : Nat → Nat
  | 0 => 0
  | n+1 => if e n then n+1 else last e n

theorem last_spec (e : S) (n b' : Nat) :
    last e n ≤ b' ↔ ∀ i ≥ b', i < n → e i = false := by
  induction n with
  | zero => simp [last]
  | succ n ih =>
    rw [last]
    cases a : e n with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,ih]
      constructor
      · intro h i hi il
        by_cases u : i=n
        · exact u.symm ▸ a
        exact h i hi (by omega)
      · exact fun h i hi il => h i hi (by omega)
    | true =>
      simp only [↓reduceIte]
      constructor
      · intro _ _ _ _; omega
      · intro h
        apply Nat.le_of_not_gt
        intro b
        have := h n (by omega) (by omega)
        simp_all

/-- The transient order using a settled dyadic offset 2^l divisible by Q J. -/
def order (J l : Nat) := last (test J l) (2^l)

private theorem split_data (J l : Nat) (le : peak J ≤ l) (z : Settled J (2^l)) :
    M (layer (H J) (2^l)) (Q J) = layer (H J) (2^l) ∧
    layer (plus (H J) (layer (H J) (2^l))) (2^l) = (fun _ => false) := by
  have core : M (layer (H J) (2^l)) (Q J) = layer (H J) (2^l) := by
    rw [Q,← binary_jump,layers]
    exact (translate_iff _ _ _).mpr z
  refine ⟨core,?_⟩
  have u := tower core l le
  rw [binary_jump]
  have dist (f g : S) (m : Nat) : M (plus f g) m = plus (M f m) (M g m) := by
    funext i; simp [M,plus,Bool.xor_comm,Bool.xor_left_comm]
  rw [dist,u,← binary_jump]
  funext i; simp [plus]

private theorem err_sample (J l i : Nat) :
    test J l i = layer (plus (H J) (layer (H J) (2^l))) i (2^(l+1)-1) := by
  apply sparse_sample
  intro n
  have dist (f g : S) (m : Nat) : layer (plus f g) m = plus (layer f m) (layer g m) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [layer,ih,layer,layer]
      funext j; simp [M,plus,Bool.xor_left_comm]
  rw [dist,layers]
  constructor
  · simp only [plus,(decode _ _).1,error]
  · unfold plus error
    rw [← (decode _ _).2,← (decode _ _).2]
    simp [Bool.xor_comm,Bool.xor_left_comm]

theorem transient_period (J l k : Nat) (le : peak J ≤ l) (z : Settled J (2^l)) :
    Tail (plus (H J) (layer (H J) (2^l))) (2^k) ↔ order J l ≤ 2^k := by
  have a := (split_data J l le z).2
  rw [nil_iff _ l a,order,last_spec]
  constructor
  · intro t i hi _
    rw [err_sample,t i hi]
  · intro t i hi
    by_cases h : i < 2^l
    · rw [← err_sample,t i hi h]
    rw [off_forward a _ (by omega)]

private theorem tail_drop (f : S) (J p : Nat) : Tail f p ↔ Tail (dropN f J) p := by
  constructor
  · rintro ⟨n,u⟩
    refine ⟨n,fun i hi => ?_⟩
    rw [dropN,dropN,show i+p+J=i+J+p by omega,u _ (by omega)]
  · rintro ⟨n,u⟩
    refine ⟨n+J,fun i hi => ?_⟩
    have e := u (i-J) (by omega)
    rwa [dropN,dropN,show i-J+p+J=i+p by omega, Nat.sub_add_cancel (by omega)] at e

private theorem core_bound {J l k : Nat} (c : M (layer (H J) (2^l)) (Q J) =
    layer (H J) (2^l)) (h : Tail (H J) (3*2^k)) : peak J ≤ k := by
  have p := Nat.two_pow_pos (peak J)
  have t := pure_tail (by unfold Q;omega : 0 < 3*Q J) (triple c) (at_layer h (2^l))
  by_cases le : peak J ≤ k
  · exact le
  have u := triple_down (k:=k) (l:=peak J) (by omega) c t
  rw [← binary_jump,layers] at u
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (period_bound J _ _ (Nat.two_pow_pos _) u)

/-- Exact criterion for every dyadic candidate multiplier, at every cutoff. -/
theorem triple_iff (J l k : Nat) (le : peak J ≤ l) (z : Settled J (2^l)) :
    Tail (G J) (3*2^k) ↔ Q J ≤ 2^k ∧ order J l ≤ 2^k := by
  obtain ⟨c,a⟩ := split_data J l le z
  have pwr := Nat.pow_le_pow_iff_right (a:=2) (n:=peak J) (m:=k) (by decide)
  rw [tail_drop _ J]
  change Tail (H J) _ ↔ _
  constructor
  · intro h
    refine ⟨pwr.mpr (core_bound c h),(transient_period _ _ _ le z).mp ?_⟩
    exact kill_odd (l:=l) ⟨2^l,zero_cycle _ _ a⟩ (tail_add h (at_layer h (2^l)))
  · rintro ⟨hp,hs⟩
    have u := (transient_period _ _ _ le z).mpr hs
    have v := triple (tower c k (pwr.mp hp))
    have w := multiple u 3
    rw [Nat.mul_comm] at w
    have b' := tail_add w (show Tail _ (3*2^k) from ⟨0,fun i _ => v i⟩)
    have cancel (f g : S) : plus (plus f g) g = f := by funext i; simp [plus]
    rwa [cancel] at b'

/-- The odd part cannot disappear, even away from period records. -/
theorem not_dyadic (J k : Nat) : ¬ Tail (G J) (2^k) := by
  intro h
  obtain ⟨n,u⟩ := (tail_drop _ J _).mp h
  have a : ∀ i ≥ n, H J (i+2^k) = H J i := u
  let l := n+k
  have le : n ≤ 2^l := Nat.le_trans (Nat.le_add_right n k) (Nat.le_of_lt Nat.lt_two_pow_self)
  have e := Rule30LeftReset.periodic_iter a (2^n)
  apply nonzero J (2^l)
  rw [binary_jump]
  funext i
  have b' := e (i+2^l) (by omega)
  rw [← Nat.pow_add] at b'
  change (H J (i+2^l) ^^ H J (i+2^l+2^l)) = false
  change H J (i+2^l+2^l) = _ at b'
  rw [b']; simp

/-- If both boundary streams settle within m offsets, the order is at most m. -/
theorem order_bound (J l m : Nat) (le : peak J ≤ l) (z : Settled J m) :
    order J l ≤ m := by
  have eq := (translate_iff J m (Q J)).mpr z
  have b' : M (layer (H J) m) (Q J) = layer (H J) m := by
    rw [Q,← binary_jump,layers]; exact eq
  have h := tower b' l le
  rw [← binary_jump,layers] at h
  rw [order,last_spec]
  intro i hi _
  have zero (j : Nat) (hj : m ≤ j) : error (A J) l j = false ∧ error (V J) l j = false := by
    have a := (translate_iff J j (2^l)).mp (grow h j hj) 0
    simp only [Nat.add_zero] at a
    unfold error
    rw [Nat.add_comm (2^l),a.1,a.2]
    simp
  suffices ∀ b', sparse (error (A J) l) (error (V J) l) i b' = false from this _
  intro b'
  induction b' with
  | zero => exact (zero i hi).1
  | succ b' ih => rw [sparse,ih,(zero _ (by omega)).2]; rfl

private theorem sharp (J k : Nat) (t : Tail (G J) (3*2^k))
    (m : ∀ i, i < k → ¬ Tail (G J) (3*2^i)) : Least (G J) (3*2^k) := by
  have pos := Nat.two_pow_pos k
  obtain ⟨p,hp⟩ := least_exists _ (by omega) t
  obtain ⟨d,e⟩ := least_dvd hp t
  have nz := hp.1
  have z : 0 < d := Nat.pos_of_ne_zero (by intro u; rw [u,Nat.mul_zero] at e; omega)
  by_cases even : d%2=0
  · have b' : d=d/2*2 := by omega
    rw [b',← Nat.mul_assoc p] at e
    cases k with
    | zero => simp at e; omega
    | succ k =>
      rw [Nat.pow_succ] at e
      have q : 3*2^k=p*(d/2) := by omega
      exact False.elim (m k (by omega) (q.symm ▸ multiple hp.2.1 (d/2)))
  have u := divides_aux d k ⟨p,e.trans (Nat.mul_comm _ _)⟩ (by omega)
  obtain ⟨r,hr⟩ := u
  have v := Nat.le_of_dvd (by decide : 0<3) (show d ∣ 3 from ⟨r,hr⟩)
  rcases (show d=1 ∨ d=3 by omega) with h|h
  · rw [h,Nat.mul_one] at e
    rwa [e]
  rw [h] at e
  have g : 2^k=p := by omega
  exact False.elim (not_dyadic J k (g.symm ▸ hp.2.1))

/-- A certificate for the smallest power of two at least the larger of Q and the order. -/
def Ceiling (x k : Nat) : Prop := x ≤ 2^k ∧ ∀ i < k, 2^i < x

theorem ceiling_exists (x : Nat) : ∃ k, Ceiling x k := by
  suffices ∀ n, x ≤ 2^n → ∃ k, Ceiling x k from this x (Nat.le_of_lt Nat.lt_two_pow_self)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h : ∃ i < n, x ≤ 2^i
    · obtain ⟨i,u,v⟩ := h; exact ih i u v
    exact ⟨n,hn,fun i hi => Nat.lt_of_not_ge (fun e => h ⟨i,hi,e⟩)⟩

/-- Full least-period formula. A settled dyadic offset and the finite XOR test suffice. -/
theorem exact_period (J l k : Nat) (le : peak J ≤ l) (z : Settled J (2^l))
    (h : Ceiling (max (Q J) (order J l)) k) : Least (G J) (3*2^k) := by
  refine sharp J k ((triple_iff J l k le z).mpr (by have := h.1; omega)) ?_
  intro i hi t
  obtain ⟨a,b'⟩ := (triple_iff J l i le z).mp t
  have := h.2 i hi
  omega

/-- No record assumption or a priori settling bound is needed. -/
theorem every_cutoff (J : Nat) : ∃ l k, peak J ≤ l ∧ Settled J (2^l) ∧
    Ceiling (max (Q J) (order J l)) k ∧ Least (G J) (3*2^k) := by
  obtain ⟨n,u⟩ := settles J
  let l := n+peak J
  have hn : n ≤ 2^l := Nat.le_trans (Nat.le_add_right n _) (Nat.le_of_lt Nat.lt_two_pow_self)
  have le : peak J ≤ l := by unfold l; omega
  have z := (translate_iff J (2^l) (Q J)).mp (grow ((translate_iff _ _ _).mpr u) _ hn)
  obtain ⟨k,h⟩ := ceiling_exists (max (Q J) (order J l))
  exact ⟨l,k,le,z,h,exact_period _ _ _ le z h⟩

/-- Settling by age J + Q J makes the least eventual period exactly 3 Q J. -/
theorem early_settling (J : Nat) (z : Settled J (Q J)) : Least (G J) (3*Q J) := by
  have a := order_bound J (peak J) _ (Nat.le_refl _) z
  apply exact_period J (peak J) (peak J) (Nat.le_refl _) z
  rw [Nat.max_eq_left a]
  refine ⟨Nat.le_refl _,fun i hi => Nat.lt_of_not_ge (fun e => ?_)⟩
  exact Nat.not_le_of_gt hi ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp e)

end Ruliology.CellularAutomata.Rule30TruncationPeriods
