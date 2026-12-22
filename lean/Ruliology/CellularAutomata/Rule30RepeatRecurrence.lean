module

public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30FiniteConfigs
public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen

/-!
# Repeat bounds by the earlier start, and no standard episturmian tails

Two windows of a column of a configuration with a leftmost black cell `lo` read the column and its
`orCol` mask. `Rule30FiniteMaskedJen.window_jen_col` bounds the length of a repeat by its later
start. This module bounds it by its earlier start at specific lags, and turns the later-start bound
into a combinatorial exclusion.

* **Abstract recurrence.** A sequence `f` satisfies `Bound f C` if every repeat of length `d`
  between positions `i < j` has `d ≤ j + C`. Such a sequence has pairwise distinct factors of length
  `n` at the first `n - C` positions (`factors`), leaves every value `z` inside `[i, 2 i + C + 3)`
  (`pulse`), and does so in `n` disjoint dyadic windows below `2^n (C + 3)` (`logarithmic`).
* **Standard episturmian words.** `Standard U letter` is iterated right palindromic closure over a
  finite alphabet: `U 0 = []`, and `U (n + 1)` is a shortest palindrome with prefix
  `U n ++ [letter n]`. By Droubay, Justin and Pirillo (2001) these prefixes are exactly those of the
  standard episturmian words. Any letter-to-word map `φ` with unbounded output, empty images
  allowed, produces arbitrarily late repeats of ratio at least `2^|A| / (2^|A| - 1)`, where `A` is
  any finite alphabet containing a tail of the directive (`quantitative`). No sequence with
  `Bound f C` has such a tail (`no_standard_image`).
* **Physical bounds.** The single-seed trace `gamma t = (evol seed t 0, orCol seed 0 t)` has
  `Bound gamma 0` (`seed_bound`). If column `a` of any configuration with leftmost black cell `lo`
  has period `P` from `T` (`Clock`), the mask read in whole cycles satisfies
  `P * d + 1 ≤ a + T - lo + P * j` (`cap`) and hence a `Bound` (`mask_bound`). Neither the trace nor
  any clock mask has a standard episturmian tail (`center_no_standard_image`,
  `mask_no_standard_image`).
* **Earlier-start bounds.** A kernel-checked prefix trie of 44 layers shows that, behind the moving
  left edge of every configuration with a leftmost black cell, the cell at depth `q - 1` is black
  from age `cutoff q` for `q ∈ {1, 2, 5, 10, 31}` (ages `0, 1, 4, 11, 43`) (`black`), and that from
  age 43 every `q ≤ 29` has a black cell at a depth `d` with `d < q ≤ d + 5` (`nearby`). A black
  cell that one window sees and the other cannot reach bounds the repeat length by
  `a + i - lo + 1` at lags `1, 2, 5, 10, 31` (`sharp`) and by `a + i - lo + 5` at lags up to `29`
  from age `43` (`short`), where `i` is the earlier start. For the single seed this gives
  `M ≤ i + 1` and `M ≤ i + 5` (`genuine`). Under a clock the cycle mask obeys
  `P * d ≤ a + T + P * i - lo` when `P * (j - i)` is one of those lags (`mask_sharp`), and a
  constant run of cycles has length at most `i + (a + T - lo) / P + 1` (`constant_run`).

The earlier-start bounds improve `window_jen_col` at the stated lags. Their ages are explicit and
small; `Rule30FourFronts` gives the settled left sides on all wheels through 87,866, from a later
tick.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30RepeatRecurrence

open Ruliology.CellularAutomata.Rule30Realization
open Ruliology.CellularAutomata.Rule30FiniteConfigs
open Ruliology.CellularAutomata.Rule30FiniteMaskedJen

/-! ## Repeats and the single-seed trace -/

/-- `f` repeats `d` values from `i` at `j`: `f (i + r) = f (j + r)` for every `r < d`. -/
def Match {α : Type} (f : Nat → α) (i j d : Nat) :=
  ∀ r, r<d → f (i+r)=f (j+r)

/-- The single-seed trace: the center cell and the `orCol` mask of column `0`. -/
def gamma (t : Nat) := (evol seed t 0, orCol seed 0 t)

/-- A repeat of length `d` of the single-seed trace from `i` at `j > i` has `d ≤ j`. -/
theorem seed_repeat {i j d : Nat} (lt : i<j) (h : Match gamma i j d) : d≤j := by
  apply Nat.le_of_not_gt
  intro l
  exact window_jen_col (x:=seed) (lo:=0) (i:=0) (by decide)
    (by intro p hp; simp [seed,show p≠0 by omega]) j lt (by omega)
    (fun s u => congrArg Prod.fst (h s (by omega)))
    (fun s u => congrArg Prod.snd (h s (by omega)))

/-- Column `a` of `x` has period `P > 0` from age `T`, and `lo` is the leftmost black cell of `x`. -/
structure Clock (x : Int → Bool) (a lo : Int) (T P : Nat) : Prop where
  hit : x lo=true
  empty : ∀ p, p<lo → x p=false
  pos : 0<P
  repeats : ∀ t, T≤t → evol x (t+P) a=evol x t a

/-- The `orCol` mask of column `a` read in whole cycles: cycle `k` is the word of length `P`
starting at age `T + P * k`. -/
def mask (x : Int → Bool) (a : Int) (T P k : Nat) (r : Fin P) :=
  orCol x a (T+P*k+r.val)

variable {x : Int → Bool} {a lo : Int} {T P : Nat}

/-- Under a clock, `lo < a + T + P`. -/
theorem onset (c : Clock x a lo T P) : lo<a+T+P := by
  apply Int.lt_of_not_ge
  intro e
  let n := (lo-a).toNat-P
  have h := c.repeats n (by unfold n; omega)
  have b := evol_left_edge c.hit c.empty (n+P)
  rw [show lo-↑(n+P)=a by unfold n; omega,h,
      evol_eq_false_of_lt c.empty n a (by have := c.pos; unfold n; omega)] at b
  contradiction

private theorem aligned (c : Clock x a lo T P) (k s : Nat) :
    evol x (T+P*k+s) a=evol x (T+s) a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,show T+(P*k+P)+s=T+P*k+s+P by omega,c.repeats _ (by omega),ih]

/-- Under a clock, `d` equal mask cycles from cycle `i` at cycle `j > i` satisfy
`P * d + 1 ≤ a + T - lo + P * j`. -/
theorem cap (c : Clock x a lo T P) {i j d : Nat} (lt : i<j)
    (h : Match (mask x a T P) i j d) :
    (↑(P*d) : Int)+1 ≤ a+T-lo+↑(P*j) := by
  have pos := c.pos
  have big := onset c
  have jp : P≤P*j := by simpa using Nat.mul_le_mul_left P (show 1≤j by omega)
  have ij := Nat.mul_lt_mul_of_pos_left lt pos
  let m := (a+T-lo+↑(P*j)).toNat
  apply Int.le_of_not_gt
  intro l
  refine window_jen_col c.hit c.empty (i:=a) (t₁:=T+P*i) (t₂:=T+P*j)
    m (by omega) (by unfold m; omega) (fun s _ => (aligned c i s).trans (aligned c j s).symm) ?_
  intro s u
  have sd : s/P<d := (Nat.div_lt_iff_lt_mul pos).mpr (by rw [Nat.mul_comm]; unfold m at u; omega)
  have eq := congrFun (h _ sd) ⟨s%P,Nat.mod_lt _ pos⟩
  have time (k : Nat) : T+P*(k+s/P)+s%P=T+P*k+s := by
    rw [Nat.mul_add]
    have := Nat.mod_add_div s P
    omega
  simpa only [mask,time] using eq

/-- Under a clock, a mask run of period `Q > 0` covering `L` cycles from cycle `i` satisfies
`P * L + 1 ≤ a + T - lo + P * i + 2 * (P * Q)`. -/
theorem periodic_run (c : Clock x a lo T P) {i Q L : Nat} (q : 0<Q)
    (h : Match (mask x a T P) i (i+Q) (L-Q)) :
    (↑(P*L) : Int)+1 ≤ a+T-lo+↑(P*i)+2*↑(P*Q) := by
  have b := cap c (show i<i+Q by omega) h
  rw [Nat.mul_add] at b
  have := Nat.mul_le_mul_left P (show L≤L-Q+Q by omega)
  rw [Nat.mul_add] at this
  omega

/-! ## Abstract recurrence -/

/-- Every repeat of length `d` of `f` from `i` at `j > i` has `d ≤ j + C`. -/
def Bound {α : Type} (f : Nat → α) (C : Nat) :=
  ∀ i j d, i<j → Match f i j d → d≤j+C

/-- The single-seed trace satisfies `Bound gamma 0`. -/
theorem seed_bound : Bound gamma 0 := fun _ _ _ l h => seed_repeat l h

/-- Under a clock, the cycle mask satisfies `Bound (mask x a T P) ((a + T - lo - 1).toNat / P)`. -/
theorem mask_bound (c : Clock x a lo T P) :
    Bound (mask x a T P) ((a+T-lo-1).toNat/P) := by
  intro i j d lt h
  have b := cap c lt h
  have z : d-j≤(a+T-lo-1).toNat/P := by
    apply (Nat.le_div_iff_mul_le c.pos).mpr
    rw [Nat.mul_comm,Nat.mul_sub]
    omega
  omega

variable {α β : Type} {f : Nat → α} {C : Nat}

/-- Under `Bound f C`, the factors of length `n` at positions below `n - C` are pairwise distinct. -/
theorem factors (b : Bound f C) (n : Nat) {i j : Fin (n-C)}
    (same : (fun r : Fin n => f (i.val+r.val))=(fun r : Fin n => f (j.val+r.val))) : i=j := by
  have h : Match f i.val j.val n := fun r l => congrFun same ⟨r,l⟩
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with a|a|a
  · have := b _ _ _ a h; omega
  · exact a
  · have := b _ _ n a (fun r l => (h r l).symm); omega

/-- Under `Bound f C`, for `u > 0`, every repeat of length `d` from `i` at `j > i` with
`v * C ≤ j` has `v * d ≤ (v + u) * j`. -/
theorem rho (b : Bound f C) (u v : Nat) (pos : 0<u) :
    ∀ i j d, i<j → v*C≤j → Match f i j d → v*d≤(v+u)*j := by
  intro i j d lt l h
  have r := Nat.mul_le_mul_left v (b i j d lt h)
  have s : j≤u*j := by simpa using Nat.mul_le_mul_right j pos
  rw [Nat.mul_add] at r
  rw [Nat.add_mul]
  omega

/-- Under `Bound f C`, every window `[i, 2 i + C + 3)` contains a `k` with `f k ≠ z`. -/
theorem pulse (b : Bound f C) (z : α) (i : Nat) :
    ∃ k, i≤k ∧ k<2*i+C+3 ∧ f k≠z := by
  apply Classical.byContradiction
  intro none
  have eq (k : Nat) (l : i≤k) (u : k<2*i+C+3) : f k=z :=
    Classical.byContradiction (fun h => none ⟨k,l,u,h⟩)
  have e := b i (i+1) (i+C+2) (by omega) (fun r l =>
    (eq (i+r) (by omega) (by omega)).trans (eq (i+1+r) (by omega) (by omega)).symm)
  omega

/-- Under `Bound f C`, there are `n` strictly increasing positions, all below `2^n * (C + 3)`, at
which `f` differs from `z`. -/
theorem logarithmic (b : Bound f C) (z : α) (n : Nat) :
    ∃ k : Fin n → Nat, (∀ i, f (k i)≠z ∧ k i < 2^n*(C+3)) ∧
      ∀ i j, i.val<j.val → k i<k j := by
  let u := fun r : Nat => 2^r*(C+3)
  have step (r : Nat) : u (r+1)=2*u r := by
    unfold u
    rw [Nat.pow_succ,Nat.mul_comm (2^r),Nat.mul_assoc]
  have mono (i j : Nat) (l : i≤j) : u i≤u j := by
    induction l with
    | refl => exact Nat.le_refl _
    | step _ ih => rw [step]; omega
  have base (i : Nat) : C+3≤u i := by simpa [u] using mono 0 i (by omega)
  let k := fun i : Fin n => Classical.choose (pulse b z (u i.val-(C+3)))
  have bounds (i : Fin n) := Classical.choose_spec (pulse b z (u i.val-(C+3)))
  refine ⟨k,?_,?_⟩
  · intro i
    have r := bounds i
    have h := mono (i.val+1) n i.isLt
    rw [step] at h
    change f (k i)≠z ∧ k i<u n
    have := base i.val
    unfold k
    exact ⟨r.2.2,by omega⟩
  · intro i j l
    have r := bounds i
    have s := bounds j
    have h := mono (i.val+1) j.val l
    rw [step] at h
    have := base i.val
    unfold k
    omega

/-! ## Standard episturmian words -/

/-- Iterated right palindromic closure with directive `letter` over a finite alphabet: `U 0 = []`,
each `U n` is a palindrome, and `U (n + 1)` is a shortest palindrome with prefix
`U n ++ [letter n]`. -/
structure Standard (U : Nat → List β) (letter : Nat → β) : Prop where
  finite : ∃ A : List β, ∀ n, letter n∈A
  start : U 0=[]
  pal : ∀ n, (U n).reverse=U n
  extendsBy : ∀ n, U n ++ [letter n] <+: U (n+1)
  shortest : ∀ n w, U n ++ [letter n] <+: w → w.reverse=w → (U (n+1)).length≤w.length

private theorem repeat_jump (letter : Nat → β) (jump : Nat → Prop)
    (often : ∀ N, ∃ n, N≤n ∧ jump n) (A : List β) (N : Nat)
    (cover : ∀ n, N≤n → jump n → letter n∈A) :
    ∃ p n, N≤p ∧ p<n ∧ letter p=letter n ∧ jump n := by
  induction A generalizing N with
  | nil =>
    obtain ⟨i,l,h⟩ := often N
    simp at * <;> exact (cover i l h).elim
  | cons a A ih =>
    by_cases e : ∃ p, N≤p ∧ jump p ∧ letter p=a
    · obtain ⟨p,l,_,r⟩ := e
      by_cases later : ∃ n, p<n ∧ jump n ∧ letter n=a
      · obtain ⟨n,t,h,q⟩ := later
        exact ⟨p,n,l,t,r.trans q.symm,h⟩
      obtain ⟨i,j,m,w⟩ := ih (p+1) (by
        intro n t h
        exact (List.mem_cons.mp (cover n (by omega) h)).resolve_left
          (fun g => later ⟨n,t,h,g⟩))
      exact ⟨i,j,by omega,w⟩
    · exact ih N (fun n l h => (List.mem_cons.mp (cover n l h)).resolve_left
        (fun g => e ⟨n,l,h,g⟩))

private theorem suffix_short {u v w : List β} (s : u <:+ w) (t : v <:+ w)
    (l : u.length≤v.length) : u <:+ v := by
  have m := t.length_le
  have h := List.drop_suffix (v.length-u.length) v
  conv at h => lhs; arg 2; rw [List.suffix_iff_eq_drop.mp t]
  rw [List.drop_drop,show w.length-v.length+(v.length-u.length)=w.length-u.length by omega,
      ←List.suffix_iff_eq_drop.mp s] at h
  exact h

private theorem weight (φ : β → List α) {u v : List β} (p : u <+: v) :
    (u.flatMap φ).length≤(v.flatMap φ).length := by
  obtain ⟨w,rfl⟩ := p
  simp

/-- A repeated directive letter gives a palindromic competitor, and minimality bounds the added
suffix, for any letter-to-word map. -/
private theorem overlap {U : Nat → List β} {letter : Nat → β}
    (s : Standard U letter) (chain : ∀ i j, i≤j → U i <+: U j)
    {p n : Nat} (lt : p<n) (eq : letter p=letter n) (φ : β → List α) :
    ∃ z, U (n+1)=z ++ U n ∧
      (z.flatMap φ).length+( (U p).flatMap φ).length≤((U n).flatMap φ).length := by
  obtain ⟨rest,h⟩ := (s.extendsBy p).trans (chain _ n lt)
  let v := [letter p] ++ rest
  have e : U n=U p ++ v := by rw [←h,List.append_assoc]
  have r : U n=v.reverse ++ U p := by
    calc
      U n = (U n).reverse := (s.pal n).symm
      _ = v.reverse ++ U p := by rw [e,List.reverse_append,s.pal]
  have q : (U n ++ v).reverse=U n ++ v := by
    rw [List.reverse_append,s.pal]
    conv => lhs; arg 2; rw [e]
    conv => rhs; arg 1; rw [r]
    rw [List.append_assoc]
  have bound := s.shortest n (U n ++ v)
    (by refine ⟨rest,?_⟩; rw [List.append_assoc,←eq]) q
  have suf := (chain n (n+1) (by omega)).reverse
  rw [s.pal,s.pal] at suf
  obtain ⟨z,g⟩ := suf
  refine ⟨z,g.symm,?_⟩
  have hrev := congrArg List.reverse g
  rw [s.pal,List.reverse_append,s.pal] at hrev
  have small : z.reverse <:+ v := by
    apply suffix_short (w:=U (n+1))
    · rw [←hrev]; exact List.suffix_append _ _
    · exact (show v <:+ U n from ⟨U p,e.symm⟩).trans (show U n <:+ U (n+1) from ⟨z,g⟩)
    · rw [←g] at bound
      simp only [List.length_append] at bound
      rw [List.length_reverse]; omega
  obtain ⟨a,spl⟩ := small
  have rr : U n=z ++ a.reverse ++ U p := by
    rw [r,←spl,List.reverse_append,List.reverse_reverse]
  rw [rr]
  simp only [List.flatMap_append,List.length_append]
  omega

private theorem fast_repeat (w : Nat → Nat) (letter : Nat → β) (A : List β) (N : Nat)
    (mono : ∀ i j, i≤j → w i≤w j) (cover : ∀ n, N≤n → letter n∈A) (infinite : ∀ L, ∃ n, L<w n)
    (dbl : ∀ n, N≤n → w (n+1)≤2*w n) :
    ∃ p n, N≤p ∧ p<n ∧ letter p=letter n ∧ w n<w (n+1) ∧ w n≤2^A.length*w N := by
  classical
  apply Classical.byContradiction
  intro no
  have bound (m : Nat) (l : N≤m) (S : List β) (size : S.length≤A.length)
      (has : ∀ i, N≤i → i<m → w i<w (i+1) → letter i∈S) :
      w m≤2^S.length*w N := by
    induction l generalizing S with
    | refl =>
      simpa using Nat.mul_le_mul_right (w N) (show 1≤2^S.length from Nat.two_pow_pos _)
    | @step m le ih =>
      have prev := ih S size (fun i a b => has i a (by omega))
      by_cases j : w m<w (m+1)
      · have mem := has m le (by omega) j
        have len := List.length_erase_of_mem mem
        have pos : 0<S.length := List.length_pos_of_mem mem
        have v := ih (S.erase (letter m)) (by omega) (by
          intro i a b u
          apply (List.mem_erase_of_ne _).mpr (has i a (by omega) u)
          intro e
          exact no ⟨i,m,a,b,e,j,Nat.le_trans prev
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) size))⟩)
        have r := Nat.mul_le_mul_left 2 v
        rw [←Nat.mul_assoc,Nat.mul_comm 2 (2^_),←Nat.pow_succ,show (S.erase (letter m)).length.succ=S.length by omega] at r
        exact Nat.le_trans (dbl m le) r
      · exact Nat.le_trans (Nat.le_of_not_gt j) prev
  obtain ⟨m,h⟩ := infinite (2^A.length*w N)
  by_cases l : N≤m
  · exact Nat.not_lt_of_ge (bound m l A (Nat.le_refl _) (fun i a _ _ => cover i a)) h
  · have := bound N (Nat.le_refl _) A (Nat.le_refl _) (fun i a b _ => by omega)
    have := mono m N (by omega)
    omega

private theorem shift_many {i k d : Nat} (h : Match f i (i+k) d) (m : Nat) :
    Match f i (i+m*k) (d-m*k) := by
  induction m with
  | zero => simp [Match]
  | succ m ih =>
    intro r l
    rw [Nat.succ_mul] at l ⊢
    rw [ih r (by omega),show i+(m*k+k)+r=i+k+(m*k+r) by omega,
        show i+m*k+r=i+(m*k+r) by omega]
    exact h _ (by omega)

/-- If `f` reads the images `(U n).flatMap φ` of a standard episturmian directive from `offset`,
with unbounded image length, and `A` contains every `letter n` with `n ≥ start`, then for every `J`
there are `k > J` and `d` with `Match f offset (offset + k) d` and
`2^A.length * k ≤ (2^A.length - 1) * d`. -/
theorem quantitative (offset : Nat)
    {U : Nat → List β} {letter : Nat → β} (s : Standard U letter)
    (φ : β → List α) (infinite : ∀ L, ∃ n, L<((U n).flatMap φ).length)
    (reads : ∀ n i (hi : i<((U n).flatMap φ).length),
      f (offset+i)=((U n).flatMap φ)[i])
    (A : List β) (start : Nat) (tail : ∀ n, start≤n → letter n∈A)
    (J : Nat) : ∃ k d, J<k ∧ Match f offset (offset+k) d ∧
      2^A.length*k≤(2^A.length-1)*d := by
  have chain (i j : Nat) (le : i≤j) : U i <+: U j := by
    induction le with
    | refl => exact List.prefix_refl _
    | @step j _ ih => exact ih.trans ((List.prefix_append _ _).trans (s.extendsBy j))
  let w := fun i => ((U i).flatMap φ).length
  have mono (i j : Nat) (l : i≤j) : w i≤w j := weight φ (chain i j l)

  have late : ∃ M, ∀ n, M≤n → ∃ p, p<n ∧ letter p=letter n := by
    apply Classical.byContradiction
    intro no
    let bad := fun n => ¬ ∃ p, p<n ∧ letter p=letter n
    have often (N : Nat) : ∃ n, N≤n ∧ bad n := by
      apply Classical.byContradiction
      intro fail
      exact no ⟨N,fun n l => Classical.byContradiction (fun h => fail ⟨n,l,h⟩)⟩
    obtain ⟨S,h⟩ := s.finite
    obtain ⟨p,n,_,l,e,b⟩ := repeat_jump letter bad often S 0 (fun i _ _ => h i)
    exact b ⟨p,l,e⟩
  obtain ⟨M,past⟩ := late
  let R := 2^A.length
  let L := (J+1)*J
  obtain ⟨t,big⟩ := infinite (R*L+L)
  let N := M+start+t
  have lim : R*L+L<w N := Nat.lt_of_lt_of_le big (mono t N (by unfold N; omega))
  have dbl (n : Nat) (l : N≤n) : w (n+1)≤2*w n := by
    obtain ⟨p,u,e⟩ := past n (by unfold N at l; omega)
    obtain ⟨z,g,h⟩ := overlap s chain u e φ
    change _ + w p≤w n at h
    have eq : w (n+1)=(z.flatMap φ).length+w n := by
      unfold w; rw [g,List.flatMap_append,List.length_append]
    omega
  obtain ⟨p,n,l,u,e,jump,r⟩ := fast_repeat w letter A N mono
    (fun i a => tail i (by unfold N at a; omega)) infinite dbl
  obtain ⟨z,g,small⟩ := overlap s chain u e φ
  let k := (z.flatMap φ).length
  have eq : w (n+1)=k+w n := by
    unfold w k
    rw [g,List.flatMap_append,List.length_append]
  have same : Match f offset (offset+k) (w n) := by
    intro r h
    rw [reads n r h,Nat.add_assoc,reads (n+1) (k+r) (by change k+r<w (n+1); omega)]
    simp only [g,List.flatMap_append]
    rw [List.getElem_append_right (show (z.flatMap φ).length≤k+r by exact Nat.le_add_right _ _)]
    simp [k]

  change k+w p≤w n at small
  have b := mono N p l
  have rp : 1≤R := Nat.two_pow_pos _
  have pos : 1<R := by
    apply Classical.byContradiction
    intro h
    have h1 : 2^A.length=1 := by change R=1; omega
    rw [h1, Nat.one_mul] at r
    omega
  by_cases ok : J<k
  · refine ⟨k,w n,ok,same,?_⟩
    have h := Nat.mul_le_mul_left R (show k+w N≤w n by omega)
    rw [Nat.mul_add] at h
    change R*k≤(R-1)*w n
    rw [Nat.sub_mul,Nat.one_mul]
    change w n≤R*w N at r
    omega
  · have le : (J+1)*k≤L := Nat.mul_le_mul_left _ (by omega)
    have hi : J<(J+1)*k := by
      have := Nat.mul_le_mul_left (J+1) (show 1≤k by omega)
      omega
    refine ⟨_,_,hi,shift_many same (J+1),?_⟩
    have a := Nat.mul_le_mul_left R le
    have c := Nat.mul_le_mul_right (w n-(J+1)*k) (show 1≤R-1 by omega)
    rw [Nat.one_mul] at c
    change R*((J+1)*k)≤(R-1)*(w n-(J+1)*k)
    omega

/-- Under `Bound f C`, `f` does not read, from any `offset`, the images `(U n).flatMap φ` of a
standard episturmian directive with unbounded image length. Empty letter images are allowed. -/
theorem no_standard_image (b : Bound f C) (offset : Nat)
    {U : Nat → List β} {letter : Nat → β} (s : Standard U letter)
    (φ : β → List α) (infinite : ∀ L, ∃ n, L<((U n).flatMap φ).length)
    (reads : ∀ n i (hi : i<((U n).flatMap φ).length),
      f (offset+i)=((U n).flatMap φ)[i]) : False := by
  obtain ⟨A,cover⟩ := s.finite
  let R := 2^A.length
  obtain ⟨k,d,large,matchAt,q⟩ := quantitative offset s φ infinite reads A 0
    (fun i _ => cover i) (R*(offset+C))
  have lim := b offset (offset+k) d (by omega) matchAt
  have h := Nat.mul_le_mul_left (R-1) (show d≤k+(offset+C) by omega)
  rw [Nat.mul_add,Nat.sub_mul R 1 k,Nat.one_mul] at h
  have a := Nat.mul_le_mul_right k (show 1≤R from Nat.two_pow_pos _)
  rw [Nat.one_mul] at a
  have r := Nat.mul_le_mul_right (offset+C) (Nat.sub_le R 1)
  change R*k≤(R-1)*d at q
  omega

/-- The single-seed trace `gamma` does not read, from any `offset`, the images
`(U n).flatMap φ` of a standard episturmian directive with unbounded image length. -/
theorem center_no_standard_image (offset : Nat)
    {U : Nat → List β} {letter : Nat → β} (s : Standard U letter)
    (φ : β → List (Bool × Bool)) (infinite : ∀ L, ∃ n, L<((U n).flatMap φ).length)
    (reads : ∀ n i (hi : i<((U n).flatMap φ).length),
      gamma (offset+i)=((U n).flatMap φ)[i]) : False :=
  no_standard_image seed_bound offset s φ infinite reads

/-- Under a clock, the cycle mask `mask x a T P` does not read, from any `offset`, the images
`(U n).flatMap φ` of a standard episturmian directive with unbounded image length. -/
theorem mask_no_standard_image (c : Clock x a lo T P) (offset : Nat)
    {U : Nat → List β} {letter : Nat → β} (s : Standard U letter)
    (φ : β → List (Fin P → Bool)) (infinite : ∀ L, ∃ n, L<((U n).flatMap φ).length)
    (reads : ∀ n i (hi : i<((U n).flatMap φ).length),
      mask x a T P (offset+i)=((U n).flatMap φ)[i]) : False :=
  no_standard_image (mask_bound c) offset s φ infinite reads

/-! ## Black cells behind the moving left edge -/

/-- A node `(r, v)` fixes the `r` cells nearest the moving left edge to the low `r` bits of `v`. -/
abbrev Node := Nat × Nat

/-- The certified prefix layers: at age `t` the `r` cells nearest the moving left edge of every
configuration with a leftmost black cell match the low bits of some node of `layer t`
(`layer t = layer 43` for `t ≥ 43`). -/
private def layer : Nat → List Node
  | 0 => [(1,1)]
  | 1 => [(2,3)]
  | 2 => [(4,3),(4,11)]
  | 3 => [(4,11),(5,19)]
  | 4 => [(5,19),(6,59)]
  | 5 => [(6,59),(7,19)]
  | 6 => [(7,19),(7,123)]
  | 7 => [(7,123),(9,19),(9,275)]
  | 8 => [(9,19),(9,275),(9,123),(10,891)]
  | 9 => [(9,123),(10,891),(9,275),(11,531)]
  | 10 => [(9,275),(11,531),(10,891),(11,1659)]
  | 11 => [(10,891),(11,1659),(11,531),(12,1811)]
  | 12 => [(11,531),(12,1811),(11,1659),(12,891)]
  | 13 => [(11,1659),(12,891),(12,1811),(12,2579)]
  | 14 => [(12,1811),(12,2579),(12,891),(13,5755)]
  | 15 => [(12,891),(13,5755),(12,2579),(14,10003)]
  | 16 => [(12,2579),(14,10003),(13,5755),(15,29563)]
  | 17 => [(13,5755),(15,29563),(14,10003),(16,14867)]
  | 18 => [(14,10003),(16,14867),(15,29563),(16,38523)]
  | 19 => [(15,29563),(16,38523),(16,14867),(17,124691)]
  | 20 => [(16,14867),(17,124691),(16,38523),(18,29563)]
  | 21 => [(16,38523),(18,29563),(17,124691),(18,80403)]
  | 22 => [(17,124691),(18,80403),(18,29563),(18,235131)]
  | 23 => [(18,29563),(18,235131),(18,80403),(19,124691)]
  | 24 => [(18,80403),(19,124691),(18,235131),(19,291707)]
  | 25 => [(18,235131),(19,291707),(19,124691),(20,866835)]
  | 26 => [(19,124691),(20,866835),(19,291707),(21,759419)]
  | 27 => [(19,291707),(21,759419),(20,866835),(21,1173267)]
  | 28 => [(20,866835),(21,1173267),(21,759419),(22,3437435)]
  | 29 => [(21,759419),(22,3437435),(21,1173267),(23,2963987)]
  | 30 => [(21,1173267),(23,2963987),(22,3437435),(23,4953723)]
  | 31 => [(22,3437435),(23,4953723),(23,2963987),(24,15853331)]
  | 32 => [(23,2963987),(24,15853331),(23,4953723),(25,3437435)]
  | 33 => [(23,4953723),(25,3437435),(24,15853331),(25,11352595)]
  | 34 => [(24,15853331),(25,11352595),(25,3437435),(25,21730939)]
  | 35 => [(25,3437435),(25,21730939),(25,11352595),(26,49407763)]
  | 36 => [(25,11352595),(26,49407763),(25,21730939),(27,70546299)]
  | 37 => [(25,21730939),(27,70546299),(26,49407763),(28,212679187)]
  | 38 => [(26,49407763),(28,212679187),(27,70546299),(30,256611963),(30,793482875)]
  | 39 => [(27,70546299),(30,256611963),(30,793482875),(28,212679187),(30,586278675),(31,1123149587)]
  | 40 => [(28,212679187),(30,586278675),(31,1123149587),(30,256611963),(30,793482875),(31,1815376763),(31,1278505851)]
  | 41 => [(30,256611963),(30,793482875),(31,1815376763),(31,1278505851),(30,586278675),(31,1123149587),(31,1286421011),(31,1823291923)]
  | 42 => [(30,586278675),(31,1123149587),(31,1286421011),(31,1823291923),(31,1815376763),(31,1278505851),(31,1867224699),(31,1330353787)]
  | _ => [(31,1815376763),(31,1278505851),(31,1867224699),(31,1330353787),(31,1286421011),(31,1823291923),(31,1123149587),(31,1660020499)]

private def raw (v : Nat) := (v <<< 2) ^^^ ((v <<< 1) ||| v)
private def size (r v : Nat) := if r<31 && v.testBit (r-1) then r+1 else r
private def children (r v : Nat) : List Node :=
  let k := size r v
  let z := raw v % 2^k
  if k=3 ∨ k=8 ∨ k=29 then [(k+1,z),(k+1,z ||| 2^k)] else [(k,z)]

/-- The first age of the black cell at depth `q - 1`: `0, 1, 4, 11` for `q = 1, 2, 5, 10`, and
`43` otherwise. -/
def cutoff (q : Nat) := if q=1 then 0 else if q=2 then 1 else if q=5 then 4
  else if q=10 then 11 else 43

/-- The lags `1, 2, 5, 10, 31`. -/
def Special (q : Nat) := q∈[1,2,5,10,31]

private def safe (t : Nat) (p : Node) : Bool :=
  decide (0<p.1) && (children p.1 p.2).all (layer (t+1)).contains &&
    [1,2,5,10,31].all (fun q => decide (t<cutoff q) ||
      (decide (q≤p.1) && p.2.testBit (q-1)))

set_option maxHeartbeats 2000000 in
private theorem cert : ∀ t : Fin 44, (layer t.val).all (safe t.val)=true := by decide +kernel

private theorem checked (t : Nat) (p : Node) (m : p∈layer t) : safe t p=true := by
  by_cases l : t<43
  · exact List.all_eq_true.mp (cert ⟨t,by omega⟩) _ m
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  rw [Nat.add_comm] at *
  have b := List.all_eq_true.mp (cert ⟨43,by decide⟩) p m
  simp only [safe,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at b ⊢
  refine ⟨b.1,fun q e => Or.inr ((b.2 q e).resolve_left ?_)⟩
  unfold cutoff; repeat' first | omega | split

private def edgeCell (x : Int → Bool) (lo : Int) (t : Nat) (i : Int) :=
  evol x t (lo-t+i)

private def Fits (x : Int → Bool) (lo : Int) (t : Nat) (p : Node) :=
  ∀ i : Nat, i<p.1 → edgeCell x lo t i=p.2.testBit i

private theorem shift {t r v : Nat} (vac : ∀ i, i<lo → x i=false)
    (pos : 0<r) (fit : Fits x lo t (r,v)) :
    Fits x lo (t+1) (size r v,raw v % 2^(size r v)) := by
  change ∀ i : Nat, i<r → edgeCell x lo t i=v.testBit i at fit
  intro i l
  change i<size r v at l
  change edgeCell x lo (t+1) i=(raw v % 2^(size r v)).testBit i
  rw [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  have bound : i≤r := by unfold size at l; split at l <;> omega
  have prev (j : Nat) (p : 0<j) : edgeCell x lo t (↑i-j)=(v <<< j).testBit i := by
    rw [Nat.testBit_shiftLeft]
    by_cases h : i≥j
    · rw [decide_eq_true h,Bool.true_and,←fit _ (by omega),show (↑(i-j):Int)=↑i-↑j by omega]
    · rw [decide_eq_false h,Bool.false_and]
      exact evol_eq_false_of_lt vac t _ (by omega)
  have step : edgeCell x lo (t+1) i =
      (edgeCell x lo t (↑i-2) ^^ (edgeCell x lo t (↑i-1) || edgeCell x lo t i)) := by
    unfold edgeCell
    rw [evol,show lo-↑(t+1)+↑i-1=lo-↑t+(↑i-2) by omega,
      show lo-↑(t+1)+↑i+1=lo-↑t+↑i by omega,show lo-↑(t+1)+↑i=lo-↑t+(↑i-1) by omega]
    rfl
  rw [step,raw,Nat.testBit_xor,Nat.testBit_or]
  have f := prev 2 (by decide)
  have g := prev 1 (by decide)
  change edgeCell x lo t (↑i-2)=_ at f
  change edgeCell x lo t (↑i-1)=_ at g
  rw [f,g]
  by_cases h : i<r
  · rw [fit i h]
  have e : i=r := by omega
  subst i
  unfold size at l
  split at l
  · rename_i g
    simp [Nat.testBit_shiftLeft,show 1≤r by omega,(Bool.and_eq_true _ _).mp g |>.2]
  · omega

private theorem extend {t r v : Nat} (fit : Fits x lo t (r,v)) (low : v.testBit r=false) :
    Fits x lo t (r+1,v) ∨ Fits x lo t (r+1,v ||| 2^r) := by
  cases e : edgeCell x lo t r with
  | false =>
    left
    intro i l
    change i<r+1 at l
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with h|h
    · subst i; exact e.trans low.symm
    · exact fit i h
  | true =>
    right
    intro i l
    change i<r+1 at l
    change edgeCell x lo t i=(v ||| 2^r).testBit i
    rw [Nat.testBit_or,Nat.testBit_two_pow]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with h|h
    · subst i; simp [e]
    · simp [show r≠i by omega,show edgeCell x lo t i=v.testBit i from fit i h]

private theorem reach (hit : x lo=true) (vac : ∀ i, i<lo → x i=false) (t : Nat) :
    ∃ p∈layer t, Fits x lo t p := by
  induction t with
  | zero =>
    refine ⟨(1,1),by decide,?_⟩
    intro i l
    change i<1 at l
    rw [show i=0 by omega]
    simpa [edgeCell,evol] using hit
  | succ t ih =>
    obtain ⟨⟨r,v⟩,m,h⟩ := ih
    have b := checked _ _ m
    simp only [safe,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.contains_iff_mem] at b
    have a := shift vac b.1.1 h
    have w := b.1.2
    unfold children at w
    dsimp only at w
    split at w
    · have z : (raw v % 2^size r v).testBit (size r v)=false := by
        rw [Nat.testBit_mod_two_pow]; simp
      rcases extend a z with l|l
      · exact ⟨_,w _ (List.mem_cons_self ..),l⟩
      · exact ⟨_,w _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),l⟩
    · exact ⟨_,w _ (List.mem_cons_self ..),a⟩

/-- For every configuration with leftmost black cell `lo`, every `q ∈ {1, 2, 5, 10, 31}` and every
age `t ≥ cutoff q`, the cell at depth `q - 1` behind the moving left edge, `lo - t + (q - 1)`, is
black. -/
theorem black (hit : x lo=true) (vac : ∀ i, i<lo → x i=false)
    {q t : Nat} (spec : Special q) (age : cutoff q≤t) :
    evol x t (lo-t+↑(q-1))=true := by
  obtain ⟨p,m,h⟩ := reach hit vac t
  have b := checked _ _ m
  simp only [safe,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at b
  have a := (b.2 q spec).resolve_left (by omega)
  exact (h (q-1) (by omega)).trans a.2

private theorem short_check : (layer 43).all (fun p => (List.range 29).all (fun j =>
    (List.range 5).any (fun i => decide (i≤j ∧ j-i<p.1) && p.2.testBit (j-i))))=true := by
  decide +kernel

/-- For every configuration with leftmost black cell `lo`, every `0 < q ≤ 29` and every age
`t ≥ 43`, some depth `d` with `d < q ≤ d + 5` carries a black cell `lo - t + d`. -/
theorem nearby (hit : x lo=true) (vac : ∀ i, i<lo → x i=false)
    {q t : Nat} (pos : 0<q) (l : q≤29) (age : 43≤t) :
    ∃ d : Nat, d<q ∧ q≤d+5 ∧ evol x t (lo-t+d)=true := by
  obtain ⟨p,m,h⟩ := reach hit vac t
  have s : layer t=layer 43 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le age
    rw [Nat.add_comm]; rfl
  rw [s] at m
  have w := short_check
  simp only [List.all_eq_true,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at w
  obtain ⟨i,u,⟨g,v⟩,b⟩ := w p m (q-1) (by omega)
  exact ⟨q-1-i,by omega,by omega,(h _ v).trans b⟩

/-! ## Repeat bounds by the earlier start -/

/-- Column `a` of `x` and its `orCol` mask. -/
def trace (x : Int → Bool) (a : Int) (t : Nat) := (evol x t a,orCol x a t)

private theorem obstruct {a : Int} {i j d m : Nat}
    (vac : ∀ p, p<lo → x p=false) (inside : lo≤a+i) (l : d<j-i)
    (lit : evol x j (lo-j+d)=true)
    (hc : ∀ s, s≤m → evol x (i+s) a=evol x (j+s) a)
    (hm : ∀ s, s<m → orCol x a (i+s)=orCol x a (j+s)) :
    (m:Int)<a+j-lo-d := by
  apply Int.lt_of_not_ge
  intro h
  let k := (a+j-lo-d).toNat
  have w := (determine x m hc hm k 0 (by unfold k; omega)).1
  rw [show a-↑k=lo-j+d by unfold k; omega,Nat.add_zero,Nat.add_zero,lit,
      evol_eq_false_of_lt vac i _ (by omega)] at w
  contradiction

/-- For every configuration with leftmost black cell `lo` and every column `a ≥ lo - i`, a repeat
of length `M` of `trace x a` from `i` at `j > i` with `j - i ∈ {1, 2, 5, 10, 31}` and
`j ≥ cutoff (j - i)` has `M ≤ a + i - lo + 1`. -/
theorem sharp {a : Int} {i j M : Nat} (hit : x lo=true) (vac : ∀ p, p<lo → x p=false)
    (inside : lo≤a+i) (lt : i<j) (spec : Special (j-i)) (age : cutoff (j-i)≤j)
    (same : Match (trace x a) i j M) : (M:Int)≤a+i-lo+1 := by
  by_cases z : M=0
  · omega
  have h := obstruct (a:=a) (m:=M-1) vac inside (by omega : j-i-1<j-i)
    (black hit vac spec age)
    (fun s l => congrArg Prod.fst (same s (by omega)))
    (fun s l => congrArg Prod.snd (same s (by omega)))
  omega

/-- For every configuration with leftmost black cell `lo` and every column `a ≥ lo - i`, a repeat
of length `M` of `trace x a` from `i` at `j > i` with `j - i ≤ 29` and `j ≥ 43` has
`M ≤ a + i - lo + 5`. -/
theorem short {a : Int} {i j M : Nat} (hit : x lo=true) (vac : ∀ p, p<lo → x p=false)
    (inside : lo≤a+i) (lt : i<j) (small : j-i≤29) (age : 43≤j)
    (same : Match (trace x a) i j M) : (M:Int)≤a+i-lo+5 := by
  by_cases z : M=0
  · omega
  obtain ⟨d,l,r,p⟩ := nearby hit vac (by omega : 0<j-i) small age
  have h := obstruct (a:=a) (m:=M-1) vac inside l p
    (fun s u => congrArg Prod.fst (same s (by omega)))
    (fun s u => congrArg Prod.snd (same s (by omega)))
  omega

/-- For the single-seed trace, a repeat of length `M` from `i` at `j > i` has `M ≤ i + 1` if
`j - i ∈ {1, 2, 5, 10, 31}` and `j ≥ cutoff (j - i)`, and `M ≤ i + 5` if `j - i ≤ 29` and
`j ≥ 43`. -/
theorem genuine {i j M : Nat} (lt : i<j) (same : Match gamma i j M) :
    (Special (j-i) → cutoff (j-i)≤j → M≤i+1) ∧
    (j-i≤29 → 43≤j → M≤i+5) := by
  have vac : ∀ p, p<(0:Int) → seed p=false := by intro p h; simp [seed,show p≠0 by omega]
  constructor
  · intro u v
    have := sharp (M:=M) (a:=0) (x:=seed) (lo:=0) (by decide) vac (by omega) lt u v same
    omega
  · intro u v
    have := short (M:=M) (a:=0) (x:=seed) (lo:=0) (by decide) vac (by omega) lt u v same
    omega

/-- Under a clock, `d` equal mask cycles from cycle `i` at cycle `j > i`, with
`lo ≤ a + (T + P * i)`, `P * (j - i) ∈ {1, 2, 5, 10, 31}` and
`T + P * j ≥ cutoff (P * (j - i))`, satisfy `P * d ≤ a + (T + P * i) - lo`. -/
theorem mask_sharp {a : Int} {T P i j d : Nat} (clock : Clock x a lo T P)
    (inside : lo≤a+↑(T+P*i)) (lt : i<j)
    (spec : Special (P*(j-i))) (age : cutoff (P*(j-i))≤T+P*j)
    (same : Match (mask x a T P) i j d) :
    (↑(P*d):Int)≤a+↑(T+P*i)-lo := by
  have pos := clock.pos
  have l := Nat.mul_lt_mul_of_pos_left lt pos
  have lit := black clock.hit clock.empty spec age
  have sub := Nat.mul_sub P j i
  have aligned (k s : Nat) : evol x (T+P*k+s) a=evol x (T+s) a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,show T+(P*k+P)+s=T+P*k+s+P by omega,clock.repeats _ (by omega),ih]
  have agree (s : Nat) (u : s<P*d) :
      orCol x a (T+P*i+s)=orCol x a (T+P*j+s) := by
    have sd := (Nat.div_lt_iff_lt_mul pos).mpr (show s<d*P by rw [Nat.mul_comm]; exact u)
    have eq := congrFun (same _ sd) ⟨s%P,Nat.mod_lt _ pos⟩
    have time (k : Nat) : T+P*(k+s/P)+s%P=T+P*k+s := by
      rw [Nat.mul_add]
      have := Nat.mod_add_div s P
      omega
    simpa only [mask,time] using eq
  have h := obstruct (m:=P*d) clock.empty inside
    (by omega : P*(j-i)-1<T+P*j-(T+P*i)) lit
    (fun s _ => (aligned i s).trans (aligned j s).symm) agree
  omega

/-- Under a clock with `lo ≤ a + T`, `P ∈ {1, 2, 5, 10, 31}` and `T + P * (i + 1) ≥ cutoff P`,
if the `L` mask cycles from cycle `i` are all equal (`Match (mask x a T P) i (i + 1) (L - 1)`),
then `L ≤ i + (a + T - lo).toNat / P + 1`. -/
theorem constant_run {a : Int} {T P i L : Nat} (clock : Clock x a lo T P)
    (base : lo≤a+↑T) (spec : Special P) (age : cutoff P≤T+P*(i+1))
    (same : Match (mask x a T P) i (i+1) (L-1)) :
    L≤i+(a+T-lo).toNat/P+1 := by
  have h := mask_sharp clock (by omega) (Nat.lt_succ_self i)
    (by simpa using spec) (by simpa using age) same
  have u : L-1-i≤(a+T-lo).toNat/P := by
    apply (Nat.le_div_iff_mul_le clock.pos).mpr
    rw [Nat.mul_comm,Nat.mul_sub]
    omega
  omega

end Ruliology.CellularAutomata.Rule30RepeatRecurrence
