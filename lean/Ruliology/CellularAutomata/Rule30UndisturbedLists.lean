module

public import Ruliology.CellularAutomata.Rule30WhiteDiagonalSearch
public import Ruliology.CellularAutomata.Rule30UndisturbedWords
public import Ruliology.CellularAutomata.Rule30FiniteConfigs

/-!
# Finite lists of words that every column of an undisturbed pattern reads again and again

White diagonals begin again and again on every column of an undisturbed start (`Rule30UndisturbedWords.white_again`), and only few words can stand
beside the beginning of such a diagonal (`Rule30PrescribedDiagonals.words`).

* `again_start`: for every `j`, every column reads a word of the finite list `starts j` (words of `2 j + 1` letters) again and again. The column need not
  repeat.
* `nearly_all`: for every `m ≥ 20` one of the lists is avoided by at least `(2 - 1/m)^N` words of every length `N`.
* `black_after_white`: behind a white diagonal the second next one is all black. For `j = 2` this leaves five of the nine words of the list (`nine`,
  `five`).
* `short_black_run`: so every column has, again and again, a complete black run of at most three cells. Nothing is assumed about the white runs.
* `menu`: a finite search decides whether given sets of run lengths can fit a column; the order of the runs is free.

The single black cell is not an undisturbed start.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30UndisturbedLists

open Rule30Jen (length_le_of_subset)
open Rule30Realization (evol)
open Rule30HealingBound (IsR30Z)
open Rule30UndisturbedStarts (Undisturbed)
open Rule30UndisturbedWords (white_again)
open Rule30FiniteConfigs (no_column_eventually_constant evol_left_edge)
open Rule30PrescribedDiagonals (words words_mem words_length)
open Rule30WhiteDiagonalSearch

/-- The finite list for `j`: the words of `2 j + 1` letters beside which a white left diagonal can start. -/
def starts (j : Nat) : List (List Bool) := words (fun _ => false) j

/-- The `n` letters of column `i` from tick `t` on. -/
def window (x : Int → Bool) (i : Int) (t n : Nat) : List Bool := (List.range n).map fun s => evol x (t+s) i

/-- **Every column of every undisturbed pattern reads, again and again, a word of the finite list `starts j`**, for every `j`. -/
theorem again_start {x : Int → Bool} (u : Undisturbed x) (i : Int) (T j : Nat) : ∃ t, T ≤ t ∧ window x i t (2*j+1) ∈ starts j := by
  obtain ⟨t, ht, white⟩ := white_again u i T
  have hh : IsR30Z fun s q => evol x (t+s) (i+q) := fun s q => by
    show Rule30Jen.rule (evol x (t+s) (i+q-1)) (evol x (t+s) (i+q)) (evol x (t+s) (i+q+1)) = _
    simp only [show i+q-1 = i+(q-1) by omega, show i+q+1 = i+(q+1) by omega]
  have m := words_mem hh (y := fun _ => false) (j := j) fun k _ => by
    show evol x (t+k) (i + -(k:Int)) = false; rw [← Int.sub_eq_add_neg]; exact white k
  refine ⟨t, ht, ?_⟩
  have e : window x i t (2*j+1) = (List.range (2*j+1)).map (Rule30PrescribedDiagonals.col fun s q => evol x (t+s) (i+q)) :=
    List.map_congr_left fun s _ => by show evol x (t+s) i = evol x (t+s) (i+0); rw [Int.add_zero]
  rw [e]; exact m

/-- `00000 00001 00010 00011 00101 00110 01100 01101 01110`. -/
def nineWords : List (List Bool) :=
  [[false,false,false,false,false], [false,false,false,false,true], [false,false,false,true,false], [false,false,false,true,true],
    [false,false,true,false,true], [false,false,true,true,false], [false,true,true,false,false], [false,true,true,false,true],
    [false,true,true,true,false]]

/-- The list for `j = 2` consists of these nine words. -/
theorem nine : ∀ w, w ∈ starts 2 ↔ w ∈ nineWords := by
  have a : ∀ w ∈ starts 2, w ∈ nineWords := by decide +kernel
  have b : ∀ w ∈ nineWords, w ∈ starts 2 := by decide +kernel
  exact fun w => ⟨a w, b w⟩

/-! ### Words without a factor from a list -/

/-- No `n` letters in a row form a word of `F`. -/
def Avoids (F : List (List Bool)) (n : Nat) (w : List Bool) : Prop := ∀ s, s + n ≤ w.length → (w.drop s).take n ∉ F

/-- The words of length `N` that avoid `F`. -/
def free (F : List (List Bool)) (n : Nat) : Nat → List (List Bool)
  | 0 => [[]]
  | N+1 => ((free F n N).flatMap fun v => [false :: v, true :: v]).filter fun w => decide (¬ (n ≤ w.length ∧ w.take n ∈ F))

variable {F : List (List Bool)} {n : Nat}

theorem free_sound (hn : 0 < n) : ∀ N w, w ∈ free F n N ↔ w.length = N ∧ Avoids F n w
  | 0, w => by
    simp only [free, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, fun s hs => by simp at hs; omega⟩
    · rintro ⟨e, _⟩; exact List.length_eq_zero_iff.mp e
  | N+1, w => by
    simp only [free, List.mem_filter, List.mem_flatMap, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨v, hv, m⟩, no⟩
      obtain ⟨l, av⟩ := (free_sound hn N v).mp hv
      have : ∃ b, w = b :: v := by simp at m; rcases m with m | m <;> exact ⟨_, m⟩
      obtain ⟨b, rfl⟩ := this
      refine ⟨by simp [l], fun s hs => ?_⟩
      cases s with
      | zero => intro m; exact no ⟨by omega, m⟩
      | succ s => simp only [List.length_cons] at hs; exact av s (by omega)
    · rintro ⟨l, av⟩
      cases w with
      | nil => cases l
      | cons b v =>
        refine ⟨⟨v, (free_sound hn N v).mpr ⟨by simpa using l, fun s hs => ?_⟩, by cases b <;> simp⟩, fun ⟨h, m⟩ => ?_⟩
        · exact av (s+1) (by simp only [List.length_cons]; omega)
        · exact av 0 (by omega) m

theorem pairs_nodup : ∀ {l : List (List Bool)}, l.Nodup → (l.flatMap fun v => [false :: v, true :: v]).Nodup
  | [], _ => by simp
  | a :: l, h => by
    have h := List.nodup_cons.mp h
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨by simp, pairs_nodup h.2, fun b hb c hc e => ?_⟩
    subst e
    obtain ⟨v, hv, m⟩ := List.mem_flatMap.mp hc
    have : a = v := by simp at hb m; rcases hb with rfl | rfl <;> simp at m <;> exact m
    exact h.1 (this ▸ hv)

theorem pairs_length (l : List (List Bool)) : (l.flatMap fun v => [false :: v, true :: v]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih]; simp; omega

theorem free_nodup : ∀ N, (free F n N).Nodup
  | 0 => by simp [free]
  | N+1 => (pairs_nodup (free_nodup N)).filter _

theorem split_length (p : List Bool → Bool) (l : List (List Bool)) : (l.filter p).length + (l.filter fun w => !p w).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases e : p a <;> simp [e] <;> omega

/-- A new letter in front spoils at most `|F|` words for every shorter word. -/
theorem free_step (hn : 0 < n) (N : Nat) : 2 * (free F n N).length ≤ (free F n (N+1)).length + F.length * (free F n (N+1-n)).length ∧
    (N+1 < n → 2 * (free F n N).length ≤ (free F n (N+1)).length) := by
  let all := (free F n N).flatMap fun v => [false :: v, true :: v]
  let p := fun w : List Bool => decide (¬ (n ≤ w.length ∧ w.take n ∈ F))
  have s : (free F n (N+1)).length + (all.filter fun w => !p w).length = 2 * (free F n N).length := by
    rw [← pairs_length]; exact split_length p all
  have bad : ∀ w ∈ all.filter (fun w => !p w), n ≤ w.length ∧ w.take n ∈ F ∧ w.length = N+1 ∧ w.drop n ∈ free F n (N+1-n) := fun w hw => by
    obtain ⟨m, q⟩ := List.mem_filter.mp hw
    have q : n ≤ w.length ∧ w.take n ∈ F := by simpa [p] using q
    obtain ⟨v, hv, m⟩ := List.mem_flatMap.mp m
    obtain ⟨l, av⟩ := (free_sound hn N v).mp hv
    have : ∃ b, w = b :: v := by simp at m; rcases m with m | m <;> exact ⟨_, m⟩
    obtain ⟨b, rfl⟩ := this
    have len : (b :: v).length = N+1 := by simp [l]
    refine ⟨q.1, q.2, len, (free_sound hn _ _).mpr ⟨by rw [List.length_drop, len], fun r hr => ?_⟩⟩
    rw [List.length_drop, len] at hr
    obtain ⟨n', rfl⟩ : ∃ n', n = n'+1 := ⟨n-1, by omega⟩
    rw [List.drop_drop]
    have := av (n'+r) (by omega)
    rwa [show n'+1+r = (n'+r)+1 by omega, List.drop_succ_cons]
  refine ⟨?_, fun short => ?_⟩
  · have : (all.filter fun w => !p w).length ≤ (F.flatMap fun f => (free F n (N+1-n)).map fun v => f ++ v).length :=
      length_le_of_subset ((pairs_nodup (free_nodup N)).filter _) fun w hw => by
        obtain ⟨_, a, _, b⟩ := bad w hw
        exact List.mem_flatMap.mpr ⟨_, a, List.mem_map.mpr ⟨_, b, List.take_append_drop _ _⟩⟩
    rw [Rule30PrescribedDiagonals.flatMap_length_const (n := (free F n (N+1-n)).length) fun f _ => by rw [List.length_map]] at this
    omega
  · have : all.filter (fun w => !p w) = [] := List.eq_nil_iff_forall_not_mem.mpr fun w hw => by
      obtain ⟨a, _, b, _⟩ := bad w hw; omega
    rw [this] at s; simp at s; omega

/-- If `F` is short, the words that avoid it grow at least like `(2 - 1/m)^N`. -/
theorem free_grows {m : Nat} (hm : 0 < m) (hn : 0 < n) (short : m * F.length * m^(n-1) ≤ (2*m-1)^(n-1)) (N : Nat) :
    (2*m-1) * (free F n N).length ≤ m * (free F n (N+1)).length := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    obtain ⟨a, b⟩ := free_step (F := F) hn N
    by_cases c : N+1 < n
    · have := Nat.mul_le_mul_left m (b c)
      calc (2*m-1) * (free F n N).length ≤ (2*m) * (free F n N).length := Nat.mul_le_mul_right _ (by omega)
        _ = m * (2 * (free F n N).length) := by rw [Nat.mul_comm 2 m, Nat.mul_assoc]
        _ ≤ _ := this
    · have chain : ∀ k, k ≤ N → (2*m-1)^k * (free F n (N-k)).length ≤ m^k * (free F n N).length := fun k => by
        induction k with
        | zero => intro _; simp
        | succ k ihk =>
          intro hk
          have one := ih (N-(k+1)) (by omega)
          rw [show N-(k+1)+1 = N-k by omega] at one
          calc (2*m-1)^(k+1) * (free F n (N-(k+1))).length = (2*m-1)^k * ((2*m-1) * (free F n (N-(k+1))).length) := by rw [Nat.pow_succ,
              Nat.mul_assoc]
            _ ≤ (2*m-1)^k * (m * (free F n (N-k)).length) := Nat.mul_le_mul_left _ one
            _ = m * ((2*m-1)^k * (free F n (N-k)).length) := by rw [Nat.mul_left_comm]
            _ ≤ m * (m^k * (free F n N).length) := Nat.mul_le_mul_left _ (ihk (by omega))
            _ = _ := by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm m]
      have far := chain (n-1) (by omega)
      rw [show N-(n-1) = N+1-n by omega] at far
      have pos : 0 < m^(n-1) := Nat.pow_pos hm
      have loss : m * (F.length * (free F n (N+1-n)).length) ≤ (free F n N).length := by
        refine Nat.le_of_mul_le_mul_left ?_ pos
        calc m^(n-1) * (m * (F.length * (free F n (N+1-n)).length)) = (m * F.length * m^(n-1)) * (free F n (N+1-n)).length := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm]
          _ ≤ (2*m-1)^(n-1) * (free F n (N+1-n)).length := Nat.mul_le_mul_right _ short
          _ ≤ _ := far
      have a' := Nat.mul_le_mul_left m a
      rw [Nat.mul_add] at a'
      have e : (2*m-1) * (free F n N).length + (free F n N).length = m * (2 * (free F n N).length) := by
        obtain ⟨k, hk⟩ : ∃ k, 2*m = k+1 := ⟨2*m-1, by omega⟩
        rw [← Nat.mul_assoc, Nat.mul_comm m 2, hk, Nat.add_sub_cancel, Nat.succ_mul]
      omega

theorem free_many {m : Nat} (hm : 0 < m) (hn : 0 < n) (short : m * F.length * m^(n-1) ≤ (2*m-1)^(n-1)) : ∀ N, (2*m-1)^N ≤ m^N * (free F n N).length
  | 0 => by simp [free]
  | N+1 => by
    have ih := free_many hm hn short N
    have g := free_grows hm hn short N
    calc (2*m-1)^(N+1) = (2*m-1) * (2*m-1)^N := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ (2*m-1) * (m^N * (free F n N).length) := Nat.mul_le_mul_left _ ih
      _ = m^N * ((2*m-1) * (free F n N).length) := by rw [Nat.mul_left_comm]
      _ ≤ m^N * (m * (free F n (N+1)).length) := Nat.mul_le_mul_left _ g
      _ = _ := by rw [Nat.pow_succ, Nat.mul_assoc]

set_option exponentiation.threshold 2000 in
theorem doubling : 2 * 37600^64 ≤ 38025^64 := by decide +kernel

/-- **One finite list is enough for almost the full growth.** For every `m ≥ 20` there is a `j` such that at least `(2 - 1/m)^N` words of every length `N`
avoid the list `starts j`, a list that no column of an undisturbed pattern avoids from any tick on (`again_start`). -/
theorem nearly_all {m : Nat} (hm : 20 ≤ m) : ∃ j, ∀ N, (2*m-1)^N ≤ m^N * (free (starts j) (2*j+1) N).length := by
  refine ⟨64*(m+1), free_many (by omega) (by omega) ?_⟩
  generalize hj : 64*(m+1) = j
  have few := words_length (fun _ => false) j
  have big : 50 * m * 37600^j ≤ 27 * 38025^j := by
    have d : 2^(m+1) * 37600^j ≤ 38025^j := by
      rw [← hj, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]; exact Nat.pow_le_pow_left doubling _
    have e : 50 * m ≤ 27 * 2^(m+1) := by have := Nat.lt_two_pow_self (n := m); rw [Nat.pow_succ]; omega
    calc 50 * m * 37600^j ≤ 27 * 2^(m+1) * 37600^j := Nat.mul_le_mul_right _ e
      _ = 27 * (2^(m+1) * 37600^j) := Nat.mul_assoc _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ d
  have square : 1521 * m^2 ≤ 400 * (2*m-1)^2 := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k+20 := ⟨m-20, by omega⟩
    rw [show 2*(k+20)-1 = 2*k+39 by omega]
    have q : 2*k*(2*k) = 4*(k*k) := by rw [Nat.mul_mul_mul_comm]
    simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, q]
    generalize k*k = z
    omega
  have square' := Nat.pow_le_pow_left square j
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at square'
  rw [show 2*j+1-1 = 2*j by omega]
  have pos : 0 < 27 * 25^j * 400^j := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  refine Nat.le_of_mul_le_mul_left ?_ pos
  calc 27 * 25^j * 400^j * (m * (starts j).length * m^(2*j)) = (25^j * (27 * (starts j).length)) * (m * 400^j * m^(2*j)) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ (50 * 94^j) * (m * 400^j * m^(2*j)) := Nat.mul_le_mul_right _ few
    _ = 50 * m * (94^j * 400^j) * m^(2*j) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ = 50 * m * 37600^j * m^(2*j) := by rw [← Nat.mul_pow]
    _ ≤ 27 * 38025^j * m^(2*j) := Nat.mul_le_mul_right _ big
    _ = 27 * 25^j * (1521^j * m^(2*j)) := by rw [show 38025 = 25 * 1521 from rfl, Nat.mul_pow]; simp only [Nat.mul_assoc]
    _ ≤ 27 * 25^j * (400^j * (2*m-1)^(2*j)) := Nat.mul_le_mul_left _ square'
    _ = _ := by simp only [Nat.mul_assoc]
/-! ### Behind a white diagonal -/

/-- Cell of left diagonal `d` (integer number) at tick `s`. -/
def diag (x : Int → Bool) (d : Int) (s : Nat) : Bool := evol x s (d - s)

theorem diag_step (x : Int → Bool) (d : Int) (s : Nat) : diag x (d+2) (s+1) = xor (diag x d s) (diag x (d+1) s || diag x (d+2) s) := by
  show Rule30Jen.rule _ _ _ = _
  unfold diag
  rw [show d+2-((s+1:Nat):Int)-1 = d - s by omega, show d+2-((s+1:Nat):Int) = d+1-s by omega, show d+1-(s:Int)+1 = d+2-s by omega]
  rfl

/-- The left edge is black at every tick. -/
theorem edge {x : Int → Bool} (u : Undisturbed x) (s : Nat) : diag x 0 s = true := evol_left_edge u.edge u.white s

/-- **If a left diagonal is white from tick `t` on, the second next one is black from tick `t` on.** -/
theorem black_after_white {x : Int → Bool} (u : Undisturbed x) {d t : Nat} (white : ∀ s, t ≤ s → diag x d s = false) : ∀ s, t ≤ s → diag x (d+2)
    s = true := by
  have st : ∀ s, t ≤ s → diag x (d+2) (s+1) = (diag x (d+1) s || diag x (d+2) s) := fun s h => by rw [diag_step, white s h, Bool.false_xor]
  have up : ∀ s, t ≤ s → diag x (d+2) s = true → ∀ n, diag x (d+2) (s+n) = true := by
    intro s h b n; induction n with
    | zero => exact b
    | succ n ih => rw [← Nat.add_assoc, st _ (by omega), ih, Bool.or_true]
  obtain ⟨L, pos, per⟩ := u.periodic (d+2)
  have per1 : ∀ s, diag x (d+2) (s+L) = diag x (d+2) s := fun s => per s
  have perm : ∀ m s, diag x (d+2) (s+m*L) = diag x (d+2) s := by
    intro m s; induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, per1, ih]
  -- one white cell makes everything white
  intro s hs
  refine Classical.byContradiction fun nb => ?_
  have w2 : ∀ r, t ≤ r → diag x (d+2) r = false := by
    intro r hr
    refine Classical.byContradiction fun b => nb ?_
    have b : diag x (d+2) r = true := by simpa using b
    have h1 : r ≤ s + r*L := by have := Nat.le_mul_of_pos_right r pos; omega
    have := up r hr b (s + r*L - r)
    rwa [show r + (s + r*L - r) = s + r*L by omega, perm] at this
  have w1 : ∀ r, t ≤ r → diag x (d+1) r = false := by
    intro r hr; have := st r hr; rw [w2 _ (by omega), w2 r hr, Bool.or_false] at this; exact this.symm
  have back : ∀ j : Nat, (∀ r, t ≤ r → diag x ((d:Int)-j) r = false) ∧ ∀ r, t ≤ r → diag x ((d:Int)-j+1) r = false := by
    intro j; induction j with
    | zero => exact ⟨fun r hr => by simpa using white r hr, fun r hr => by simpa using w1 r hr⟩
    | succ j ih =>
      have e : (d:Int) - ((j+1:Nat):Int) + 1 = (d:Int) - j := by omega
      refine ⟨fun r hr => ?_, fun r hr => by rw [e]; exact ih.1 r hr⟩
      have := diag_step x ((d:Int) - ((j+1:Nat):Int)) r
      rw [show (d:Int) - ((j+1:Nat):Int) + 2 = (d:Int) - j + 1 by omega, e, ih.2 _ (by omega), ih.1 r hr, ih.2 r hr] at this
      simpa using this.symm
  have := (back d).1 t (Nat.le_refl t)
  rw [Int.sub_self, edge u] at this; exact absurd this (by decide)

/-- `00101 00110 01100 01101 01110`. -/
def fiveWords : List (List Bool) :=
  [[false,false,true,false,true], [false,false,true,true,false], [false,true,true,false,false], [false,true,true,false,true],
      [false,true,true,true,false]]

/-- **Every column of every undisturbed pattern reads one of five words again and again**, at the beginning of a white diagonal. -/
theorem five {x : Int → Bool} (u : Undisturbed x) (i : Int) (T : Nat) :
    ∃ t, T ≤ t ∧ (∀ k : Nat, evol x (t+k) (i-(k:Int)) = false) ∧ window x i t 5 ∈ fiveWords := by
  obtain ⟨t, ht, white⟩ := white_again u i (T + i.natAbs)
  refine ⟨t, by omega, white, ?_⟩
  obtain ⟨d, hd⟩ : ∃ d : Nat, (d:Int) = t + i := ⟨((t:Int)+i).toNat, by omega⟩
  have wd : ∀ s, t ≤ s → diag x d s = false := fun s hs => by
    have := white (s-t); rwa [show t+(s-t) = s by omega, show i - ((s-t:Nat):Int) = d - s by omega] at this
  have b := black_after_white u wd (t+2) (by omega)
  have b' : evol x (t+2) i = true := by unfold diag at b; rwa [show (d:Int)+2-((t+2:Nat):Int) = i by omega] at b
  have hh : IsR30Z fun s q => evol x (t+s) (i+q) := fun s q => by
    show Rule30Jen.rule (evol x (t+s) (i+q-1)) (evol x (t+s) (i+q)) (evol x (t+s) (i+q+1)) = _
    simp only [show i+q-1 = i+(q-1) by omega, show i+q+1 = i+(q+1) by omega]
  have m := words_mem hh (y := fun _ => false) (j := 2) fun k _ => by
    show evol x (t+k) (i + -(k:Int)) = false; rw [← Int.sub_eq_add_neg]; exact white k
  have e : window x i t 5 = (List.range 5).map (Rule30PrescribedDiagonals.col fun s q => evol x (t+s) (i+q)) :=
    List.map_congr_left fun s _ => by show evol x (t+s) i = evol x (t+s) (i+0); rw [Int.add_zero]
  have m9 : window x i t 5 ∈ nineWords := by rw [e]; exact (nine _).mp m
  have third : (window x i t 5)[2]? = some true := by simp [window, b']
  revert m9 third; generalize window x i t 5 = w; intro m9 third
  have : ∀ w ∈ nineWords, w[2]? = some true → w ∈ fiveWords := by decide
  exact this w m9 third
/-- **Every column of every undisturbed pattern has, again and again, a complete black run of at most three cells.** Nothing is assumed about the white runs. -/
theorem short_black_run {x : Int → Bool} (u : Undisturbed x) (i : Int) (T : Nat) :
    ∃ s, T ≤ s ∧ ∃ n, 0 < n ∧ n ≤ 3 ∧ evol x s i = false ∧ (∀ k, k < n → evol x (s+1+k) i = true) ∧ evol x (s+1+n) i = false := by
  obtain ⟨t, ht, -, m⟩ := five u i T
  simp only [window, fiveWords, List.range, List.range.loop, List.map, List.mem_cons, List.not_mem_nil, or_false, List.cons.injEq, and_true,
      Nat.add_zero] at m
  rcases m with ⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩
  · exact ⟨t+1, by omega, 1, by omega, by omega, b, fun | 0, _ => c, d⟩
  · exact ⟨t+1, by omega, 2, by omega, by omega, b, fun | 0, _ => c | 1, _ => d, e⟩
  · exact ⟨t, ht, 2, by omega, by omega, a, fun | 0, _ => b | 1, _ => c, d⟩
  · exact ⟨t, ht, 2, by omega, by omega, a, fun | 0, _ => b | 1, _ => c, d⟩
  · exact ⟨t, ht, 3, by omega, by omega, a, fun | 0, _ => b | 1, _ => c | 2, _ => d, e⟩

/-- So no column has only black runs of four or more cells from some tick on, whatever the white runs are. -/
theorem no_long_black_runs {x : Int → Bool} (u : Undisturbed x) (i : Int) (T : Nat) :
    ¬ ∀ s n, T ≤ s → 0 < n → evol x s i = false → (∀ k, k < n → evol x (s+1+k) i = true) → evol x (s+1+n) i = false → 4 ≤ n := by
  intro h; obtain ⟨s, hs, n, pos, le, a, b, c⟩ := short_black_run u i T
  have := h s n hs pos a b c; omega

/-! ### Run lengths -/

/-- From tick `T` on every complete run of `c` has an allowed length: bit `n` of `A` for `n` white cells, of `B` for `n` black cells. -/
def Runs (c : Nat → Bool) (T A B : Nat) : Prop :=
  ∀ s n b, T ≤ s → 0 < n → c s = !b → (∀ i, i < n → c (s+1+i) = b) → c (s+1+n) = !b → bit (if b then B else A) (cap n) = 1

/-- The length up to tick `k` of the run there, counted from tick `0`. -/
def len (c : Nat → Bool) : Nat → Nat
  | 0 => 1
  | k+1 => if c (k+1) = c k then len c k + 1 else 1

theorem len_run {c : Nat → Bool} {k₀ : Nat} (turned : c k₀ ≠ c 0) : ∀ k, k₀ ≤ k →
    0 < len c k ∧ len c k ≤ k ∧ (c (k - len c k) = !c k) ∧ ∀ i, i < len c k → c (k - i) = c k := by
  have weak : ∀ k, (len c k = k+1 ∧ c k = c 0) ∨
      (0 < len c k ∧ len c k ≤ k ∧ (c (k - len c k) = !c k) ∧ ∀ i, i < len c k → c (k - i) = c k) := fun k => by
    induction k with
    | zero => exact Or.inl ⟨rfl, rfl⟩
    | succ k ih =>
      by_cases e : c (k+1) = c k
      · have l : len c (k+1) = len c k + 1 := by simp only [len, e, ite_true]
        rcases ih with ⟨a, b⟩ | ⟨a, b, d, f⟩
        · exact Or.inl ⟨by omega, e.trans b⟩
        · refine Or.inr ⟨by omega, by omega, ?_, fun i hi => ?_⟩
          · rw [l, show k+1-(len c k+1) = k - len c k by omega, d, e]
          · cases i with
            | zero => rfl
            | succ i => rw [show k+1-(i+1) = k-i by omega, f i (by omega), e]
      · have l : len c (k+1) = 1 := by simp only [len, e, ite_false]
        refine Or.inr ⟨by omega, by omega, ?_, fun i hi => ?_⟩
        · rw [l]; show c k = _; revert e; cases c (k+1) <;> cases c k <;> simp
        · rw [l] at hi; rw [show i = 0 by omega]; rfl
  intro k hk
  rcases weak k with ⟨a, _⟩ | w
  · have fresh : ∀ k, len c k ≤ k+1 ∧ (len c k = k+1 → ∀ j, j ≤ k → c j = c 0) := fun k => by
      induction k with
      | zero => exact ⟨Nat.le_refl _, fun _ j hj => by rw [show j = 0 by omega]⟩
      | succ k ih =>
        by_cases e : c (k+1) = c k
        · have l : len c (k+1) = len c k + 1 := by simp only [len, e, ite_true]
          refine ⟨by omega, fun g j hj => ?_⟩
          by_cases last : j = k+1
          · rw [last, e]; exact ih.2 (by omega) k (Nat.le_refl _)
          · exact ih.2 (by omega) j (by omega)
        · have l : len c (k+1) = 1 := by simp only [len, e, ite_false]
          exact ⟨by omega, fun g => by omega⟩
    exact absurd ((fresh k).2 a k₀ hk) turned
  · exact w

/-- **A closed menu of run lengths never fits a column of an undisturbed pattern**, in whatever order the runs come; the column need not repeat. -/
theorem menu {A B : Nat} (closed : Closed A B) {x : Int → Bool} (u : Undisturbed x) (i : Int) (T : Nat) :
    ¬ Runs (fun t => evol x t i) T A B := fun runs => by
  have black : ∀ s, ∃ t, s ≤ t ∧ evol x t i = true := fun s => Classical.byContradiction fun no =>
    no_column_eventually_constant u.edge u.white i ⟨s, false, fun t ht => by
      cases e : evol x t i
      · rfl
      · exact absurd ⟨t, ht, e⟩ no⟩
  have whiteA : ∀ s, ∃ t, s ≤ t ∧ evol x t i = false := fun s => by
    obtain ⟨t, ht, w⟩ := white_again u i s; exact ⟨t, ht, by have := w 0; simpa using this⟩
  have both : ∀ (b : Bool) s, ∃ t, s ≤ t ∧ evol x t i = !b := fun b => by cases b; exact black; exact whiteA
  obtain ⟨t₁, h₁, w₁⟩ := whiteA T
  obtain ⟨t₂, h₂, b₂⟩ := black t₁
  obtain ⟨t₃, h₃, w₃⟩ := white_again u i t₂
  generalize hc : (fun k => evol x (t₁+k) i) = c
  have ce : ∀ k, evol x (t₁+k) i = c k := fun k => by rw [← hc]
  have turned : c (t₂-t₁) ≠ c 0 := by
    rw [← ce, ← ce, show t₁+(t₂-t₁) = t₂ by omega, b₂, Nat.add_zero, w₁]; decide
  have run := len_run turned
  have shift : ∀ s q, evol x (t₃+s) (i+q-1) = evol x (t₃+s) (i+(q-1)) ∧ evol x (t₃+s) (i+q+1) = evol x (t₃+s) (i+(q+1)) := fun s q => by
    constructor <;> congr 1 <;> omega
  let h : Nat → Int → Bool := fun s q => evol x (t₃+s) (i+q)
  have h0 : ∀ s, h s 0 = c (t₃-t₁+s) := fun s => by
    show evol x (t₃+s) (i+0) = _; rw [Int.add_zero, ← ce]; congr 1; omega
  have legal : Legal h A B (fun s => len c (t₃-t₁+s)) := by
    refine ⟨fun s e => ?_, fun s e => ?_⟩
    · rw [h0, h0, ← Nat.add_assoc] at e
      obtain ⟨p1, p2, p3, p4⟩ := run (t₃-t₁+s) (by omega)
      have l : len c (t₃-t₁+s+1) = len c (t₃-t₁+s) + 1 := by simp only [len, e, ite_true]
      refine ⟨l, ?_⟩
      rw [h0]
      generalize t₃-t₁+s = k at *
      -- the end of the run
      have ends : ∃ m, c (k+1+m) = !c k := by
        obtain ⟨m, hm, e⟩ := both (c k) (t₁+(k+1))
        exact ⟨m-(t₁+(k+1)), by rw [← ce, show t₁+(k+1+(m-(t₁+(k+1)))) = m by omega, e]⟩
      obtain ⟨m, hm, least⟩ : ∃ m, c (k+1+m) = (!c k) ∧ ∀ j, j < m → c (k+1+j) = c k := by
        obtain ⟨m, hm⟩ := ends
        induction m using Nat.strongRecOn with
        | ind m ih =>
          by_cases any : ∃ j, j < m ∧ c (k+1+j) = !c k
          · obtain ⟨j, hj, e⟩ := any; exact ih j hj e
          · refine ⟨m, hm, fun j hj => ?_⟩
            by_cases z : c (k+1+j) = c k
            · exact z
            · exact absurd ⟨j, hj, by revert z; cases c (k+1+j) <;> cases c k <;> simp⟩ any
      have pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with z | z
        · rw [z, Nat.add_zero, e] at hm; cases q : c k <;> rw [q] at hm <;> cases hm
        · exact z
      have fits := runs (t₁+(k-len c k)) (len c k+m) (c k) (by omega) (by omega) (by show evol x _ i = _; rw [ce, p3])
        (fun j hj => by
          show evol x _ i = _
          rw [show t₁+(k-len c k)+1+j = t₁+(k-len c k+1+j) by omega, ce]
          by_cases q : j < len c k
          · have := p4 (len c k-1-j) (by omega)
            rw [show k-(len c k-1-j) = k-len c k+1+j by omega] at this; exact this
          · have := least (j-len c k) (by omega)
            rw [show k+1+(j-len c k) = k-len c k+1+j by omega] at this; exact this)
        (by show evol x _ i = _; rw [show t₁+(k-len c k)+1+(len c k+m) = t₁+(k+1+m) by omega, ce, hm])
      rw [bit_eq] at fits
      intro z
      have a : cap (len c k+1) ≤ cap (len c k+m) := by simp only [cap_eq]; omega
      have o := Nat.testBit_shiftRight (i := cap (len c k+1)) (j := cap (len c k+m) - cap (len c k+1)) (if c k then B else A)
      rw [z, show cap (len c k+1) + (cap (len c k+m) - cap (len c k+1)) = cap (len c k+m) by omega] at o
      rw [← o] at fits; simp at fits
    · rw [h0, h0, ← Nat.add_assoc] at e
      obtain ⟨p1, p2, p3, p4⟩ := run (t₃-t₁+s) (by omega)
      have l : len c (t₃-t₁+s+1) = 1 := by simp only [len, e, ite_false]
      refine ⟨l, ?_⟩
      rw [h0]
      generalize t₃-t₁+s = k at *
      exact runs (t₁+(k-len c k)) (len c k) (c k) (by omega) p1 (by show evol x _ i = _; rw [ce, p3])
        (fun j hj => by
          show evol x _ i = _
          have := p4 (len c k-1-j) (by omega)
          rw [show k-(len c k-1-j) = k-len c k+1+j by omega] at this
          rw [show t₁+(k-len c k)+1+j = t₁+(k-len c k+1+j) by omega, ce, this])
        (by show evol x _ i = _
            rw [show t₁+(k-len c k)+1+len c k = t₁+(k+1) by omega, ce]
            revert e; cases c (k+1) <;> cases c k <;> simp)
  have white : ∀ k : Nat, h k (-(k:Int)) = false := fun k => by
    show evol x (t₃+k) (i + -(k:Int)) = false; rw [← Int.sub_eq_add_neg]; exact w₃ k
  have hh : IsR30Z h := fun s q => by
    show Rule30Jen.rule (evol x (t₃+s) (i+q-1)) (evol x (t₃+s) (i+q)) (evol x (t₃+s) (i+q+1)) = _
    rw [(shift s q).1, (shift s q).2]
  have z0 := white 0
  obtain ⟨p1, _, _, _⟩ := run (t₃-t₁) (by omega)
  have room : A >>> cap (len c (t₃-t₁)) ≠ 0 := by
    intro z
    by_cases e : h 1 0 = h 0 0
    · have := (legal.same 0 e).2
      rw [show h 0 0 = false from z0] at this
      replace this : A >>> cap (len c (t₃-t₁) + 1) ≠ 0 := this
      apply this
      have a : cap (len c (t₃-t₁)) ≤ cap (len c (t₃-t₁)+1) := by simp only [cap_eq]; omega
      rw [← Nat.sub_add_cancel a, Nat.add_comm, Nat.shiftRight_add, z, Nat.zero_shiftRight]
    · have := (legal.turn 0 e).2
      rw [show h 0 0 = false from z0] at this
      replace this : bit A (cap (len c (t₃-t₁))) = 1 := this
      unfold bit at this
      rw [show Nat.shiftRight A (cap (len c (t₃-t₁))) = 0 from z] at this; cases this
  have small : cap (len c (t₃-t₁)) < 32 := by rw [cap_eq]; omega
  have pos : 0 < cap (len c (t₃-t₁)) := by rw [cap_eq]; omega
  have start0 := start h 0 z0
  exact deadM_sound hh white legal 240 0 0 0 0 0 (by omega) ⟨start0.now, start0.old, fun i hi => absurd hi (Nat.not_lt_zero _), start0.near,
      start0.rest⟩
    (closed _ small pos room)

end Ruliology.CellularAutomata.Rule30UndisturbedLists
