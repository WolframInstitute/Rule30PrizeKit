module

public import Ruliology.CellularAutomata.Rule30FastImage
public import Ruliology.CellularAutomata.Rule30FiniteStrips
public import Ruliology.CellularAutomata.Rule30Prize
public meta import Lean.Elab.Term
public import Lean.Elab.Term

/-!
# Black runs shorter than nine: one long run is enough

A block `(r, q)` is `r` black ticks and then `q` white ticks.  `Rule30FiniteBlackRuns` and
`Rule30NineBlackWall` treat columns whose black runs all have at least nine cells: nine black ticks fix the
neighbor whatever the right half is.  Here shorter runs are allowed, in any order and number
(`column_not_periodic`, `word_not_repeated`, `center_not_repeated`; `Good` lists all classes but the last):
* black runs of at least 8, white runs of 2 or 4, one black run of at least 16;
* black runs of 6 or at least 8, white runs of 2, one black run of at least 16;
* black runs of 5 or at least 7, white runs of 3, one black run of at least 30;
* black runs of at least 7, white runs of 4, one black run of at least 16;
* white runs of 2 or 4 after at least 8 black ticks, of 3 after at least 15, of 6, 8, 10 or 12 after at least
  29, one black run of at least 38;
* white runs of 4 after at least 7 black ticks, of 2 after at least 12, of 3 after at least 14, of 6, 8 or 10
  after at least 28, one black run of at least 38;
* black runs of 8 or at least 10, white runs of 2, and no long run is needed;
* blocks `(8, 2)` and blocks with at least 36 black and any number of white ticks
  (`eight_pairs_between_long`); no long run is needed here either.
Where a long run is needed, it is needed once; it may come before the column repeats anything.

**Reason.**  If the three nearest cells read black, white, white when a black run starts, then one tick later
the nearest two read white, black, and this pair does not change while the column stays black.  So the neighbor
is white at the first white tick after the run and black at the next ones, whatever the length of the run.
The frozen black cell is a black wall for the cells behind it, and after seven ticks beside a black wall the
nearest three cells read `000`, `010`, `011` or `100` (`1` = black).  From each of these, two or four white
ticks lead back to black, white, white.  So these three cells are a *trap*: from the first time on the neighbor
is a function of the column, hence periodic, and masked Jen forbids it.  Sixteen black ticks (nine for the
frozen pair, seven for the cells behind it) lead every right half into the trap.

The other classes with a long run have larger traps, of strips of 8 to 14 cells.

Without a long run a right half may stay outside the trap for ever.  If the black runs have 8 or at least 10
cells and the white runs 2, its neighbor is then black just after every run of eight, for otherwise it is
trapped one block later; so again the neighbor is a function of the column (`Made.second_law`).

**Relation to earlier work.**  Long runs followed by tails beside which the neighbor is known are the subject of
`Rule30LongRunTails`, and `Rule30ChainWords` has the words `1^17 00 (1^8 00)^N`.  Traps after an entry word are
also used in `Rule30TrapMixtures`, for 148 blocks with no run longer than five and for repeated patterns between
long black runs.  New here are the classes.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30OneLongRun
open Rule30Jen Rule30Realization Rule30FastImage Rule30FiniteStrips Rule30FiniteMaskedJen
open Rule30StripCertificates (fullSet)

/-! ## Words made of blocks -/

/-- `r` black ticks, then `q` white ticks. -/
def word (b : Nat × Nat) : List Bool := List.replicate b.1 true ++ List.replicate b.2 false

def words (bs : List (Nat × Nat)) : List Bool := (bs.map word).flatten

theorem word_length (b : Nat × Nat) : (word b).length = b.1 + b.2 := by simp [word]

theorem words_append (a b : List (Nat × Nat)) : words (a ++ b) = words a ++ words b := by
  simp [words]

theorem words_cons (b : Nat × Nat) (a : List (Nat × Nat)) : words (b :: a) = word b ++ words a := by
  simp [words]

/-- From tick `t` on column `i` reads `u`. -/
def Reads (x : Int → Bool) (i : Int) (t : Nat) (u : List Bool) : Prop :=
  ∀ s, s < u.length → evol x (t + s) i = u.getD s false

variable {x : Int → Bool} {i : Int}

theorem Reads.left {t : Nat} {u v : List Bool} (h : Reads x i t (u ++ v)) : Reads x i t u := by
  intro s hs
  rw [h s (by rw [List.length_append]; omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hs]

theorem Reads.right {t : Nat} {u v : List Bool} (h : Reads x i t (u ++ v)) :
    Reads x i (t + u.length) v := by
  intro s hs
  rw [Nat.add_assoc, h (u.length + s) (by rw [List.length_append]; omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right u.length s)]

theorem Reads.black {t : Nat} {b : Nat × Nat} (h : Reads x i t (word b)) {s : Nat} (hs : s < b.1) :
    evol x (t + s) i = true := by
  have := h.left s (by simpa using hs)
  rw [this]; simp [List.getD_eq_getElem?_getD, hs]

theorem Reads.white {t : Nat} {b : Nat × Nat} (h : Reads x i t (word b)) {s : Nat} (hs : s < b.2) :
    evol x (t + b.1 + s) i = false := by
  have h2 : Reads x i (t + b.1) (List.replicate b.2 false) := by
    have := Reads.right h
    simpa using this
  rw [h2 s (by simpa using hs)]; simp [List.getD_eq_getElem?_getD, hs]

/-! ## Columns made of blocks -/

/-- From tick `T 0` on column `i` is made of the blocks `b 0, b 1, ...`; block `n` starts at tick `T n`. -/
structure Made (x : Int → Bool) (i : Int) (T : Nat → Nat) (b : Nat → Nat × Nat) : Prop where
  pos : ∀ n, 0 < (b n).1
  next : ∀ n, T (n + 1) = T n + (word (b n)).length
  reads : ∀ n, Reads x i (T n) (word (b n))

theorem Made.locate {T : Nat → Nat} {b : Nat → Nat × Nat} (h : Made x i T b) (m : Nat) :
    ∀ d, ∃ n s, m ≤ n ∧ s < (word (b n)).length ∧ T m + d = T n + s
  | 0 => ⟨m, 0, Nat.le_refl m, by have := h.pos m; rw [word_length]; omega, rfl⟩
  | d + 1 => by
    obtain ⟨n, s, hn, hs, e⟩ := h.locate m d
    by_cases l : s + 1 < (word (b n)).length
    · exact ⟨n, s + 1, hn, l, by omega⟩
    · exact ⟨n + 1, 0, by omega, by have := h.pos (n + 1); rw [word_length]; omega, by rw [h.next]; omega⟩

/-- A repeated list of blocks makes such a column. -/
theorem made_of_word {bs : List (Nat × Nat)} (ne : bs ≠ []) (pos : ∀ b ∈ bs, 0 < b.1)
    (hw : EventuallyWord x i (words bs)) :
    ∃ T b, Made x i T b ∧ (∀ n, b n ∈ bs) ∧ ∀ c ∈ bs, ∃ n, b n = c := by
  obtain ⟨T, hT⟩ := hw
  have L : 0 < bs.length := List.length_pos_iff.2 ne
  have split : ∀ k (h : k < bs.length),
      words bs = words (bs.take k) ++ (word bs[k] ++ words (bs.drop (k + 1))) := fun k h => by
    rw [← words_cons, ← words_append, List.getElem_cons_drop, List.take_append_drop]
  have off : ∀ k (h : k < bs.length),
      (words (bs.take (k + 1))).length = (words (bs.take k)).length + (word bs[k]).length := fun k h => by
    rw [List.take_succ_eq_append_getElem h, words_append, List.length_append]; simp [words]
  have P : 0 < (words bs).length := by
    have := pos _ (List.getElem_mem L)
    rw [split 0 L, List.length_append, List.length_append, word_length]; omega
  have per : ∀ n, Reads x i (T + n * (words bs).length) (words bs) := by
    intro n s hs
    rw [hT _ (by omega), show T + n * (words bs).length + s - T = s + n * (words bs).length by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  refine ⟨fun n => T + n / bs.length * (words bs).length + (words (bs.take (n % bs.length))).length,
    fun n => bs[n % bs.length]'(Nat.mod_lt _ L),
    ⟨fun n => pos _ (List.getElem_mem _), fun n => ?_, fun n => ?_⟩, fun n => List.getElem_mem _, fun c hc => ?_⟩
  · have h := Nat.mod_lt n L
    have e := Nat.div_add_mod n bs.length
    by_cases l : n % bs.length + 1 < bs.length
    · have a : (n + 1) / bs.length = n / bs.length ∧ (n + 1) % bs.length = n % bs.length + 1 :=
        (Nat.div_mod_unique L).2 ⟨by omega, l⟩
      show T + (n + 1) / bs.length * _ + (words (bs.take ((n + 1) % bs.length))).length = _
      rw [a.1, a.2, off _ h]; omega
    · have a : (n + 1) / bs.length = n / bs.length + 1 ∧ (n + 1) % bs.length = 0 :=
        (Nat.div_mod_unique L).2 ⟨by rw [Nat.mul_succ]; omega, L⟩
      have o := off _ h
      rw [show n % bs.length + 1 = bs.length by omega, List.take_length] at o
      show T + (n + 1) / bs.length * _ + (words (bs.take ((n + 1) % bs.length))).length = _
      rw [a.1, a.2, Nat.succ_mul, List.take_zero]
      show T + (_ + _) + 0 = _
      omega
  · have r : Reads x i (T + n / bs.length * (words bs).length) (words (bs.take (n % bs.length)) ++
        (word (bs[n % bs.length]'(Nat.mod_lt _ L)) ++ words (bs.drop (n % bs.length + 1)))) := by
      rw [← split _ (Nat.mod_lt n L)]; exact per _
    exact r.right.left
  · obtain ⟨k, hk, e⟩ := List.getElem_of_mem hc
    exact ⟨k, by simp [Nat.mod_eq_of_lt hk, e]⟩

/-- What holds for every column made of the blocks of a list holds for the repeated list. -/
theorem not_word {bs : List (Nat × Nat)} (ne : bs ≠ []) (pos : ∀ b ∈ bs, 0 < b.1)
    (key : ∀ T b, Made x i T b → (∀ n, b n ∈ bs) → (∀ c ∈ bs, ∃ n, b n = c) →
      ¬ EventuallyPeriodic fun t => evol x t i) : ¬ EventuallyWord x i (words bs) := by
  intro hw
  obtain ⟨T, b, m, h₁, h₂⟩ := made_of_word ne pos hw
  obtain ⟨T, hT⟩ := hw
  have P : 0 < (words bs).length := by
    obtain ⟨c, cs, e⟩ := List.exists_cons_of_ne_nil ne
    have := pos c (by simp [e])
    rw [e, words_cons, List.length_append, word_length]; omega
  refine key _ _ m h₁ h₂ ⟨T, _, P, fun t ht => ?_⟩
  show evol x (t + (words bs).length) i = evol x t i
  rw [hT t ht, hT (t + (words bs).length) (by omega),
    show t + (words bs).length - T = (t - T) + (words bs).length by omega, Nat.add_mod_right]

/-! ## The neighbor as a function of the column -/

/-- If from some tick on the masked column is a function of the last `k + 1` letters, the column is not
eventually periodic. -/
theorem memory {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) {T k : Nat}
    (F : (Nat → Bool) → Bool) (h : ∀ t, T ≤ t → orCol x i (t + k) = F fun j => evol x (t + j) i) :
    ¬ EventuallyPeriodic fun t => evol x t i := by
  intro hc
  refine orCol_not_eventuallyPeriodic hlo hzero i hc ?_
  obtain ⟨T', P, hP, per⟩ := hc
  have per' : ∀ t, T' ≤ t → evol x (t + P) i = evol x t i := per
  refine ⟨T + T' + k, P, hP, fun t ht => ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u, t = u + k := ⟨t - k, by omega⟩
  show orCol x i (u + k + P) = orCol x i (u + k)
  rw [show u + k + P = (u + P) + k by omega, h (u + P) (by omega), h u (by omega)]
  congr 1
  funext j
  rw [show u + P + j = (u + j) + P by omega, per' _ (by omega)]

/-- **First law.** From block `m` on the neighbor is white at the first white tick after each black run
and black at the other white ticks.  Then it is a function of the last two letters. -/
theorem Made.first_law {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
    {T : Nat → Nat} {b : Nat → Nat × Nat} (h : Made x i T b) {m : Nat}
    (p : ∀ n, m ≤ n → ∀ s, s < (word (b n)).length → orCol x i (T n + s) = decide (s ≠ (b n).1)) :
    ¬ EventuallyPeriodic fun t => evol x t i := by
  refine memory hlo hzero (T := T m) (k := 1) (fun w => w 1 || !w 0) fun t ht => ?_
  obtain ⟨n, s, hn, hs, e⟩ := h.locate m (t + 1 - T m)
  have e' : t + 1 = T n + s := by omega
  have l := hs
  rw [word_length] at l
  show orCol x i (t + 1) = (evol x (t + 1) i || !evol x (t + 0) i)
  rw [e', p n hn s hs, Nat.add_zero]
  rcases Nat.lt_trichotomy s (b n).1 with c | c | c
  · rw [(h.reads n).black c]; simp; omega
  · have := h.pos n
    have u := (h.reads n).white (s := 0) (by omega)
    have v := (h.reads n).black (s := s - 1) (by omega)
    rw [show T n + (b n).1 + 0 = T n + s by omega] at u
    rw [show T n + (s - 1) = t by omega] at v
    rw [u, v]; simp [c]
  · have u := (h.reads n).white (s := s - 1 - (b n).1) (by omega)
    rw [show T n + (b n).1 + (s - 1 - (b n).1) = t by omega] at u
    rw [u]; simp; omega

/-- **Second law.** From block `m` on the neighbor is white at the first white tick after each black run
of at least nine and black at the other white ticks, also just after a run of eight.  Then it is a function
of the last ten letters. -/
theorem Made.second_law {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
    {T : Nat → Nat} {b : Nat → Nat × Nat} (h : Made x i T b) (q : ∀ n, 0 < (b n).2)
    (r : ∀ n, 8 ≤ (b n).1) {m : Nat}
    (p : ∀ n, m ≤ n → ∀ s, s < (word (b n)).length →
      orCol x i (T n + s) = (decide (s ≠ (b n).1) || decide ((b n).1 = 8))) :
    ¬ EventuallyPeriodic fun t => evol x t i := by
  refine memory hlo hzero (T := T (m + 1)) (k := 9) (fun w => w 9 || (!w 8 || !w 0)) fun t ht => ?_
  obtain ⟨n, s, hn, hs, e⟩ := h.locate (m + 1) (t + 9 - T (m + 1))
  have e' : t + 9 = T n + s := by omega
  have l := hs
  rw [word_length] at l
  show orCol x i (t + 9) = (evol x (t + 9) i || (!evol x (t + 8) i || !evol x t i))
  rw [e', p n (by omega) s hs]
  rcases Nat.lt_trichotomy s (b n).1 with c | c | c
  · rw [(h.reads n).black c]; simp; omega
  · have u := (h.reads n).white (s := 0) (by omega)
    have v := (h.reads n).black (s := s - 1) (by have := r n; omega)
    rw [show T n + (b n).1 + 0 = T n + s by omega] at u
    rw [show T n + (s - 1) = t + 8 by have := r n; omega] at v
    rw [u, v]
    by_cases f : (b n).1 = 8
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      have g := (h.reads j).white (s := (b j).2 - 1) (by have := q j; omega)
      have a := h.next j
      rw [word_length] at a
      rw [show T j + (b j).1 + ((b j).2 - 1) = t by have := q j; omega] at g
      rw [g]; simp [f]
    · have g := (h.reads n).black (s := (b n).1 - 9) (by have := r n; omega)
      rw [show T n + ((b n).1 - 9) = t by have := r n; omega] at g
      rw [g]; simp [c, f]
  · have u := (h.reads n).white (s := s - 1 - (b n).1) (by omega)
    rw [show T n + (b n).1 + (s - 1 - (b n).1) = t + 8 by omega] at u
    rw [u]; simp; omega

/-! ## Memory of one block excludes the word -/

/-- `In t b` says what is known of the right side at tick `t`, just after block `b`.  If every block
passes it on and the neighbor during block `c` is then `g b c`, and some block of the list creates it
from nothing, the list is not repeated forever. -/
theorem excluded {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
    (bs : List (Nat × Nat)) (In : Nat → Nat × Nat → Prop) (g : Nat × Nat → Nat × Nat → Nat → Bool)
    (trigger : ∃ b ∈ bs, 0 < b.1 ∧ ∀ t, Reads x i t (word b) → In (t + (word b).length) b)
    (step : ∀ t b c, In t b → c ∈ bs → Reads x i t (word c) →
      In (t + (word c).length) c ∧ ∀ s, s < (word c).length → orCol x i (t + s) = g b c s) :
    ¬ EventuallyWord x i (words bs) := by
  -- two places with the same last block and the same letters ahead show the same neighbor
  have walk : ∀ cs : List (Nat × Nat), (∀ c ∈ cs, c ∈ bs) → ∀ b t₁ t₂, In t₁ b → In t₂ b →
      Reads x i t₁ (words cs) → Reads x i t₂ (words cs) →
      In (t₁ + (words cs).length) (cs.getLastD b) ∧
      ∀ s, s < (words cs).length → orCol x i (t₁ + s) = orCol x i (t₂ + s) := by
    intro cs
    induction cs with
    | nil => intro _ b t₁ t₂ h₁ _ _ _; exact ⟨by simpa [words] using h₁, fun s hs => by simp [words] at hs⟩
    | cons c cs ih =>
      intro hc b t₁ t₂ h₁ h₂ r₁ r₂
      rw [words_cons] at r₁ r₂
      have s₁ := step t₁ b c h₁ (hc c (by simp)) r₁.left
      have s₂ := step t₂ b c h₂ (hc c (by simp)) r₂.left
      have rest := ih (fun d hd => hc d (by simp [hd])) c _ _ s₁.1 s₂.1 r₁.right r₂.right
      rw [words_cons, List.length_append]
      refine ⟨?_, fun s hs => ?_⟩
      · have e : (c :: cs).getLastD b = cs.getLastD c := by cases cs <;> simp [List.getLastD]
        rw [e, ← Nat.add_assoc]; exact rest.1
      · by_cases h : s < (word c).length
        · rw [s₁.2 s h, s₂.2 s h]
        · have := rest.2 (s - (word c).length) (by omega)
          rwa [show t₁ + (word c).length + (s - (word c).length) = t₁ + s by omega,
            show t₂ + (word c).length + (s - (word c).length) = t₂ + s by omega] at this
  intro hw
  obtain ⟨b₀, hb₀, hpos, htr⟩ := trigger
  obtain ⟨pre, post, hbs⟩ := List.append_of_mem hb₀
  obtain ⟨T, hT⟩ := hw
  have hP : 0 < (words bs).length := by
    rw [hbs, words_append, words_cons]; simp [word_length]; omega
  have per : ∀ n, Reads x i (T + n * (words bs).length) (words bs) := by
    intro n s hs
    rw [hT _ (by omega), show T + n * (words bs).length + s - T = s + n * (words bs).length by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  -- the state at the start of every period but the first
  have start : ∀ n, In (T + (n + 1) * (words bs).length) (post.getLastD b₀) := by
    intro n
    have h := per n
    have e : words bs = words pre ++ (word b₀ ++ words post) := by rw [hbs, words_append, words_cons]
    rw [e] at h
    have h₀ := htr _ h.right.left
    have h₁ := (walk post (fun c hc => by rw [hbs]; simp [hc]) b₀ _ _ h₀ h₀ h.right.right h.right.right).1
    have l : (words bs).length = (words pre).length + ((word b₀).length + (words post).length) := by
      rw [e]; simp
    have a : T + (n + 1) * (words bs).length = T + n * (words bs).length + (words pre).length +
        (word b₀).length + (words post).length := by
      rw [Nat.succ_mul]; omega
    rw [a]
    rw [← e] at h₁
    exact h₁
  have hc : EventuallyPeriodic fun t => evol x t i := by
    refine ⟨T, _, hP, fun t ht => ?_⟩
    show evol x (t + (words bs).length) i = evol x t i
    rw [hT t ht, hT (t + (words bs).length) (by omega),
      show t + (words bs).length - T = (t - T) + (words bs).length by omega, Nat.add_mod_right]
  refine orCol_not_eventuallyPeriodic hlo hzero i hc ⟨T + (words bs).length, _, hP, fun t ht => ?_⟩
  have hd := Nat.div_add_mod (t - T) (words bs).length
  have hm := Nat.mod_lt (t - T) hP
  have hq : 1 ≤ (t - T) / (words bs).length := (Nat.le_div_iff_mul_le hP).2 (by omega)
  obtain ⟨n, hn⟩ : ∃ n, (t - T) / (words bs).length = n + 1 := ⟨_, (Nat.sub_add_cancel hq).symm⟩
  rw [hn, Nat.mul_comm] at hd
  have k := (walk bs (fun c hc => hc) _ _ _ (start (n + 1)) (start n) (per _) (per _)).2 _ hm
  have e₁ : T + (n + 1 + 1) * (words bs).length + (t - T) % (words bs).length = t + (words bs).length := by
    rw [Nat.succ_mul (n + 1)]; omega
  have e₂ : T + (n + 1) * (words bs).length + (t - T) % (words bs).length = t := by omega
  rw [e₁, e₂] at k
  exact k

/-! ## Sets of strips -/

/-- The strip of `K` cells right of column `i` at tick `t` is in the set `S` (bit `0` = nearest cell). -/
def At (x : Int → Bool) (i : Int) (K t S : Nat) : Prop := ∃ r, Enc x K t i r ∧ S.testBit r = true

/-- All strips that can follow a strip of `S` while the column reads `u`. -/
def img (K : Nat) (u : List Bool) (S : Nat) : Nat := u.foldl (fun A a => fimage K a A) S

def incl (A B : Nat) : Bool := A &&& B == A

theorem At.sub {K t A B : Nat} (h : At x i K t A) (s : incl A B = true) : At x i K t B := by
  obtain ⟨r, e, m⟩ := h
  have q : A &&& B = A := by simpa [incl] using s
  have b := congrArg (fun n : Nat => n.testBit r) q
  simp only [Nat.testBit_and, m, Bool.true_and] at b
  exact ⟨r, e, b⟩

theorem at_full (K t : Nat) : At x i K t (fullSet K) :=
  ⟨_, enc_encRow K t i, by rw [testBit_fullSet]; exact decide_eq_true (enc_encRow K t i).1⟩

theorem At.go {K : Nat} : ∀ (u : List Bool) {t S : Nat}, At x i K t S → Reads x i t u →
    At x i K (t + u.length) (img K u S)
  | [], _, _, h, _ => h
  | a :: u, t, S, ⟨r, e, m⟩, c => by
    have ha : evol x t i = a := by simpa using c 0 (by simp)
    have e1 := enc_step e
    rw [ha] at e1
    have := At.go u ⟨_, e1, fimage_mem e.1 m _⟩ (Reads.right (u := [a]) c)
    rw [show t + (a :: u).length = t + 1 + u.length by simp; omega]
    exact this

theorem At.black {K t S : Nat} (h : At x i K t S) (hK : 0 < K) (s : incl S (bm 0 K) = true) :
    evol x t (i + 1) = true := by
  obtain ⟨r, e, m⟩ := h.sub s
  rw [testBit_bm, Bool.and_eq_true] at m
  have := e.2 0 hK
  simpa [this] using m.2

theorem At.white {K t S : Nat} (h : At x i K t S) (hK : 0 < K) (s : S &&& bm 0 K = 0) :
    evol x t (i + 1) = false := by
  obtain ⟨r, e, m⟩ := h
  have b := congrArg (fun n : Nat => n.testBit r) s
  simp only [Nat.testBit_and, m, testBit_bm, decide_eq_true e.1, Bool.true_and, Nat.zero_testBit] at b
  simpa using (e.2 0 hK).symm.trans b

/-- The strips of `S` whose nearest cell is white. -/
def whites (K S : Nat) : Nat := S ^^^ (S &&& bm 0 K)

theorem At.whites {K t S : Nat} (h : At x i K t S) (hK : 0 < K) (w : evol x t (i + 1) = false) :
    At x i K t (whites K S) := by
  obtain ⟨r, e, m⟩ := h
  have b := e.2 0 hK
  have c : r.testBit 0 = false := by simpa [w] using b
  refine ⟨r, e, ?_⟩
  simp only [Rule30OneLongRun.whites, Nat.testBit_xor, Nat.testBit_and, m, testBit_bm, decide_eq_true e.1, Bool.true_and, c]
  rfl

/-- A set closed under ticks of one color keeps the strip while the column has this color. -/
theorem At.stay {K S : Nat} {a : Bool} (c : incl (img K [a] S) S = true) {t : Nat} (h : At x i K t S) :
    ∀ n, (∀ s, s < n → evol x (t + s) i = a) → At x i K (t + n) S
  | 0, _ => h
  | n + 1, hb => by
    have r := At.stay c h n (fun s hs => hb s (by omega))
    have := r.go [a] (fun s hs => by
      have : s = 0 := by simpa using hs
      subst this; simpa using hb n (by omega))
    exact this.sub c

/-! ## Traps -/

theorem reads_const {t m : Nat} {b : Bool} (h : ∀ s, s < m → evol x (t + s) i = b) :
    Reads x i t (List.replicate m b) := by
  intro s hs
  have hs' : s < m := by simpa using hs
  rw [h s hs']; simp [List.getD_eq_getElem?_getD, hs']

/-- `n` further black ticks are allowed for. -/
def hull (K : Nat) : Nat → Nat → Nat
  | 0, S => S
  | n + 1, S => S ||| hull K n (img K [true] S)

theorem At.hull {K t : Nat} : ∀ (n : Nat) {S : Nat}, At x i K t S → At x i K t (hull K n S)
  | 0, _, h => h
  | n + 1, S, ⟨r, e, m⟩ => ⟨r, e, by rw [Rule30OneLongRun.hull, Nat.testBit_or, m, Bool.true_or]⟩

/-- The strips after at least `r` black ticks from `A`. -/
def after (K n r A : Nat) : Nat := hull K n (img K (List.replicate r true) A)

theorem At.blacks {K n r A t m : Nat} (c : incl (img K [true] (after K n r A)) (after K n r A) = true)
    (h : At x i K t A) (hm : r ≤ m) (hb : ∀ s, s < m → evol x (t + s) i = true) :
    At x i K (t + m) (after K n r A) := by
  have a := (h.go (List.replicate r true) (reads_const fun s hs => hb s (by omega))).hull n
  rw [List.length_replicate] at a
  have := At.stay c a (m - r) (fun s hs => by rw [Nat.add_assoc]; exact hb _ (by omega))
  rwa [show t + r + (m - r) = t + m by omega] at this

/-- Allowed blocks: `r` black ticks (at least `r`, if `more`) and exactly `q` white ticks. -/
structure Kind where
  r : Nat
  q : Nat
  more : Bool

def Kind.Fits (k : Kind) (c : Nat × Nat) : Prop := (if k.more then k.r ≤ c.1 else c.1 = k.r) ∧ c.2 = k.q

/-- The strips at the end of the black run. -/
def Kind.black (K n : Nat) (k : Kind) (S : Nat) : Nat :=
  if k.more then after K n k.r S else img K (List.replicate k.r true) S

/-- Blocks of this kind lead `S` into `V`. -/
def Kind.sends (K n S V : Nat) (k : Kind) : Bool :=
  (!k.more || incl (img K [true] (k.black K n S)) (k.black K n S)) &&
  incl (img K (List.replicate k.q false) (k.black K n S)) V

/-- The nearest cell is white in `B` and black after `1, ..., q - 1` white ticks. -/
def law (K q B : Nat) : Bool :=
  B &&& bm 0 K == 0 && (List.range q).all fun j => j == 0 || incl (img K (List.replicate j false) B) (bm 0 K)

/-- `A` is a trap for the blocks of this kind: they lead `A` into `A`, and the first law holds. -/
def Kind.ok (K n A : Nat) (k : Kind) : Bool := k.sends K n A A && law K k.q (k.black K n A)

theorem Kind.send {K n S V t : Nat} {k : Kind} {c : Nat × Nat} (o : k.sends K n S V = true) (f : k.Fits c)
    (h : At x i K t S) (r : Reads x i t (word c)) :
    At x i K (t + c.1) (k.black K n S) ∧ At x i K (t + (word c).length) V := by
  simp only [Kind.sends, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at o
  have a : At x i K (t + c.1) (k.black K n S) := by
    unfold Kind.black
    have f₁ := f.1
    cases e : k.more
    · rw [e] at f₁
      have f₂ : c.1 = k.r := by simpa using f₁
      have := h.go (List.replicate k.r true) (reads_const fun s hs => r.black (by omega))
      rw [List.length_replicate, ← f₂] at this
      simpa [f₂] using this
    · rw [e] at f₁
      have cl := o.1.resolve_left (by rw [e]; decide)
      unfold Kind.black at cl
      rw [e] at cl
      simpa using h.blacks (by simpa using cl) (by simpa using f₁) (fun s hs => r.black hs)
  refine ⟨a, ?_⟩
  have := (a.go (List.replicate c.2 false) (reads_const fun s hs => r.white hs)).sub (by rw [f.2]; exact o.2)
  rwa [List.length_replicate, Nat.add_assoc, ← word_length] at this

/-- The neighbor during a block that obeys the first law. -/
theorem pass {K B t : Nat} {c : Nat × Nat} (hK : 0 < K) (hB : At x i K (t + c.1) B)
    (l : law K c.2 B = true) (hr : Reads x i t (word c)) :
    ∀ s, s < (word c).length → orCol x i (t + s) = decide (s ≠ c.1) := by
  simp only [law, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true] at l
  intro s hs
  rw [word_length] at hs
  unfold orCol
  by_cases h₁ : s < c.1
  · rw [hr.black h₁]; simp; omega
  · obtain ⟨j, rfl⟩ : ∃ j, s = c.1 + j := ⟨s - c.1, by omega⟩
    rw [← Nat.add_assoc, hr.white (by omega : j < c.2), Bool.false_or]
    by_cases h₂ : j = 0
    · subst h₂
      rw [Nat.add_zero, hB.white hK l.1]; simp
    · have e := (hB.go (List.replicate j false) (reads_const fun s hs => hr.white (by omega))).black hK
        ((l.2 j (by omega)).resolve_left h₂)
      rw [List.length_replicate] at e
      rw [e]; simp; omega

variable {lo : Int} {T : Nat → Nat} {b : Nat → Nat × Nat}

/-- **A trap is for ever.**  If the strip is in the trap when some block starts, the column is not
eventually periodic. -/
theorem Made.trapped (h : Made x i T b) (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
    {K n A : Nat} {ks : List Kind} (hK : 0 < K) (ok : ks.all (Kind.ok K n A) = true)
    (hb : ∀ n, ∃ k ∈ ks, k.Fits (b n)) {m : Nat} (a : At x i K (T m) A) :
    ¬ EventuallyPeriodic fun t => evol x t i := by
  simp only [List.all_eq_true, Kind.ok, Bool.and_eq_true] at ok
  have all : ∀ d, At x i K (T (m + d)) A := by
    intro d
    induction d with
    | zero => exact a
    | succ d ih =>
      obtain ⟨k, hk, f⟩ := hb (m + d)
      rw [show m + (d + 1) = m + d + 1 by omega, h.next]
      exact (Kind.send (ok k hk).1 f ih (h.reads _)).2
  refine h.first_law hlo hzero (m := m) fun n hn => ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨k, hk, f⟩ := hb (m + d)
  exact pass hK (Kind.send (ok k hk).1 f (all d) (h.reads _)).1 (by rw [f.2]; exact (ok k hk).2) (h.reads _)

/-- `A` is a trap for the kinds `ks`, and `M` black ticks with the white ticks of any kind lead into it
from every right half. -/
def isTrap (K n M A : Nat) (ks : List Kind) : Bool :=
  decide (0 < K) && ks.all (Kind.ok K n A) && ks.all fun k => Kind.sends K 0 (fullSet K) A ⟨M, k.q, true⟩

/-- **One long run.**  If from some tick on a column is made of blocks of the kinds `ks`, and one black run
after that tick has at least `M` cells, the column is not eventually periodic. -/
theorem one_long_run (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) {K n M A : Nat} {ks : List Kind}
    (ok : isTrap K n M A ks = true) (h : Made x i T b) (hb : ∀ n, ∃ k ∈ ks, k.Fits (b n))
    (long : ∃ n, M ≤ (b n).1) : ¬ EventuallyPeriodic fun t => evol x t i := by
  simp only [isTrap, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨m, hm⟩ := long
  obtain ⟨k, hk, f⟩ := hb m
  have a := (Kind.send (List.all_eq_true.1 ok.2 k hk) ⟨by simpa using hm, f.2⟩ (at_full K (T m)) (h.reads m)).2
  rw [← h.next] at a
  exact h.trapped hlo hzero ok.1.1 ok.1.2 hb a

/-! ## No long run: black runs of exactly eight

Two laws are possible, and the right half chooses one of them for ever. -/

/-- The strips at the start of a block are in `V` from the third block on, and `A` is a trap.  If the
neighbor is white just after a run of eight, one more block leads into the trap. -/
def twoLaws (K n S V A : Nat) (ks : List Kind) : Bool :=
  let all := ⟨8, 2, false⟩ :: ks
  let E := img K (List.replicate 8 true) V
  decide (0 < K) && ks.all (fun k => k.more && decide (9 ≤ k.r) && decide (0 < k.q)) &&
  all.all (Kind.sends K n (fullSet K) S) && all.all (Kind.sends K n S V) && all.all (Kind.sends K n V V) &&
  all.all (Kind.ok K n A) &&
  all.all (Kind.sends K n (img K (List.replicate 2 false) (whites K E)) A) &&
  incl (img K [false] E) (bm 0 K) && ks.all fun k => law K k.q (k.black K n V)

/-- **Runs of eight with two white ticks among longer runs.** -/
theorem eight_and_longer (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) {K n S V A : Nat}
    {ks : List Kind} (ok : twoLaws K n S V A ks = true) (h : Made x i T b)
    (hb : ∀ n, b n = (8, 2) ∨ ∃ k ∈ ks, k.Fits (b n)) : ¬ EventuallyPeriodic fun t => evol x t i := by
  simp only [twoLaws, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hK, big⟩, s₁⟩, s₂⟩, s₃⟩, trap⟩, back⟩, second⟩, longer⟩ := ok
  have big := List.all_eq_true.1 big
  simp only [Bool.and_eq_true, decide_eq_true_eq] at big
  have hb' : ∀ n, ∃ k ∈ ((⟨8, 2, false⟩ : Kind) :: ks), k.Fits (b n) := by
    intro n
    rcases hb n with e | ⟨k, hk, f⟩
    · exact ⟨⟨8, 2, false⟩, by simp, by rw [e]; exact ⟨rfl, rfl⟩⟩
    · exact ⟨k, by simp [hk], f⟩
  have go : ∀ {S V : Nat}, (((⟨8, 2, false⟩ : Kind) :: ks).all (Kind.sends K n S V)) = true → ∀ m,
      At x i K (T m) S → At x i K (T (m + 1)) V := by
    intro S V o m a
    obtain ⟨k, hk, f⟩ := hb' m
    rw [h.next]
    exact (Kind.send (List.all_eq_true.1 o k hk) f a (h.reads m)).2
  by_cases c : ∃ m, At x i K (T m) A
  · obtain ⟨m, a⟩ := c
    exact h.trapped hlo hzero hK trap hb' a
  · have inV : ∀ d, At x i K (T (2 + d)) V := by
      intro d
      induction d with
      | zero => exact go s₂ 1 (go s₁ 0 (at_full K _))
      | succ d ih => exact go s₃ _ ih
    refine h.second_law hlo hzero (m := 2) (fun n => ?_) (fun n => ?_) fun n hn s hs => ?_
    · rcases hb n with e | ⟨k, hk, f⟩
      · rw [e]; decide
      · rw [f.2]; exact (big k hk).2
    · rcases hb n with e | ⟨k, hk, f⟩
      · rw [e]; decide
      · have g := big k hk
        have := f.1
        rw [g.1.1] at this
        have : k.r ≤ (b n).1 := by simpa using this
        omega
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
      have r := h.reads (2 + d)
      rcases hb (2 + d) with e | ⟨k, hk, f⟩
      · rw [e] at r hs ⊢
        have a : At x i K (T (2 + d) + 8) (img K (List.replicate 8 true) V) := by
          simpa using (inV d).go (List.replicate 8 true) (reads_const fun s hs => r.black hs)
        have hs : s < 10 := hs
        rw [show (decide (s ≠ (8, 2).1) || decide ((8, 2).1 = 8)) = true by simp]
        unfold orCol
        by_cases s₈ : s < 8
        · rw [r.black (b := (8, 2)) s₈]; rfl
        by_cases s₉ : s = 9
        · have := (a.go [false] (fun j hj => by
            have : j = 0 := by simpa using hj
            subst this; simpa using r.white (b := (8, 2)) (s := 0) (by decide))).black hK second
          rw [s₉]
          simpa using Or.inr this
        obtain rfl : s = 8 := by omega
        cases w : evol x (T (2 + d) + 8) (i + 1)
        · refine absurd ?_ c
          have a₂ := (a.whites hK w).go (List.replicate 2 false)
            (reads_const fun s hs => r.white (b := (8, 2)) hs)
          refine ⟨2 + d + 2, go back (2 + d + 1) ?_⟩
          rw [h.next, e]
          exact a₂
        · simp
      · have g := big k hk
        have f₁ := f.1
        rw [g.1.1] at f₁
        have f₁ : k.r ≤ (b (2 + d)).1 := by simpa using f₁
        have l := List.all_eq_true.1 longer k hk
        have o := (Kind.send (List.all_eq_true.1 s₃ k (by simp [hk])) f (inV d) r).1
        rw [pass hK o (by rw [f.2]; exact l) r s hs, show decide ((b (2 + d)).1 = 8) = false by simp; omega,
          Bool.or_false]

/-! ## The classes -/

/-- All the strips that the blocks make of `S`. -/
def next (K n : Nat) (ks : List Kind) (S : Nat) : Nat :=
  ks.foldl (fun V k => V ||| img K (List.replicate k.q false) (k.black K n S)) 0

/-- `m` times: add what the blocks make of the set. -/
def grow (K n : Nat) (ks : List Kind) : Nat → Nat → Nat
  | 0, A => A
  | m + 1, A => grow K n ks m (A ||| next K n ks A)

/-- The strips after `M` black ticks and the white ticks of some kind, closed under the blocks. -/
def trap (K n M : Nat) (ks : List Kind) (m : Nat) : Nat :=
  grow K n ks m (next K 0 (ks.map fun k => ⟨M, k.q, true⟩) (fullSet K))

open Lean Meta Elab Term in
/-- The value of a closed number expression, computed by the kernel. -/
local elab "value% " t:term : term => do
  let e ← instantiateMVars (← elabTermEnsuringType t (mkConst ``Nat))
  let v ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)
  unless v.isRawNatLit do throwError "not a number"
  return v

set_option maxRecDepth 100000

/-- The strips of eight cells that begin black, white, white (bit `0` = nearest cell, `1` = black). -/
def blackWhiteWhite : Nat := 2 * ((2 ^ 256 - 1) / (2 ^ 8 - 1))

/-- `⟨r, q, true⟩`: at least `r` black ticks, then exactly `q` white ones; `⟨r, q, false⟩`: exactly `r`. -/
def twoFour : List Kind := [⟨8, 2, true⟩, ⟨8, 4, true⟩]
def pairs : List Kind := [⟨6, 2, false⟩, ⟨8, 2, true⟩]
def triples : List Kind := [⟨5, 3, false⟩, ⟨7, 3, true⟩]
def fours : List Kind := [⟨7, 4, true⟩]

/-- Three cells are enough. -/
theorem trap_twoFour : isTrap 8 0 16 blackWhiteWhite twoFour = true := by decide +kernel

def trapPairs : Nat := value% (trap 8 3 16 pairs 6)
def trapTriples : Nat := value% (trap 11 4 30 triples 6)
def trapFours : Nat := value% (trap 8 3 16 fours 6)

theorem trap_pairs : isTrap 8 3 16 trapPairs pairs = true := by decide +kernel
theorem trap_triples : isTrap 11 4 30 trapTriples triples = true := by decide +kernel
theorem trap_fours : isTrap 8 3 16 trapFours fours = true := by decide +kernel

/-- More white lengths after longer black runs. -/
def wideEight : List Kind :=
  [⟨8, 2, true⟩, ⟨8, 4, true⟩, ⟨15, 3, true⟩, ⟨29, 6, true⟩, ⟨29, 8, true⟩, ⟨29, 10, true⟩, ⟨29, 12, true⟩]
def wideSeven : List Kind :=
  [⟨7, 4, true⟩, ⟨12, 2, true⟩, ⟨14, 3, true⟩, ⟨28, 6, true⟩, ⟨28, 8, true⟩, ⟨28, 10, true⟩]

def trapWideEight : Nat := value% (trap 14 5 38 wideEight 5)
def trapWideSeven : Nat := value% (trap 14 5 38 wideSeven 5)

theorem trap_wideEight : isTrap 14 5 38 trapWideEight wideEight = true := by decide +kernel
theorem trap_wideSeven : isTrap 14 5 38 trapWideSeven wideSeven = true := by decide +kernel

/-- Longer runs beside runs of eight. -/
def longPairs : List Kind := [⟨10, 2, true⟩]
def start₁ : Nat := value% (next 8 3 (⟨8, 2, false⟩ :: longPairs) (fullSet 8))
def start₂ : Nat := value% (next 8 3 (⟨8, 2, false⟩ :: longPairs) start₁)

theorem two_laws : twoLaws 8 3 start₁ start₂ blackWhiteWhite longPairs = true := by decide +kernel

/-- **Classes with one long run:** the allowed blocks, and the length that one black run must have. -/
def classes : List (List Kind × Nat) :=
  [(twoFour, 16), (pairs, 16), (triples, 30), (fours, 16), (wideEight, 38), (wideSeven, 38)]

theorem classes_trap : ∀ C ∈ classes, ∃ K n A, isTrap K n C.2 A C.1 = true := by
  simp only [classes, List.forall_mem_cons]
  exact ⟨⟨_, _, _, trap_twoFour⟩, ⟨_, _, _, trap_pairs⟩, ⟨_, _, _, trap_triples⟩, ⟨_, _, _, trap_fours⟩,
    ⟨_, _, _, trap_wideEight⟩, ⟨_, _, _, trap_wideSeven⟩, fun _ h => absurd h List.not_mem_nil⟩

/-- The set `S` of the blocks `(black, white)` that occur fits one of the classes with a long run, or all black
runs have 8 or at least 10 cells and all white runs 2; then no long run is needed. -/
def Good (S : Nat × Nat → Prop) : Prop :=
  (∃ C ∈ classes, (∀ c, S c → ∃ k ∈ C.1, k.Fits c) ∧ ∃ c, S c ∧ C.2 ≤ c.1) ∨
  ∀ c, S c → (c.1 = 8 ∨ 10 ≤ c.1) ∧ c.2 = 2

theorem Good.pos {S : Nat × Nat → Prop} (g : Good S) {c : Nat × Nat} (h : S c) : 0 < c.1 := by
  rcases g with ⟨C, hC, g, _⟩ | g
  · obtain ⟨k, hk, f⟩ := g c h
    have p : ∀ C ∈ classes, ∀ k ∈ C.1, 0 < k.r := by decide
    have := p C hC k hk
    have f := f.1
    split at f <;> omega
  · have := (g c h).1; omega

/-- **Columns.**  If a column of a configuration with a leftmost black cell is, from some tick on, made of
the blocks of one of the classes, in any order, it is not eventually periodic. -/
theorem column_not_periodic (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (h : Made x i T b)
    (g : Good fun c => ∃ n, b n = c) : ¬ EventuallyPeriodic fun t => evol x t i := by
  rcases g with ⟨C, hC, g, _, ⟨m, rfl⟩, l⟩ | g
  · obtain ⟨K, n, A, ok⟩ := classes_trap C hC
    exact one_long_run hlo hzero ok h (fun n => g _ ⟨n, rfl⟩) ⟨m, l⟩
  · refine eight_and_longer hlo hzero two_laws h fun n => ?_
    obtain ⟨r | r, q⟩ := g _ ⟨n, rfl⟩
    · exact Or.inl (Prod.ext r q)
    · exact Or.inr ⟨⟨10, 2, true⟩, by simp [longPairs], r, q⟩

/-- **Words.**  No such column repeats a word made of the blocks of one of the classes. -/
theorem word_not_repeated (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int)
    (bs : List (Nat × Nat)) (ne : bs ≠ []) (g : Good (· ∈ bs)) : ¬ EventuallyWord x i (words bs) := by
  refine not_word ne (fun c hc => g.pos hc) fun T b h h₁ h₂ => column_not_periodic hlo hzero h ?_
  · have e : (fun c => ∃ n, b n = c) = (· ∈ bs) :=
      funext fun c => propext ⟨fun ⟨n, e⟩ => e ▸ h₁ n, h₂ c⟩
    rw [e]; exact g

/-- From nine black ticks on every strip obeys the first law (`Rule30BlackRuns.nine_black`). -/
theorem trap_nine : isTrap 8 3 9 (fullSet 8) [⟨9, 2, true⟩] = true := by decide +kernel

/-- **All black runs of at least eight, all white runs of two:** the word is not repeated if it has a black run
of at least sixteen, or none of exactly eight, or none of exactly nine.  So the words left open have both an
eight and a nine and no run of sixteen. -/
theorem white_pairs_left_open (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int)
    (bs : List (Nat × Nat)) (ne : bs ≠ []) (hb : ∀ c ∈ bs, 8 ≤ c.1 ∧ c.2 = 2)
    (g : (∃ c ∈ bs, 16 ≤ c.1) ∨ (∀ c ∈ bs, c.1 ≠ 8) ∨ ∀ c ∈ bs, c.1 ≠ 9) :
    ¬ EventuallyWord x i (words bs) := by
  rcases g with ⟨c, hc, l⟩ | g | g
  · exact word_not_repeated hlo hzero i bs ne (Or.inl ⟨(twoFour, 16), by simp [classes],
      fun d hd => ⟨⟨8, 2, true⟩, by simp [twoFour], hb d hd⟩, c, hc, l⟩)
  · refine not_word ne (fun c hc => by have := (hb c hc).1; omega) fun T b h h₁ _ => ?_
    have nine : ∀ n, 9 ≤ (b n).1 := fun n => by have := (hb _ (h₁ n)).1; have := g _ (h₁ n); omega
    exact one_long_run hlo hzero trap_nine h
      (fun n => ⟨⟨9, 2, true⟩, by simp, nine n, (hb _ (h₁ n)).2⟩) ⟨0, nine 0⟩
  · refine word_not_repeated hlo hzero i bs ne (Or.inr fun c hc => ?_)
    have := (hb c hc).1
    have := g c hc
    exact ⟨by omega, (hb c hc).2⟩

/-! ## Runs of eight between long runs with any white runs -/

/-- The strips after at least 36 black ticks. -/
def long : Nat := value% (after 13 4 36 (fullSet 13))

/-- The strips after `q` more white ticks.  From `q = 35` on the set does not change. -/
def rest (q : Nat) : Nat := img 13 (List.replicate (min q 35) false) long

/-- After these white runs the neighbor is black at both white ticks of a block `(8, 2)`. -/
def late (q : Nat) : Bool := q == 5 || q == 7 || q == 9 || q == 11

def eightTwo (S : Nat) : Nat := img 13 [false, false] (img 13 (List.replicate 8 true) S)

/-- The strips after one or more blocks `(8, 2)`. -/
def eights : Nat := value% (grow 13 0 [⟨8, 2, false⟩] 3
  ((List.range 35).foldl (fun V q => V ||| eightTwo (rest (q + 1))) 0))

/-- From `S` the block `(8, 2)` leads into `eights`; the neighbor is `v` at its first white tick and black
at the second. -/
def passes (S : Nat) (v : Bool) : Bool :=
  let E := img 13 (List.replicate 8 true) S
  (if v then incl E (bm 0 13) else E &&& bm 0 13 == 0) && incl (img 13 [false] E) (bm 0 13) &&
  incl (eightTwo S) eights

theorem table : (incl (img 13 [true] long) long && (long &&& bm 0 13 == 0) &&
    incl (img 13 [false] (rest 35)) (rest 35) && passes eights false &&
    (List.range 35).all fun q => incl (rest (q + 1)) (bm 0 13) && passes (rest (q + 1)) (late (q + 1))) = true := by
  decide +kernel

theorem long_black : (incl (img 13 [true] (after 13 4 36 (fullSet 13))) (after 13 4 36 (fullSet 13)) &&
    incl (after 13 4 36 (fullSet 13)) long) = true := by decide +kernel

theorem at_rest {t : Nat} (h : At x i 13 t long) {m : Nat} (w : ∀ s, s < m → evol x (t + s) i = false) :
    At x i 13 (t + m) (rest m) := by
  have c := table
  simp only [Bool.and_eq_true] at c
  have a := h.go (List.replicate (min m 35) false) (reads_const fun s hs => w s (by omega))
  rw [List.length_replicate] at a
  by_cases l : m ≤ 35
  · rw [Nat.min_eq_left l] at a
    unfold rest
    rw [Nat.min_eq_left l]; exact a
  · rw [Nat.min_eq_right (by omega)] at a
    have e : rest m = rest 35 := by unfold rest; rw [Nat.min_eq_right (by omega : 35 ≤ m), Nat.min_self]
    have a' : At x i 13 (t + 35) (rest 35) := by unfold rest; rw [Nat.min_self]; exact a
    have := At.stay c.1.1.2 a' (m - 35) (fun s hs => by rw [Nat.add_assoc]; exact w _ (by omega))
    rwa [show t + 35 + (m - 35) = t + m by omega, ← e] at this

theorem rest_ok (q : Nat) (hq : 1 ≤ q) :
    incl (rest q) (bm 0 13) = true ∧ passes (rest q) (late q) = true := by
  have c := table
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at c
  by_cases l : q ≤ 35
  · have := c.2 (q - 1) (by omega)
    rwa [show q - 1 + 1 = q by omega] at this
  · have e : rest q = rest 35 := by unfold rest; rw [Nat.min_eq_right (by omega : 35 ≤ q), Nat.min_self]
    have f : late q = late 35 := by simp [late]; omega
    rw [e, f]; exact c.2 34 (by omega)

/-- **Runs of eight between long runs.**  If every block is `(8, 2)` or has at least 36 black ticks and any
number of white ones, the word is not repeated by a column of a configuration with a leftmost black cell. -/
theorem eight_pairs_between_long (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int)
    (bs : List (Nat × Nat)) (ne : bs ≠ []) (hb : ∀ c ∈ bs, c = (8, 2) ∨ (36 ≤ c.1 ∧ 1 ≤ c.2)) :
    ¬ EventuallyWord x i (words bs) := by
  by_cases l : ∃ c ∈ bs, 36 ≤ c.1 ∧ 1 ≤ c.2
  case neg =>
    refine word_not_repeated hlo hzero i bs ne (Or.inr fun c hc => ?_)
    rcases hb c hc with rfl | h
    · exact ⟨Or.inl rfl, rfl⟩
    · exact absurd ⟨c, hc, h⟩ l
  have tab := table
  have tab₂ := long_black
  simp only [Bool.and_eq_true, beq_iff_eq] at tab tab₂
  have jump : ∀ t (c : Nat × Nat), 36 ≤ c.1 → 1 ≤ c.2 → Reads x i t (word c) →
      At x i 13 (t + (word c).length) (rest c.2) ∧
      ∀ s, s < (word c).length → orCol x i (t + s) = decide (s ≠ c.1) := by
    intro t c h₁ h₂ r
    have a := ((at_full (x := x) (i := i) 13 t).blacks tab₂.1 h₁ (fun s hs => r.black hs)).sub tab₂.2
    refine ⟨?_, fun s hs => ?_⟩
    · have := at_rest a (m := c.2) (fun s hs => r.white hs)
      rwa [Nat.add_assoc, ← word_length] at this
    · rw [word_length] at hs
      unfold orCol
      by_cases h : s < c.1
      · rw [r.black h]; simp; omega
      · obtain ⟨j, rfl⟩ : ∃ j, s = c.1 + j := ⟨s - c.1, by omega⟩
        rw [← Nat.add_assoc, r.white (by omega : j < c.2), Bool.false_or]
        by_cases z : j = 0
        · subst z
          rw [Nat.add_zero, a.white (by decide) tab.1.1.1.2]; simp
        · rw [(at_rest a (m := j) (fun s hs => r.white (by omega))).black (by decide) (rest_ok j (by omega)).1]
          simp; omega
  have short : ∀ t S v, passes S v = true → At x i 13 t S → Reads x i t (word (8, 2)) →
      At x i 13 (t + (word (8, 2)).length) eights ∧
      ∀ s, s < (word (8, 2)).length → orCol x i (t + s) = (decide (s ≠ 8) || v) := by
    intro t S v p h r
    simp only [passes, Bool.and_eq_true] at p
    have a : At x i 13 (t + 8) (img 13 (List.replicate 8 true) S) := by
      simpa using h.go (List.replicate 8 true) (reads_const fun s hs => r.black (b := (8, 2)) hs)
    have w : ∀ m, m ≤ 2 → Reads x i (t + 8) (List.replicate m false) := fun m hm =>
      reads_const fun s hs => r.white (b := (8, 2)) (by omega : s < 2)
    refine ⟨(a.go _ (w 2 (by omega))).sub p.2, fun s hs => ?_⟩
    have hs : s < 10 := hs
    unfold orCol
    by_cases s₈ : s < 8
    · rw [r.black (b := (8, 2)) s₈]; simp; omega
    by_cases s₉ : s = 9
    · have := (a.go _ (w 1 (by omega))).black (by decide) p.1.2
      subst s₉
      have : evol x (t + 9) (i + 1) = true := this
      rw [this]; simp
    obtain rfl : s = 8 := by omega
    have z : evol x (t + 8) i = false := r.white (b := (8, 2)) (s := 0) (by decide)
    rw [z]
    cases v
    · have := a.white (by decide) (by simpa using p.1.1)
      rw [this]; rfl
    · have := a.black (by decide) (by simpa using p.1.1)
      rw [this]; rfl
  have sep : ∀ c : Nat × Nat, 36 ≤ c.1 → c ≠ (8, 2) := by rintro c h rfl; exact absurd h (by decide)
  refine excluded hlo hzero bs
    (fun t b => (b = (8, 2) → At x i 13 t eights) ∧ (b ≠ (8, 2) → At x i 13 t (rest b.2)) ∧ 1 ≤ b.2)
    (fun b c s => decide (s ≠ c.1) || (decide (c = (8, 2)) && late b.2)) ?_ ?_
  · obtain ⟨b, hm, h₁, h₂⟩ := l
    exact ⟨b, hm, by omega, fun t r => ⟨fun e => absurd e (sep b h₁), fun _ => (jump t b h₁ h₂ r).1, h₂⟩⟩
  · rintro t b c ⟨e₁, e₂, e₃⟩ hc r
    rcases hb c hc with rfl | ⟨h₁, h₂⟩
    · obtain ⟨S, p, a⟩ : ∃ S, passes S (late b.2) = true ∧ At x i 13 t S := by
        by_cases e : b = (8, 2)
        · exact ⟨eights, by rw [e]; exact tab.1.2, e₁ e⟩
        · exact ⟨_, (rest_ok b.2 e₃).2, e₂ e⟩
      have := short t S _ p a r
      exact ⟨⟨fun _ => this.1, fun e => absurd rfl e, by decide⟩, fun s hs => by rw [this.2 s hs]; simp⟩
    · have := jump t c h₁ h₂ r
      exact ⟨⟨fun e => absurd e (sep c h₁), fun _ => this.1, h₂⟩,
        fun s hs => by rw [this.2 s hs]; simp [sep c h₁]⟩

/-- All the classes of this module for the center column of the single black cell. -/
theorem center_not_repeated (bs : List (Nat × Nat)) (ne : bs ≠ [])
    (g : Good (· ∈ bs) ∨ ∀ c ∈ bs, c = (8, 2) ∨ (36 ≤ c.1 ∧ 1 ≤ c.2)) :
    ¬ ∃ T, ∀ t, T ≤ t → Rule30Prize.center t = (words bs).getD ((t - T) % (words bs).length) false := by
  have zero : ∀ p : Int, p < 0 → seed p = false := fun p hp => by simp [seed]; omega
  have key : ¬ EventuallyWord seed 0 (words bs) :=
    g.elim (word_not_repeated (lo := 0) (by decide) zero 0 bs ne)
      (eight_pairs_between_long (lo := 0) (by decide) zero 0 bs ne)
  exact fun ⟨T, hT⟩ => key ⟨T, fun t ht => by rw [evol_seed]; exact hT t ht⟩


end Ruliology.CellularAutomata.Rule30OneLongRun
