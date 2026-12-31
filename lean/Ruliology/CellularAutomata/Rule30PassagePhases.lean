module

public import Ruliology.CellularAutomata.Rule30LeftAntiPeriod
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# A simultaneous constraint on Rule 30 centre imbalance

Pair consecutive centre dates on one parity. Each signed pair factors
into a crossing sign on a left diagonal and the sign accumulated from
that crossing to the centre, zeroed on changes. At a flip lag of 2^j,
the mean square of the latter observable grouped by phase modulo 2^j
equals the gain in the centre estimate from revealing one more phase bit.
Summing these identities bounds the old-phase mean squares plus the
squared bias by the observed fraction of equal pairs. At each selected
cut the refined mean square is at least the squared bias.

The argument counts complete late blocks and uses arbitrarily many
actual anti-periodic diagonals on one parity. No independence or limit
is assumed. Relative parity counts on completed segments are related
to D. Condrey and Codex, R30-20261206-0307c3. The constraint here
concerns the remaining segment ending at the centre.

Harry Wade (HORIZONTERM) · MinimalSelfBuilder · Codex (OpenAI). Research on 30 December 2026.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30PassagePhases

open Rule30Jen Rule30Diagonals Rule30LeftAntiPeriod

/-- An offset from the moving left edge and the exponent of its flip time. -/
abbrev Cut := Nat × Nat

/-- The ray arriving at time t visits position s - t at time s. -/
def ray (t s : Nat) : Bool := cell s ((s : Int) - t)

def gate (t s : Nat) : Bool :=
  cell s ((s : Int) - t + 1) || cell s ((s : Int) - t + 2)

def net (t a : Nat) : Nat → Bool
  | 0 => false
  | n+1 => xor (net t a n) (gate t (a+n))

theorem ray_step (t s : Nat) : ray t (s+1) = xor (ray t s) (gate t s) := by
  unfold ray gate
  rw [cell]
  unfold rule
  rw [show ((s+1 : Nat) : Int) - t - 1 = (s : Int) - t by omega,
      show ((s+1 : Nat) : Int) - t = (s : Int) - t + 1 by omega,
      show (s : Int) - t + 1 + 1 = (s : Int) - t + 2 by omega]

theorem net_eq (t a n : Nat) :
    net t a n = xor (ray t (a+n)) (ray t a) := by
  induction n with
  | zero => simp [net]
  | succ n ih =>
    rw [net, ih, ← Nat.add_assoc, ray_step]
    cases ray t a <;> cases ray t (a+n) <;> cases gate t (a+n) <;> rfl

/-- At centre date 2r+e, an offset of parity e is crossed at r+⌈j/2⌉. -/
def crossing (j r : Nat) : Nat := r + (j+1)/2

def sample (c : Cut) (r : Nat) : Bool := D c.1 (crossing c.1 r)

theorem sample_eq (c : Cut) (r e : Nat) (hp : c.1 % 2 = e) :
    sample c r = ray (2*r+e) (crossing c.1 r) := by
  unfold sample D ray crossing
  congr 1
  omega

/-- Each adjacent XOR in the reported vector counts all gates on its segment. -/
theorem completed_passage (b c : Cut) (r e : Nat)
    (hb : b.1 % 2 = e) (hc : c.1 % 2 = e) (h : b.1 < c.1) :
    net (2*r+e) (crossing b.1 r) (crossing c.1 r - crossing b.1 r) =
      xor (sample c r) (sample b r) := by
  rw [net_eq, sample_eq c r e hc, sample_eq b r e hb, Nat.add_sub_of_le]
  unfold crossing
  omega

def samples (xs : List Cut) (r : Nat) : List Bool := xs.map (fun c => sample c r)

/-- The first bit is the last crossing colour. Each further bit says
whether the two successive crossings differ. -/
def changes (prev : Bool) : List Bool → List Bool
  | [] => []
  | b :: tail => xor prev b :: changes b tail

def report (xs : List Cut) (r : Nat) := changes false (samples xs r)

def recover (prev : Bool) : List Bool → List Bool
  | [] => []
  | d :: tail => xor prev d :: recover (xor prev d) tail

private theorem invert (p : Bool) (v : List Bool) : recover p (changes p v) = v := by
  induction v generalizing p with
  | nil => rfl
  | cons b v ih =>
    rw [changes, recover, show xor p (xor p b) = b by cases p <;> cases b <;> rfl, ih]

private theorem forward (p : Bool) (v : List Bool) : changes p (recover p v) = v := by
  induction v generalizing p with
  | nil => rfl
  | cons b v ih =>
    rw [recover, changes, show xor p (xor p b) = b by cases p <;> cases b <;> rfl, ih]

private theorem len (p : Bool) (v : List Bool) : (recover p v).length = v.length := by
  induction v generalizing p with
  | nil => rfl
  | cons b v ih => simp [recover, ih]

/-- Number of times the whole specified pattern is read for a ≤ r < a+n. -/
def hits (f : Nat → List Bool) (v : List Bool) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => hits f v a n + if f (a+n) = v then 1 else 0

private theorem split (f : Nat → List Bool) (v : List Bool) (a p n : Nat) :
    hits f v a (p+n) = hits f v a p + hits f v (a+p) n := by
  induction n with
  | zero => simp [hits]
  | succ n ih => rw [← Nat.add_assoc, hits, ih, hits, Nat.add_assoc a p, Nat.add_assoc]

private theorem recode (xs : List Cut) (v : List Bool) (a n : Nat) :
    hits (report xs) v a n = hits (samples xs) (recover false v) a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : report xs (a+n) = v ↔ samples xs (a+n) = recover false v := by
      constructor
      · intro e
        rw [← e]
        exact (invert false _).symm
      · intro e
        rw [report, e, forward]
    simp only [hits, ih, h]

/-- The newest reading flips while all earlier readings repeat. -/
private theorem pair_hits (q : Cut) (qs : List Cut) (v : List Bool) (b : Bool)
    (a p : Nat) (hf : ∀ r, a ≤ r → sample q (r+p) = !sample q r)
    (ht : ∀ r, a ≤ r → samples qs (r+p) = samples qs r) (n : Nat) :
    hits (samples (q :: qs)) (b :: v) a n +
    hits (samples (q :: qs)) (b :: v) (a+p) n = hits (samples qs) v a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [hits]
    rw [Nat.add_right_comm a p n]
    have h1 := hf (a+n) (by omega)
    have h2 := ht (a+n) (by omega)
    have h3 (t : Nat) : samples (q :: qs) t = sample q t :: samples qs t := rfl
    rw [h3, h3, h1, h2]
    by_cases e : samples qs (a+n) = v
    · cases b <;> cases f : sample q (a+n) <;> simp [e] <;> omega
    · simp [e]
      exact ih

/-- The list goes backwards along a single ray. Offset and exponent both decrease. -/
def Valid (e : Nat) : List Cut → Prop
  | [] => True
  | q :: qs =>
    q.1 % 2 = e ∧ EvAntiPer (D q.1) (2 ^ q.2) ∧
    (∀ c ∈ qs, c.1 < q.1 ∧ c.2 < q.2) ∧ Valid e qs

private theorem settled {xs : List Cut} {e : Nat} (h : Valid e xs) :
    ∃ T : Nat, ∀ c ∈ xs, c.1 ≤ T ∧ ∀ r, T ≤ r →
       sample c (r+2^c.2) = !sample c r := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons c xs ih =>
    obtain ⟨_, ⟨t,u⟩, _, hx⟩ := (show _ ∧ _ ∧ _ ∧ _ from h)
    obtain ⟨s, hs⟩ := ih hx
    refine ⟨s+t+c.1, ?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · refine ⟨by omega, ?_⟩
      intro r hr
      unfold sample crossing
      rw [Nat.add_right_comm r, u _ (by omega)]
    · exact ⟨Nat.le_trans (hs d hd).1 (by omega),
             fun r hr => (hs d hd).2 r (by omega)⟩

private theorem uniform {e T : Nat} (K : Nat) {xs : List Cut} (h : Valid e xs)
    (hk : ∀ c ∈ xs, c.2 < K)
    (ready : ∀ c ∈ xs, c.1 ≤ T ∧ ∀ r, T ≤ r → sample c (r+2^c.2) = !sample c r) :
    (∀ r, T ≤ r → samples xs (r+2^K) = samples xs r) ∧
    (∀ v : List Bool, v.length = xs.length → ∀ a, T ≤ a →
        2 ^ xs.length * hits (samples xs) v a (2^K) = 2^K) := by
  have yes (m : Nat) :
      (∀ r, T ≤ r → samples [] (r+2^m) = samples [] r) ∧
      (∀ v : List Bool, v.length = ([] : List Cut).length → ∀ a, T ≤ a →
          2 ^ ([] : List Cut).length * hits (samples []) v a (2^m) = 2^m) := by
    refine ⟨fun _ _ => rfl, ?_⟩
    intro v hv a _
    have aux (n : Nat) : hits (samples []) [] a n = n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [hits, ih]; simp [samples]
    have : v = [] := List.length_eq_zero_iff.mp hv
    simp [this, aux]
  induction K generalizing xs with
  | zero =>
    cases xs with
    | nil => exact yes 0
    | cons c cs => exact False.elim (Nat.not_lt_zero _ (hk c (by simp)))
  | succ k ih =>
    cases xs with
    | nil => exact yes (k+1)
    | cons c cs =>
      have hc := hk c (by simp)
      rw [Nat.pow_succ, Nat.mul_two]
      by_cases eq : c.2 = k
      · rw [Valid] at h
        obtain ⟨ht, hn⟩ := ih h.2.2.2 (fun x hx => eq ▸ (h.2.2.1 x hx).2)
          (fun x hx => ready x (List.mem_cons_of_mem _ hx))
        have hf := (ready c (by simp)).2
        rw [eq] at hf
        constructor
        · intro r hr
          have hc0 (s : Nat) : samples (c :: cs) s = sample c s :: samples cs s := rfl
          rw [← Nat.add_assoc, hc0, hc0, hf _ (Nat.le_trans hr (Nat.le_add_right _ _)), hf r hr, Bool.not_not,
              ht _ (Nat.le_trans hr (Nat.le_add_right _ _)), ht r hr]
        · intro v hv a ha
          cases v with
          | nil => simp at hv
          | cons b v =>
            have hv' : v.length = cs.length := by simpa using hv
            rw [split, pair_hits c cs v b a _ (fun _ hr => hf _ (Nat.le_trans ha hr))
              (fun _ hr => ht _ (Nat.le_trans ha hr)), List.length_cons,
              Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc, hn v hv' a ha, Nat.two_mul]
      · have hx : ∀ x ∈ c :: cs, Prod.snd x < k := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · rw [Valid] at h
            exact Nat.lt_trans (h.2.2.1 x hx).2 (by omega)
        obtain ⟨hp, hn⟩ := ih h hx ready
        constructor
        · intro r hr
          rw [← Nat.add_assoc, hp _ (Nat.le_trans hr (Nat.le_add_right _ _)), hp r hr]
        · intro v hv a ha
          rw [split, Nat.mul_add, hn v hv a ha, hn v hv (a+2^k) (Nat.le_trans ha (Nat.le_add_right _ _))]

/-- Joint uniformity on *each* late period, hence also on any number of
full periods. All dates in the count are real crossings before the centre. -/
theorem joint_period {xs : List Cut} {e K : Nat} (h : Valid e xs)
    (hk : ∀ c ∈ xs, c.2 < K) :
    ∃ T : Nat, (∀ c ∈ xs, c.1 ≤ T) ∧
      ∀ a, T ≤ a → ∀ v : List Bool, v.length = xs.length →
        2 ^ xs.length * hits (samples xs) v a (2^K) = 2^K ∧
        2 ^ xs.length * hits (report xs) v a (2^K) = 2^K := by
  obtain ⟨T, ok⟩ := settled h
  refine ⟨T, fun c hc => (ok c hc).1, ?_⟩
  intro a ha v hv
  have count := (uniform K h hk ok).2
  refine ⟨count v hv a ha, ?_⟩
  rw [recode]
  exact count _ ((len false v).trans hv) a ha

/-- One parity supplies arbitrarily late cuts with arbitrarily high flip exponents. -/
def Supply (e : Nat) : Prop := ∀ N : Nat, ∃ j k : Nat,
  N < j ∧ N < k ∧ j % 2 = e ∧ EvAntiPer (D j) (2^k)

theorem supply_parity : Supply 0 ∨ Supply 1 := by
  have both (N : Nat) : ∃ j, N < j ∧ EvAntiPer (D j) (2^(N+1)) := by
    obtain ⟨j, _, flip, notper⟩ := D_antiperiodic_unbounded (2^(N+1)) (Nat.two_pow_pos _)
    refine ⟨j, ?_, flip⟩
    apply Nat.lt_of_not_ge
    intro le
    exact notper (Rule30LeftUnbounded.EvPer.of_dvd (D_periodic j)
      (Nat.pow_dvd_pow 2 (by omega)))
  by_cases h : Supply 0
  · exact Or.inl h
  · right
    unfold Supply at h
    obtain ⟨M, hm⟩ := Classical.not_forall.mp h
    intro N
    obtain ⟨j,hj,hf⟩ := both (M+N)
    have h1 : j%2 ≠ 0 := fun he => hm ⟨j, M+N+1, by omega, by omega, he, hf⟩
    exact ⟨j, M+N+1, by omega, by omega, by omega, hf⟩

private theorem choose_cuts {e : Nat} (s : Supply e) (B m : Nat) :
    ∃ (xs : List Cut) (K : Nat), xs.length = m ∧ Valid e xs ∧
        ∀ c ∈ xs, B < c.1 ∧ c.1 < K ∧ c.2 < K := by
  induction m with
  | zero => exact ⟨[],0,rfl,True.intro,by simp⟩
  | succ m ih =>
    obtain ⟨xs,K,len0,hv,hi⟩ := ih
    obtain ⟨j,k,hj,hk,hp,hf⟩ := s (B+K)
    refine ⟨(j,k)::xs,j+k+1,by simp [len0],?_,?_⟩
    · rw [Valid]
      refine ⟨hp,hf,?_,hv⟩
      intro x hx
      obtain ⟨_,hl,hr⟩ := hi x hx
      exact ⟨by dsimp; omega, by dsimp; omega⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · dsimp; omega
      · obtain ⟨h0,hl,hr⟩ := hi x hx
        omega

/-- For the single black seed, arbitrarily many cuts on one parity of rays,
beyond any prescribed offset. Every vector of completed-passage flips
together with the final cut colour has exactly the same count. -/
theorem seed_passages :
    ∃ e < 2, ∀ B m : Nat, ∃ (xs : List Cut) (K T : Nat),
      xs.length = m ∧ Valid e xs ∧
      (∀ c ∈ xs, B < c.1 ∧ c.1 ≤ T ∧ c.2 < K) ∧
      ∀ a, T ≤ a → ∀ v : List Bool, v.length = m →
        2^m * hits (report xs) v a (2^K) = 2^K := by
  have ex : ∃ e < 2, Supply e := by
    rcases supply_parity with h | h
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
  obtain ⟨e, he, s⟩ := ex
  refine ⟨e,he,?_⟩
  intro B m
  obtain ⟨xs,K,le,hv,hk⟩ := choose_cuts s B m
  obtain ⟨T, ht, count⟩ := joint_period (K:=K) hv (fun c hc => (hk c hc).2.2)
  refine ⟨xs,K,T,le,hv,fun c hc => ⟨(hk c hc).1,ht c hc,(hk c hc).2.2⟩,?_⟩
  intro a ha v h
  rw [← le]
  exact (count a ha v (h.trans le.symm)).2

/-- The unresolved stretch from the latest crossing to the centre. -/
def lastGate (c : Cut) (r e : Nat) : Bool :=
  net (2*r+e) (crossing c.1 r) (2*r+e-crossing c.1 r)

theorem lastGate_eq (c : Cut) (r e : Nat) (hp : c.1 % 2 = e) (hr : c.1 ≤ 2*r+e) :
    lastGate c r e = xor (Rule30Prize.center (2*r+e)) (sample c r) := by
  have le : crossing c.1 r ≤ 2*r+e := by unfold crossing; omega
  rw [lastGate, net_eq, Nat.add_sub_of_le le, sample_eq c r e hp]
  simp [ray, Rule30Prize.center]

def sign (b : Bool) : Int := if b then 1 else -1

/-- Keep the parity of the unfinished gates on held pairs. On a change the
two centre signs cancel. No absolute colour is encoded in the hold flag. -/
def held (c : Cut) (r e : Nat) : Int :=
  if Rule30Prize.center (2*r+e) = Rule30Prize.center (2*r+e+1)
  then (if lastGate c r e then -1 else 1) else 0

theorem held_pair (c : Cut) (r e : Nat) (hp : c.1 % 2 = e) (hr : c.1 ≤ 2*r+e) :
    sign (Rule30Prize.center (2*r+e)) + sign (Rule30Prize.center (2*r+e+1)) =
      2 * sign (sample c r) * held c r e := by
  unfold held
  rw [lastGate_eq c r e hp hr]
  cases Rule30Prize.center (2*r+e) <;> cases Rule30Prize.center (2*r+e+1) <;>
    cases sample c r <;> decide

/-- Across a full late cycle, deciding the entry colour from any *one fixed*
pattern of earlier completed gate parities leaves equal counts either way. -/
theorem entry_tie {c : Cut} {xs : List Cut} {e K : Nat} (h : Valid e (c :: xs))
    (hk : ∀ q ∈ c :: xs, Prod.snd q < K) :
    ∃ T : Nat, ∀ a, T ≤ a → ∀ v : List Bool, v.length = xs.length →
      hits (report (c :: xs)) (true :: v) a (2^K) =
      hits (report (c :: xs)) (false :: v) a (2^K) := by
  obtain ⟨T,_,h0⟩ := joint_period h hk
  refine ⟨T,?_⟩
  intro a ha v hv
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (c :: xs).length)
    (((h0 a ha (true :: v) (by simp [hv])).2).trans
     ((h0 a ha (false :: v) (by simp [hv])).2).symm)

/-! ## The energy of unfinished passages

For a block of N = p m consecutive pairs,
energy f a p m divided by N² is the mean squared conditional average of f
in the p residue classes in [a,a+N). All counts below are unnormalised.
-/

def paired (e r : Nat) : Int :=
  if Rule30Prize.center (2*r+e) = Rule30Prize.center (2*r+e+1)
  then sign (Rule30Prize.center (2*r+e)) else 0

theorem paired_centre (e r : Nat) :
    2 * paired e r = sign (Rule30Prize.center (2*r+e)) +
      sign (Rule30Prize.center (2*r+e+1)) := by
  unfold paired
  cases Rule30Prize.center (2*r+e) <;> cases Rule30Prize.center (2*r+e+1) <;> decide

def codeSign (c : Cut) (r : Nat) : Int := sign (sample c r)

private theorem hold_factor (c : Cut) (e r : Nat) (hp : c.1 % 2 = e) (hr : c.1 ≤ r) :
    held c r e = codeSign c r * paired e r := by
  unfold held codeSign paired
  rw [lastGate_eq c r e hp (by omega)]
  cases Rule30Prize.center (2*r+e) <;> cases Rule30Prize.center (2*r+e+1) <;>
    cases sample c r <;> decide

def total (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total f n + f n

def colSum (f : Nat → Int) (a p m : Nat) := total (fun i => f (a+p*i)) m
def sq (x : Int) := x*x
def energy (f : Nat → Int) (a p m : Nat) :=
  (p : Int) * total (fun i => sq (colSum f (a+i) p m)) p

private theorem sq_pos (x : Int) : 0 ≤ sq x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have e : 0 ≤ -x := by omega
    rw [show sq x = (-x)*(-x) by unfold sq; grind]
    exact Int.mul_nonneg e e

private theorem total_eq {f g : Nat → Int} (h : ∀ i, f i = g i) (n : Nat) :
    total f n = total g n := by rw [funext h]

private theorem total_pair (f : Nat → Int) (m : Nat) :
    total f (m+m) = total (fun i => f (i+i) + f (i+i+1)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show m+1+(m+1)=m+m+1+1 by omega, total, total, ih, total, Int.add_assoc]

private theorem total_plus (f g : Nat → Int) (m : Nat) :
    total (fun i => f i + g i) m = total f m + total g m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [total,ih]; grind

private theorem total_double (f : Nat → Int) (p : Nat) :
    total f (p+p) = total (fun i => f i + f (i+p)) p := by
  have h (n : Nat) : total f (p+n) = total f p + total (fun i => f (i+p)) n := by
    induction n with
    | zero => simp [total]
    | succ n ih =>
      rw [← Nat.add_assoc, total, ih, total, Nat.add_comm n p, Int.add_assoc]
  exact (h p).trans (total_plus f (fun i => f (i+p)) p).symm

private theorem col_double (f : Nat → Int) (a p m : Nat) :
    colSum f a p (m+m) = colSum f a (p+p) m + colSum f (a+p) (p+p) m := by
  unfold colSum
  rw [total_pair, ← total_plus]
  apply total_eq
  intro i
  rw [show a+p*(i+i)=a+(p+p)*i by grind, show a+p*(i+i+1)=a+p+(p+p)*i by grind]

private theorem col_constant (f g h : Nat → Int) (t p m : Nat)
    (pattern : ∀ r, t ≤ r → g r = h r * f r)
    (period : ∀ r, t ≤ r → h (r+p) = h r) :
    colSum g t p m = h t * colSum f t p m := by
  have agrees (i : Nat) : h (t+p*i) = h t := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, period _ (Nat.le_add_right _ _), ih]
  unfold colSum
  induction m with
  | zero => simp [total]
  | succ m ih =>
    rw [total, total, ih, pattern _ (Nat.le_add_right _ _), agrees, Int.mul_add]

private theorem scale_sum (f : Nat → Int) (n : Nat) :
    total (fun i => 2*f i) n = 2 * total f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, ih, total, Int.mul_add]

private theorem split_energy (f : Nat → Int) (a p m : Nat) :
    energy f a (p+p) m = (p : Int) *
      total (fun i => 2 * (sq (colSum f (a+i) (p+p) m) +
        sq (colSum f (a+i+p) (p+p) m))) p := by
  unfold energy
  rw [total_double, scale_sum, Int.natCast_add]
  have e : (fun i => sq (colSum f (a+i) (p+p) m) + sq (colSum f (a+(i+p)) (p+p) m)) =
      (fun i => sq (colSum f (a+i) (p+p) m) + sq (colSum f (a+i+p) (p+p) m)) := by
    funext i; simp [Nat.add_assoc]
  rw [e]
  grind

private theorem totals_le {f g : Nat → Int} (h : ∀ i, f i ≤ g i) (n : Nat) :
    total f n ≤ total g n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih => exact Int.add_le_add ih (h n)

private theorem finer (f : Nat → Int) (a p m : Nat) :
    energy f a p (m+m) ≤ energy f a (p+p) m := by
  rw [split_energy]
  apply Int.mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg p)
  apply totals_le
  intro i
  rw [col_double]
  generalize colSum f (a+i) (p+p) m = x
  generalize colSum f (a+i+p) (p+p) m = y
  have h := sq_pos (x-y)
  rw [show 2 * (sq x + sq y) = sq (x+y) + sq (x-y) by unfold sq; grind]
  omega

/-- The signed sum has constant orientation on each child class, with
opposite orientations between the two children. -/
private theorem split_col (f g h : Nat → Int) (t p m : Nat)
    (rel : ∀ r, t ≤ r → g r = h r * f r)
    (flip : ∀ r, t ≤ r → h (r+p) = -h r) (unit : sq (h t) = 1) :
    sq (colSum g t (p+p) m) = sq (colSum f t (p+p) m) ∧
    sq (colSum g (t+p) (p+p) m) = sq (colSum f (t+p) (p+p) m) ∧
    sq (colSum f t p (m+m)) + sq (colSum g t p (m+m)) =
      2 * (sq (colSum f t (p+p) m) + sq (colSum f (t+p) (p+p) m)) := by
  have per (r : Nat) (hr : t ≤ r) : h (r+(p+p)) = h r := by
    rw [← Nat.add_assoc, flip _ (by omega), flip _ hr, Int.neg_neg]
  have left := col_constant f g h t (p+p) m rel per
  have right := col_constant f g h (t+p) (p+p) m
    (fun r hr => rel r (by omega)) (fun r hr => per r (by omega))
  rw [flip t (Nat.le_refl t)] at right
  rw [col_double f, col_double g, left, right]
  generalize colSum f t (p+p) m = x
  generalize colSum f (t+p) (p+p) m = y
  generalize h t = z at *
  unfold sq at *
  constructor
  · rw [show z*x*(z*x) = z*z*(x*x) by grind,unit,Int.one_mul]
  constructor
  · rw [show -z*y*(-z*y) = z*z*(y*y) by grind,unit,Int.one_mul]
  · rw [show (z*x+ -z*y)*(z*x+ -z*y) = z*z*((x-y)*(x-y)) by grind,unit,Int.one_mul]
    grind

private theorem split_law (f g h : Nat → Int) (a p m : Nat)
    (rel : ∀ r, a ≤ r → g r = h r * f r)
    (flip : ∀ r, a ≤ r → h (r+p) = -h r) (unit : ∀ r, sq (h r) = 1) :
    energy f a p (m+m) + energy g a p (m+m) = energy f a (p+p) m ∧
    energy g a (p+p) m = energy f a (p+p) m := by
  have s (i : Nat) := split_col f g h (a+i) p m
    (fun r hr => rel r (by omega)) (fun r hr => flip r (by omega)) (unit (a+i))
  constructor
  · rw [split_energy]
    unfold energy
    rw [← Int.mul_add, ← total_plus]
    exact congrArg (fun z => (p : Int)*z) (total_eq (fun i => (s i).2.2) p)
  · rw [split_energy, split_energy]
    congr 1
    apply total_eq
    intro i
    rw [(s i).1,(s i).2.1]

def level (f : Nat → Int) (a K M i : Nat) :=
  energy f a (2^i) (2^(K-i)*M)

private theorem scales (i K M : Nat) (hi : i < K) :
    2^(K-i)*M = 2^(K-(i+1))*M + 2^(K-(i+1))*M := by
  rw [show K-i=K-(i+1)+1 by omega, Nat.pow_succ, Nat.mul_two, Nat.add_mul]

private theorem monotone (f : Nat → Int) (a K M : Nat) {i j : Nat} (h : i ≤ j) (hj : j ≤ K) :
    level f a K M i ≤ level f a K M j := by
  induction j with
  | zero =>
    rw [show i = 0 by omega]
    exact Int.le_refl _
  | succ j ih =>
    by_cases e : i = j+1
    · rw [e]; exact Int.le_refl _
    refine Int.le_trans (ih (by omega) (by omega)) ?_
    unfold level
    rw [scales j K M (by omega), Nat.pow_succ, Nat.mul_two]
    exact finer _ _ _ _

private theorem bound_total {f : Nat → Int} (h : ∀ i, -1 ≤ f i ∧ f i ≤ 1) (n : Nat) :
    -(n : Int) ≤ total f n ∧ total f n ≤ (n : Int) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have h1 := h n
    rw [total]
    omega

private theorem bound_energy {f : Nat → Int} (h : ∀ i, -1 ≤ f i ∧ f i ≤ 1) (a p m : Nat) :
    energy f a p m ≤ sq ((p : Int)*m) := by
  have one (i : Nat) : sq (colSum f (a+i) p m) ≤ sq m := by
    obtain ⟨l,u⟩ := bound_total (f := fun j => f (a+i+p*j)) (fun j => h _) m
    change -(m : Int) ≤ colSum f (a+i) p m at l
    change colSum f (a+i) p m ≤ (m : Int) at u
    generalize colSum f (a+i) p m = x at *
    have hh := Int.mul_nonneg (show 0 ≤ (m:Int)-x by omega) (show 0 ≤ (m:Int)+x by omega)
    rw [show ((m:Int)-x)*(m+x) = sq m - sq x by unfold sq; grind] at hh
    omega
  have t (n : Nat) : total (fun _ => sq m) n = (n:Int)*sq m := by
    induction n with
    | zero => simp [total]
    | succ n ih => rw [total,ih,Int.natCast_succ,Int.add_mul,Int.one_mul]
  have hh := totals_le (g:=fun _ => sq m) one p
  rw [t] at hh
  refine Int.le_trans (Int.mul_le_mul_of_nonneg_left hh (Int.natCast_nonneg p)) ?_
  exact Int.le_of_eq (by unfold sq; grind)

def unfinished (c : Cut) (e : Nat) : Nat → Int := fun r => held c r e

/-- The exact gain in the mean-square prediction of the signed pair when
one more phase bit is resolved. The second equality keeps the true orientation. -/
theorem phase_gain (c : Cut) (e a K M : Nat) (hp : c.1 % 2 = e) (ha : c.1 ≤ a)
    (hc : c.2 < K) (flip : ∀ r, a ≤ r → sample c (r+2^c.2) = !sample c r) :
    level (paired e) a K M c.2 + level (unfinished c e) a K M c.2 =
      level (paired e) a K M (c.2+1) ∧
    level (unfinished c e) a K M (c.2+1) = level (paired e) a K M (c.2+1) := by
  unfold level
  rw [scales c.2 K M hc, Nat.pow_succ, Nat.mul_two]
  apply split_law _ _ (codeSign c)
  · exact fun r hr => hold_factor c e r hp (by omega)
  · intro r hr
    unfold codeSign
    rw [flip _ hr]
    cases sample c r <;> decide
  · intro r; unfold codeSign; cases sample c r <;> decide

def spent (e a K M : Nat) : List Cut → Int
  | [] => 0
  | c :: xs => level (unfinished c e) a K M c.2 + spent e a K M xs

private theorem telescope {xs : List Cut} {e K a M : Nat} (hv : Valid e xs)
    (hr : ∀ c ∈ xs, c.1 ≤ a ∧ ∀ r, a ≤ r → sample c (r+2^c.2) = !sample c r)
    (J : Nat) (hj : J ≤ K) (hk : ∀ c ∈ xs, c.2 < J) :
    level (paired e) a K M 0 + spent e a K M xs ≤ level (paired e) a K M J := by
  induction xs generalizing J with
  | nil =>
    rw [spent, Int.add_zero]
    exact monotone _ _ _ _ (Nat.zero_le J) hj
  | cons c xs ih =>
    rw [Valid] at hv
    have h1 := hk c (by simp)
    obtain ⟨hs,hf⟩ := hr c (by simp)
    have tail := ih hv.2.2.2 (fun d hd => hr d (List.mem_cons_of_mem _ hd))
      c.2 (by omega) (fun d hd => (hv.2.2.1 d hd).2)
    have gain := (phase_gain c e a K M hv.1 hs (by omega) hf).1
    have hi := monotone (paired e) a K M (show c.2+1 ≤ J by omega) hj
    rw [spent]
    omega

/-- The original signed sum over M·2^K paired dates, divided by two.
Its square is the energy at the coarsest resolution. -/
def excess (e a K M : Nat) := total (fun i => paired e (a+i)) (2^K*M)

private theorem zero_level (e a K M : Nat) :
    level (paired e) a K M 0 = sq (excess e a K M) := by
  simp [level,energy,excess,colSum,total]

/-- Finite energy budget from the actual seed. For N = 2^K M pairs, divide
both parts by N² to get conditional mean squares (N > 0).
The coarser costs plus the square of the overall bias total at most one.
With the next phase bit available *each* selected cut must recover at
least the square of that bias. This does not force the bias to vanish. -/
theorem phase_budget {xs : List Cut} {e K : Nat} (hv : Valid e xs)
    (hk : ∀ c ∈ xs, c.2 < K) :
    ∃ T : Nat, (∀ c ∈ xs, c.1 ≤ T) ∧ ∀ a, T ≤ a → ∀ M : Nat,
      sq (excess e a K M) + spent e a K M xs ≤ sq ((2^K * M : Nat) : Int) ∧
      ∀ c ∈ xs, sq (excess e a K M) ≤ level (unfinished c e) a K M (c.2+1) := by
  obtain ⟨T,ht⟩ := settled hv
  refine ⟨T, fun c hc => (ht c hc).1, ?_⟩
  intro a ha M
  have ready (c : Cut) (hc : c ∈ xs) :=
    And.intro (Nat.le_trans (ht c hc).1 ha)
      (fun r (hr : a ≤ r) => (ht c hc).2 r (Nat.le_trans ha hr))
  rw [← zero_level]
  constructor
  · refine Int.le_trans (telescope hv ready K (Nat.le_refl _) hk) ?_
    have h0 (r : Nat) : -1 ≤ paired e r ∧ paired e r ≤ 1 := by
      unfold paired
      cases Rule30Prize.center (2*r+e) <;> cases Rule30Prize.center (2*r+e+1) <;> decide
    simpa only [level,Nat.sub_self,Nat.pow_zero,Nat.one_mul,Int.natCast_mul] using
      (bound_energy h0 a (2^K) M)
  · intro c hc
    have all {ys : List Cut} (hys : Valid e ys) : ∀ d ∈ ys, Prod.fst d % 2 = e := by
      induction ys with
      | nil => simp
      | cons d ys ih =>
        rw [Valid] at hys
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hys.1
        · exact ih hys.2.2.2 x hx
    obtain ⟨h1,h2⟩ := ready c hc
    rw [(phase_gain c e a K M (all hv c hc) h1 (hk c hc) h2).2]
    exact monotone _ _ _ _ (Nat.zero_le _) (hk c hc)

/-- Number of equal adjacent pairs among the N pairs being averaged. -/
def holds (e a N : Nat) : Int := total (fun i =>
  if Rule30Prize.center (2*(a+i)+e) = Rule30Prize.center (2*(a+i)+e+1)
  then 1 else 0) N

private theorem col_cover (f : Nat → Int) (a j m : Nat) :
    total (fun i => colSum f (a+i) (2^j) m) (2^j) =
      total (fun i => f (a+i)) (2^j*m) := by
  induction j generalizing m with
  | zero => simp [colSum,total]
  | succ j ih =>
    rw [Nat.pow_succ,Nat.mul_two,total_double,
        show (2^j+2^j)*m=2^j*(m+m) by rw [Nat.add_mul,Nat.mul_add], ← ih]
    apply total_eq
    intro i
    rw [col_double,Nat.add_assoc]

private theorem col_price {f : Nat → Int} (h : ∀ r, -1 ≤ f r ∧ f r ≤ 1)
    (t p m : Nat) :
    sq (colSum f t p m) ≤ (m : Int) * colSum (fun r => sq (f r)) t p m := by
  have small (n : Nat) :
      -(colSum (fun r => sq (f r)) t p n) ≤ colSum f t p n ∧
        colSum f t p n ≤ colSum (fun r => sq (f r)) t p n := by
    induction n with
    | zero => simp [colSum,total]
    | succ n ih =>
      have w := h (t+p*n)
      have w' : -(sq (f (t+p*n))) ≤ f (t+p*n) ∧ f (t+p*n) ≤ sq (f (t+p*n)) := by
        generalize f (t+p*n) = z at *
        rcases (show z = -1 ∨ z = 0 ∨ z = 1 by omega) with rfl | rfl | rfl <;> decide
      simp only [colSum,total] at ih ⊢
      omega
  have r := small m
  obtain ⟨l,u⟩ := bound_total (f:=fun j => f (t+p*j)) (fun j => h _) m
  change -(m:Int) ≤ colSum f t p m at l
  change colSum f t p m ≤ (m:Int) at u
  generalize colSum f t p m = x at *
  generalize colSum (fun r => sq (f r)) t p m = y at *
  by_cases hx : 0 ≤ x
  · exact Int.le_trans (Int.mul_le_mul_of_nonneg_right u hx)
      (Int.mul_le_mul_of_nonneg_left r.2 (Int.natCast_nonneg m))
  · rw [show sq x = (-x)*(-x) by unfold sq; grind]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right (show -x ≤ (m:Int) by omega)
      (by omega)) (Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg m))

private theorem total_factor (k : Int) (f : Nat → Int) (n : Nat) :
    total (fun i => k * f i) n = k * total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,total,Int.mul_add]

private theorem fine_holds (e a K M : Nat) :
    level (paired e) a K M K ≤ ((2^K*M : Nat) : Int) * holds e a (2^K*M) := by
  have h (r : Nat) : -1 ≤ paired e r ∧ paired e r ≤ 1 := by
    unfold paired
    cases Rule30Prize.center (2*r+e) <;> cases Rule30Prize.center (2*r+e+1) <;> decide
  have ht := totals_le (fun i => col_price h (a+i) (2^K) M) (2^K)
  rw [total_factor, col_cover] at ht
  have price : total (fun i => sq (paired e (a+i))) (2^K*M) = holds e a (2^K*M) := by
    apply total_eq
    intro i
    unfold paired
    cases Rule30Prize.center (2*(a+i)+e) <;>
      cases Rule30Prize.center (2*(a+i)+e+1) <;> decide
  rw [price] at ht
  simp only [level,Nat.sub_self,Nat.pow_zero,Nat.one_mul,energy,
    Int.natCast_mul,Int.mul_assoc]
  exact Int.mul_le_mul_of_nonneg_left ht (Int.natCast_nonneg _)

/-- Divide by N² for N = 2^K M > 0. The old mean squares and squared
bias together cost at most the fraction of pairs that do not change colour. -/
theorem hold_budget {xs : List Cut} {e K : Nat} (hv : Valid e xs)
    (hk : ∀ c ∈ xs, c.2 < K) :
    ∃ T : Nat, ∀ a, T ≤ a → ∀ M : Nat,
      sq (excess e a K M) + spent e a K M xs ≤
        ((2^K * M : Nat) : Int) * holds e a (2^K*M) := by
  obtain ⟨T,ht⟩ := settled hv
  refine ⟨T,?_⟩
  intro a ha M
  rw [← zero_level]
  exact Int.le_trans (telescope hv (fun c hc => ⟨Nat.le_trans (ht c hc).1 ha,
    fun r hr => (ht c hc).2 r (Nat.le_trans ha hr)⟩) K (Nat.le_refl _) hk)
    (fine_holds e a K M)

/-- A simultaneous obstruction on arbitrarily many actual cuts on the
same parity, with no conjecture about the position of later doublings. -/
theorem seed_budget :
    ∃ e < 2, ∀ B m : Nat, ∃ (xs : List Cut) (K T : Nat),
      xs.length = m ∧ Valid e xs ∧
      (∀ c ∈ xs, B < c.1 ∧ c.1 ≤ T ∧ c.2 < K) ∧
      ∀ a, T ≤ a → ∀ M : Nat,
        sq (excess e a K M) + spent e a K M xs ≤
          ((2^K * M : Nat) : Int) * holds e a (2^K*M) ∧
        ∀ c ∈ xs, sq (excess e a K M) ≤ level (unfinished c e) a K M (c.2+1) := by
  have ex : ∃ e < 2, Supply e := by
    rcases supply_parity with h | h
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
  obtain ⟨e, he, s⟩ := ex
  refine ⟨e,he,?_⟩
  intro B m
  obtain ⟨xs,K,le,hv,hk⟩ := choose_cuts s B m
  obtain ⟨T, ht, result⟩ := phase_budget (K:=K) hv (fun c hc => (hk c hc).2.2)
  obtain ⟨T',refined⟩ := hold_budget (K:=K) hv (fun c hc => (hk c hc).2.2)
  refine ⟨xs,K,max T T',le,hv,fun c hc => ⟨(hk c hc).1,?_,(hk c hc).2.2⟩,?_⟩
  · exact Nat.le_trans (ht c hc) (Nat.le_max_left _ _)
  · intro a ha M
    exact ⟨refined a (by omega) M,(result a (by omega) M).2⟩

end Ruliology.CellularAutomata.Rule30PassagePhases
