module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Reading a single temporal step to the west in Rule 30

The source column is black at negative integer times and white afterwards.
Distance is measured westwards from that column. Times in the profile are
relative to its first white cell.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30InterfaceProfile

def odd (d : Nat) : Bool := decide (d % 2 = 1)

@[simp] theorem odd_succ (d : Nat) : odd (d + 1) = !odd d := by
  by_cases hd : d % 2 = 1
  · have hn : (d+1) % 2 ≠ 1 := by omega
    simp [odd, hd, hn]
  · have hn : (d+1) % 2 = 1 := by omega
    simp [odd, hd, hn]

def trace : Nat → Int → Bool
  | 0, t => decide (t < 0)
  | 1, t => decide (t = -1 ∨ 1 ≤ t)
  | d + 2, t => xor (trace (d+1) (t+1)) (trace (d+1) t || trace d t)

theorem early : ∀ (d : Nat) (t : Int), t < -(d : Int) → trace d t = !odd d
  | 0, t, h => by simp [trace, odd, show t < 0 by omega]
  | 1, t, h => by simp [trace, odd, show ¬(t = -1 ∨ 1 ≤ t) by omega]
  | d+2, t, h => by
    rw [trace, early (d+1) (t+1) (by omega), early (d+1) t (by omega),
        early d t (by omega)]
    simp only [show d+2 = (d+1)+1 by omega, odd_succ]
    cases odd d <;> rfl

theorem birth : ∀ d : Nat, trace d (-(d : Int)) = odd d
  | 0 => by decide
  | 1 => by decide
  | d+2 => by
    rw [trace, show -((d+2 : Nat) : Int) + 1 = -((d+1 : Nat) : Int) by omega,
        birth (d+1), early (d+1) _ (by omega), early d _ (by omega)]
    simp only [show d+2 = (d+1)+1 by omega, odd_succ]
    cases odd d <;> rfl

theorem second : ∀ d : Nat, trace d (1-(d : Int)) = decide (2 ≤ d % 4)
  | 0 => by decide
  | 1 => by decide
  | d+2 => by
    rw [trace, show 1-((d+2 : Nat) : Int)+1 = 1-((d+1 : Nat) : Int) by omega,
        second (d+1), show 1-((d+2 : Nat) : Int) = -((d+1 : Nat) : Int) by omega,
        birth (d+1), early d _ (by omega), odd_succ]
    unfold odd
    by_cases h : d % 2 = 1 <;> by_cases u : 2 ≤ (d+1) % 4 <;>
        by_cases v : 2 ≤ (d+2) % 4 <;> simp [h,u,v] <;> omega

theorem terminal : ∀ (d : Nat) (t : Int), 1 ≤ t → trace d t = odd d
  | 0, t, h => by simp [trace, odd, show ¬t<0 by omega]
  | 1, t, h => by simp [trace, odd, h]
  | d+2, t, h => by
    rw [trace, terminal (d+1) (t+1) (by omega), terminal (d+1) t h, terminal d t h]
    simp only [show d+2 = (d+1)+1 by omega, odd_succ]
    cases odd d <;> rfl

def Tail (t : Int) (b : Nat) : Prop := ∀ i, b ≤ i → trace i t = odd i

theorem growTail (t : Int) (b : Nat) (ahead : Tail (t+1) b)
    (left : trace b t = odd b) (right : trace (b+1) t = odd (b+1)) : Tail t b := by
  have go : ∀ n, trace (b+n) t = odd (b+n) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      match n with
      | 0 => exact left
      | 1 => exact right
      | j+2 =>
        change trace ((b+j)+2) t = odd ((b+j)+2)
        have hmid : trace (b+j+1) t = odd (b+j+1) := by
          simpa [Nat.add_assoc] using ih (j+1) (by omega)
        rw [trace, ahead _ (by omega), hmid, ih j (by omega)]
        simp only [show b+j+2 = (b+j+1)+1 by omega, odd_succ]
        cases odd (b+j) <;> rfl
  intro i hi
  simpa [show b+(i-b)=i by omega] using go (i-b)

theorem tailZero : Tail 0 3 :=
  growTail 0 3 (fun i _ => terminal i 1 (by decide)) (by decide) (by decide)

theorem tailNegOne : Tail (-1) 7 :=
  growTail (-1) 7 (fun i hi => tailZero i (by omega)) (by decide) (by decide)

theorem tailNegTwo : Tail (-2) 11 :=
  growTail (-2) 11 (fun i hi => tailNegOne i (by omega)) (by decide) (by decide)

def window (t : Int) : Nat → Nat → List Bool
  | _, 0 => []
  | b, n+1 => trace b t :: window t (b+1) n

def predecessor (left middle : Bool) : List Bool → List Bool
  | [] => []
  | y :: ys =>
    let next := xor y (middle || left)
    next :: predecessor middle next ys

theorem windowPred (t : Int) (b n : Nat) :
    window t (b+2) n =
      predecessor (trace b t) (trace (b+1) t) (window (t+1) (b+1) n) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    change trace (b+2) t :: window t (b+3) n = _
    rw [ih (b+1)]
    rfl

def code : Bool → List Bool
  | false => [false,true,false,true,true,true,false,false,false,true]
  | true => [false,false,true,true,true,true,false,false,false,true]

theorem table : ∀ p l r : Bool, ∃ q : Bool,
    (predecessor l r (code p ++ [true,false,true,false,true])).drop 3 =
      code q ++ [true,false] := by decide

def phaseTime (m : Nat) : Int := -2 - (m : Int)

theorem wall : ∀ m : Nat, (∃ p, window (phaseTime m) (4*m+1) 10 = code p) ∧
    Tail (phaseTime m) (4*m+11)
  | 0 => ⟨by decide, tailNegTwo⟩
  | m+1 => by
    obtain ⟨⟨p, hp⟩, ht⟩ := wall m
    let b := 4*m
    let t := phaseTime (m+1)
    have step : t+1 = phaseTime m := by dsimp [t,phaseTime]; omega
    unfold Tail at ht
    have five : window (phaseTime m) (b+11) 5 = [true,false,true,false,true] := by
      simp (disch := omega) [window, b, ht, odd, Nat.add_mod, Nat.mul_mod]
    have fifteen : window (t+1) (b+1) 15 =
        code p ++ [true,false,true,false,true] := by
      rw [step]
      change window (phaseTime m) (b+1) 10 ++ window (phaseTime m) (b+11) 5 = _
      rw [five, hp]
    have eqn := congrArg (List.drop 3) (windowPred t b 15)
    rw [fifteen] at eqn
    obtain ⟨q, hq⟩ := table p (trace b t) (trace (b+1) t)
    rw [hq] at eqn
    change window t (b+5) 12 = code q ++ [true,false] at eqn
    have ten := congrArg (List.take 10) eqn
    have pair := congrArg (List.drop 10) eqn
    have codeTake : (code q ++ [true,false]).take 10 = code q := by cases q <;> rfl
    have codeDrop : (code q ++ [true,false]).drop 10 = [true,false] := by cases q <;> rfl
    rw [codeTake] at ten
    rw [codeDrop] at pair
    change window t (b+5) 10 = code q at ten
    change [trace (b+15) t, trace (b+16) t] = [true,false] at pair
    simp only [List.cons.injEq, and_true] at pair
    have stable : Tail t (b+15) := by
      apply growTail
      · intro i hi
        rw [step]
        apply ht
        dsimp [b] at hi
        omega
      · simpa [b,odd,Nat.add_mod,Nat.mul_mod] using pair.1
      · simpa [b,odd,Nat.add_mod,Nat.mul_mod] using pair.2
    have e1 : 4*(m+1)+1 = b+5 := by dsimp [b]; omega
    have e2 : 4*(m+1)+11 = b+15 := by dsimp [b]; omega
    rw [e1,e2]
    exact ⟨⟨q,ten⟩,stable⟩

theorem wallBits (m : Nat) :
    trace (4*m+4) (phaseTime m) = true ∧
    trace (4*m+7) (phaseTime m) = false ∧
    trace (4*m+8) (phaseTime m) = false ∧
    trace (4*m+9) (phaseTime m) = false ∧
    trace (4*m+10) (phaseTime m) = true := by
  obtain ⟨p,h⟩ := (wall m).1
  cases p <;> simp only [window,code,List.cons.injEq,and_true] at h <;>
    exact ⟨h.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2⟩

/-- Last time at which the observed column differs from its final value. -/
def lastTime (d : Nat) : Int :=
  -((d/4 : Nat) : Int) - (if d%4=0 ∨ d%4=3 then 1 else 0)

theorem lastHit (d : Nat) : trace d (lastTime d) = !odd d := by
  by_cases small : d < 7
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · have hi : lastTime d ≤ -2 := by unfold lastTime; split <;> omega
    let m := (-2-lastTime d).toNat
    have eqt : lastTime d = phaseTime m := by dsimp [m,phaseTime]; omega
    have choices : d=4*m+4 ∨ d=4*m+7 ∨ d=4*m+9 ∨ d=4*m+10 := by
      unfold lastTime phaseTime at eqt
      split at eqt <;> omega
    rw [eqt]
    obtain ⟨h4,h7,_,h9,h10⟩ := wallBits m
    rcases choices with e|e|e|e <;> rw [e] <;>
      simp [odd,Nat.add_mod,Nat.mul_mod,h4,h7,h9,h10]

theorem afterLast (d : Nat) (t : Int) (h : lastTime d < t) : trace d t = odd d := by
  by_cases future : 1 ≤ t
  · exact terminal d t future
  by_cases zero : t=0
  · subst t
    by_cases large : 3 ≤ d
    · exact tailZero d large
    · have : d=0 ∨ d=1 ∨ d=2 := by omega
      rcases this with rfl|rfl|rfl <;> first | decide | exfalso; revert h; decide
  by_cases neg : t= -1
  · subst t
    by_cases large : 7 ≤ d
    · exact tailNegOne d large
    · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first | decide | exfalso; revert h; decide
  let m := (-2-t).toNat
  have eqt : t = phaseTime m := by dsimp [m,phaseTime]; omega
  rw [eqt] at h ⊢
  have choices : d=4*m+8 ∨ 4*m+11 ≤ d := by
    unfold lastTime phaseTime at h
    split at h <;> omega
  rcases choices with e|e
  · rw [e,(wallBits m).2.2.1]
    simp [odd,Nat.add_mod,Nat.mul_mod]
  · exact (wall m).2 d e

def read (d n : Nat) : Bool := trace d ((n : Int)-(d : Int))

theorem read_separates {k d e : Nat} (hk : 2 ≤ k) (hd : d < k) (he : e < k)
    (same : ∀ n, n < k → read d n = read e n) : d=e := by
  have par : odd d = odd e := by simpa [read,birth] using same 0 (by omega)
  have next : decide (2≤d%4) = decide (2≤e%4) := by simpa [read,second] using same 1 (by omega)
  have rem : d%4=e%4 := by
    unfold odd at par
    by_cases a : d%2=1 <;> by_cases b : e%2=1 <;>
      by_cases c : 2≤d%4 <;> by_cases f : 2≤e%4 <;> simp_all <;> omega
  have ordered {u v : Nat} (lt : u<v) (vk : v<k) (r : u%4=v%4) (p : odd u=odd v)
      (agreement : ∀ n, n<k → read u n = read v n) : False := by
    have later : lastTime u+(u:Int) < lastTime v+(v:Int) := by
      unfold lastTime
      rw [r]
      split <;> omega
    have bounds : 0 ≤ lastTime v+(v:Int) ∧ lastTime v+(v:Int) < (k:Int) := by
      unfold lastTime
      split <;> omega
    let n := (lastTime v+(v:Int)).toNat
    have hn : (n:Int) = lastTime v+(v:Int) := by dsimp [n]; omega
    have hit := agreement n (by omega)
    unfold read at hit
    rw [afterLast u _ (by omega), show (n:Int)-v=lastTime v by omega, lastHit, p] at hit
    cases hv : odd v <;> simp [hv] at hit
  by_cases lt : d<e
  · exact False.elim (ordered lt he rem par same)
  by_cases gt : e<d
  · exact False.elim (ordered gt hd rem.symm par.symm (fun n h => (same n h).symm))
  omega

abbrev Diagram := Nat → Int → Bool

def LeftRule (x : Diagram) : Prop := ∀ t j,
    x t (j-1) = xor (x (t+1) j) (x t j || x t (j+1))

def Switch (x : Diagram) (j : Int) (T H k : Nat) : Prop :=
  (∀ n, n < H → x (T+n) j = true) ∧
  (∀ n, n < k → x (T+H+n) j = false)

def RightAtSwitch (x : Diagram) (j : Int) (T H k : Nat) : Prop :=
  ∀ n, n < k → x (T+H+n) (j+1) = decide (n ≠ 0)

theorem matchProfile (x : Diagram) (law : LeftRule x) (j : Int) (T H k : Nat)
    (sw : Switch x j T H k) (right : RightAtSwitch x j T H k) :
    ∀ d t : Nat, T ≤ t → t+d < T+H+k →
      x t (j-(d:Int)) = trace d ((t:Int)-((T+H : Nat):Int))
  | 0, t, lo, hi => by
    change x t (j-0) = decide ((t:Int)-((T+H:Nat):Int)<0)
    rw [Int.sub_zero]
    by_cases pre : t < T+H
    · have e := sw.1 (t-T) (by omega)
      rw [show T+(t-T)=t by omega] at e
      simp only [show (t:Int)-((T+H:Nat):Int)<0 by omega, decide_true]
      exact e
    · have e := sw.2 (t-(T+H)) (by omega)
      rw [show T+H+(t-(T+H))=t by omega] at e
      simp only [show ¬(t:Int)-((T+H:Nat):Int)<0 by omega, decide_false]
      exact e
  | 1, t, lo, hi => by
    have atT := matchProfile x law j T H k sw right 0 t lo (by omega)
    have atNext := matchProfile x law j T H k sw right 0 (t+1) (by omega) (by omega)
    change x t (j-0) = decide ((t:Int)-((T+H:Nat):Int)<0) at atT
    change x (t+1) (j-0) = decide (((t+1:Nat):Int)-((T+H:Nat):Int)<0) at atNext
    rw [Int.sub_zero] at atT atNext
    change x t (j-1) = decide ((t:Int)-((T+H:Nat):Int) = -1 ∨
                              1 ≤ (t:Int)-((T+H:Nat):Int))
    rw [law,atNext,atT]
    by_cases pre : t < T+H
    · have black : (t:Int)-((T+H:Nat):Int)<0 := by omega
      by_cases flip : t+1 = T+H
      · have e : (t:Int)-((T+H:Nat):Int) = -1 := by omega
        have no : ¬((t+1:Nat):Int)-((T+H:Nat):Int)<0 := by omega
        have yes : (t:Int)-((T+H:Nat):Int) = -1 ∨ 1≤(t:Int)-((T+H:Nat):Int) := Or.inl e
        simp only [black,no,yes,decide_true,decide_false]
        rfl
      · have a : ((t+1:Nat):Int)-((T+H:Nat):Int)<0 := by omega
        have b : ¬ ((t:Int)-((T+H:Nat):Int) = -1 ∨ 1≤(t:Int)-((T+H:Nat):Int)) := by omega
        simp only [black,a,b,decide_true,decide_false]
        rfl
    · have s := right (t-(T+H)) (by omega)
      rw [show T+H+(t-(T+H))=t by omega] at s
      rw [s]
      have a : ¬ ((t+1:Nat):Int)-((T+H:Nat):Int)<0 := by omega
      have b : ¬ (t:Int)-((T+H:Nat):Int)<0 := by omega
      by_cases first : t=T+H
      · subst t
        simp <;> omega
      · have e : t-(T+H)≠0 := by omega
        have pos : 1≤(t:Int)-((T+H:Nat):Int) := by omega
        have yes : (t:Int)-((T+H:Nat):Int) = -1 ∨ 1≤(t:Int)-((T+H:Nat):Int) := Or.inr pos
        have east : decide (t-(T+H)≠0) = true := decide_eq_true e
        simp only [a,b,east,yes,decide_true,decide_false]
        rfl
  | d+2, t, lo, hi => by
    rw [show j-((d+2:Nat):Int) = (j-((d+1:Nat):Int))-1 by omega, law,
        show j-((d+1:Nat):Int)+1 = j-(d:Int) by omega,
        matchProfile x law j T H k sw right (d+1) (t+1) (by omega) (by omega),
        matchProfile x law j T H k sw right (d+1) t lo (by omega),
        matchProfile x law j T H k sw right d t lo (by omega), trace]
    rw [show ((t+1:Nat):Int)-((T+H:Nat):Int) = ((t:Int)-((T+H:Nat):Int))+1 by omega]

def Eligible (x : Diagram) (p : Int) (k : Nat) :=
  { d : Fin k // ∃ T, Switch x (p+(d.val:Int)) T (2*k) k }

def EqualWindow (x : Diagram) (p : Int) (n a b : Nat) : Prop :=
  ∀ i, i<n → x (a+i) p = x (b+i) p

def WindowsSeparate (x : Diagram) (p : Int) (k : Nat) : Prop :=
  ∃ start : Eligible x p k × Fin k → Nat, ∀ a b,
    EqualWindow x p (2*k) (start a) (start b) → a=b

theorem aligned (x : Diagram) (p : Int) (k : Nat) (hk : 2≤k)
    (start : Eligible x p k × Fin k → Nat)
    (before : ∀ (a : Eligible x p k × Fin k) n, n<a.2.val+1 →
      x (start a+n) p = !odd a.1.val.val)
    (after : ∀ (a : Eligible x p k × Fin k) n, n<k →
      x (start a+(a.2.val+1+n)) p = read a.1.val.val n) :
    WindowsSeparate x p k := by
  refine ⟨start,?_⟩
  intro a b same
  have aB := before a 0 (by omega)
  have bB := before b 0 (by omega)
  have eq0 := same 0 (by omega)
  rw [aB,bB] at eq0
  have par : odd a.1.val.val = odd b.1.val.val := by simpa using eq0
  have notEarlier (u v : Eligible x p k × Fin k)
      (w : EqualWindow x p (2*k) (start u) (start v))
      (parity : odd u.1.val.val = odd v.1.val.val) : ¬u.2.val<v.2.val := by
    intro lt
    have uBound := u.2.isLt
    have mismatch := w (u.2.val+1) (by omega)
    rw [after u 0 (by omega),before v _ (by omega)] at mismatch
    have startBit (v : Nat) : read v 0 = odd v := by simp [read,birth]
    rw [startBit,parity] at mismatch
    cases hv : odd v.1.val.val <;> simp [hv] at mismatch
  have i : a.2.val=b.2.val := by
    have f := notEarlier a b same par
    have g := notEarlier b a (fun n h => (same n h).symm) par.symm
    omega
  have d : a.1.val.val = b.1.val.val := by
    apply read_separates hk a.1.val.isLt b.1.val.isLt
    intro n hn
    have limit := a.2.isLt
    have e := same (a.2.val+1+n) (by omega)
    rw [after a n hn,i,after b n hn] at e
    exact e
  exact Prod.ext (Subtype.ext (Fin.ext d)) (Fin.ext i)

/-- Each observed switch contributes k pairwise distinguishable windows. -/
theorem of_reset (x : Diagram) (law : LeftRule x) (p : Int) (k : Nat) (hk : 2≤k)
    (reset : ∀ j T, Switch x j T (2*k) k → RightAtSwitch x j T (2*k) k) :
    WindowsSeparate x p k := by
  classical
  let onset (d : Eligible x p k) := Classical.choose d.property
  let start (a : Eligible x p k × Fin k) :=
    onset a.1 + 2*k - a.1.val.val - (a.2.val+1)
  have sample (a : Eligible x p k × Fin k) (n : Nat) (hn : n < a.2.val+1+k) :
      x (start a+n) p =
        trace a.1.val.val (((start a+n:Nat):Int)-((onset a.1+2*k:Nat):Int)) := by
    have hd := a.1.val.isLt
    have hi := a.2.isLt
    have sw : Switch x (p+(a.1.val.val:Int)) (onset a.1) (2*k) k :=
      Classical.choose_spec a.1.property
    have e := matchProfile x law _ _ _ _ sw (reset _ _ sw) a.1.val.val (start a+n)
      (by dsimp [start]; omega) (by dsimp [start]; omega)
    simpa using e
  apply aligned x p k hk start
  · intro a n hn
    rw [sample a n (by omega)]
    apply early
    have hd := a.1.val.isLt
    have hi := a.2.isLt
    dsimp [start]
    omega
  · intro a n hn
    rw [sample a (a.2.val+1+n) (by omega)]
    unfold read
    congr 1
    have hd := a.1.val.isLt
    have hi := a.2.isLt
    dsimp [start]
    omega

theorem visible_switch (x : Diagram) (law : LeftRule x) (p : Int) (k : Nat)
    (d : Eligible x p k)
    (reset : ∀ j T, Switch x j T (2*k) k → RightAtSwitch x j T (2*k) k) :
    ∃ A : Nat, (∀ v, v<k → x (A+v) p = !odd d.val.val) ∧ x (A+k) p = odd d.val.val := by
  obtain ⟨T,sw⟩ := d.property
  let A := T+k-d.val.val
  have hd := d.val.isLt
  have eqn (v : Nat) (hv : v≤k) :
      x (A+v) p = trace d.val.val (((A+v:Nat):Int)-((T+2*k:Nat):Int)) := by
    have e := matchProfile x law _ _ _ _ sw (reset _ _ sw) d.val.val (A+v)
      (by dsimp [A]; omega) (by dsimp [A]; omega)
    simpa using e
  refine ⟨A,?_,?_⟩
  · intro v hv
    rw [eqn v (by omega)]
    apply early
    dsimp [A]
    omega
  · rw [eqn k (by omega)]
    have dt : ((A+k:Nat):Int)-((T+2*k:Nat):Int) = -(d.val.val:Int) := by dsimp [A]; omega
    rw [dt,birth]

end Ruliology.CellularAutomata.Rule30InterfaceProfile
