module

public import Ruliology.CellularAutomata.Rule30Jen

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30HybridNinety.TailNinety
open Ruliology.CellularAutomata.Rule30Jen (EventuallyPeriodic periodic_mul pigeonhole)

/-- Sites strictly east of the interface obey Rule 90. Site zero is driven. -/
def EastStep (z : Nat → Nat → Bool) : Prop :=
  ∀ t i, z (t+1) (i+1) = xor (z t i) (z t (i+2))

private theorem jump {z} (law : EastStep z) (k t i : Nat) :
    z (t+2^k) (i+2^k) = xor (z t i) (z t (i+2*2^k)) := by
  induction k generalizing t i with
  | zero => simpa using law t i
  | succ k ih =>
    rw [Nat.pow_succ]
    let r := 2^k
    change z (t+r*2) (i+r*2) = xor (z t i) (z t (i+2*(r*2)))
    rw [show t+r*2=t+r+r by omega, show i+r*2=i+r+r by omega, ih (t+r) (i+r)]
    rw [ih t i, show i+r+2*2^k=(i+2*r)+r by dsimp [r]; omega, ih t (i+2*r)]
    rw [show i+2*r+2*2^k=i+2*(r*2) by dsimp [r]; omega]
    cases z t i <;> cases z t (i+2*2^k) <;> cases z t (i+2*(r*2)) <;> rfl

/-- With zero boundary, the effect at site 1 of a finite initial
difference vanishes between successive dyadic arrival bands. -/
theorem finite_difference_quiet {z} (law : EastStep z)
    (boundary : ∀ t, z t 0 = false) {B : Nat} (initial : ∀ i, B ≤ i → z 0 i = false)
    {j t : Nat} (lo : 2^j ≤ t+1) (hi : t+1+B ≤ 2^(j+1)) : z t 1 = false := by
  have outside (s : Nat) : ∀ i, B+s ≤ i → z s i = false := by
    induction s with
    | zero => simpa using initial
    | succ s ih =>
      intro i fit
      obtain ⟨i,rfl⟩ : ∃ u, i=u+1 := ⟨i-1,by omega⟩
      rw [law, ih i (by omega), ih (i+2) (by omega)]; rfl
  have remainder : ∀ k, 2^k ≤ t+1 → z t 1 = z (t+1-2^k) (2^k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro enough
      have pos := Nat.two_pow_pos k
      rw [Nat.pow_succ] at enough ⊢
      let u := t+1-2^k*2
      have hop := jump law k u 0
      simp only [Nat.zero_add, boundary, Bool.false_xor] at hop
      rw [ih (by omega), show t+1-2^k = u+2^k by dsimp [u]; omega, hop, Nat.mul_comm 2]
  rw [remainder j lo, outside _ _ (by rw [Nat.pow_succ] at hi; omega)]

/-- Match the whole far-east tails at two times separated by a multiple of
the proposed centre period. In coordinates D+t+i each row stays q-periodic
and evolves from its own tail by XOR at offsets 0 and 2. -/
private theorem match_tails {z} (law : EastStep z)
    (tail : EventuallyPeriodic (z 0)) {p T : Nat} (hp : 0 < p) :
    ∃ S P k B, T ≤ S ∧ 0 < P ∧ P = k*p ∧
      ∀ i, B ≤ i → z (S+P) i = z S i := by
  obtain ⟨D,q,hq,initial⟩ := tail
  let f := fun t i => z t (D+t+i)
  have space (t : Nat) : ∀ i, f t (i+q) = f t i := by
    induction t with
    | zero =>
      intro i
      simpa only [f, Nat.add_zero, Nat.zero_add, Nat.add_assoc] using initial (D+i) (by omega)
    | succ t ih =>
      intro i
      have update (x : Nat) : f (t+1) x = xor (f t x) (f t (x+2)) := by
        dsimp [f]
        simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using law t (D+t+x)
      rw [update, update, ih, show i+q+2 = (i+2)+q by omega, ih]
  let A := fun m => T+m*(p*q)
  let word := fun m => (List.range q).map (f (A m))
  obtain ⟨m,n,hmn,_,eq⟩ := pigeonhole q word (by simp [word])
  have atSlot (i : Nat) (hi : i<q) : f (A m) i = f (A n) i := by
    have h := congrArg (fun l : List Bool => l.getD i false) eq
    simpa only [word, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some] using h
  have wrap (s x : Nat) : f s x = f s (x%q) := by
    have e := periodic_mul (f:=f s) (T:=0) (P:=q) (fun i _ => space s i) (x/q) (x%q) (by omega)
    rwa [Nat.mul_comm (x/q), Nat.mod_add_div] at e
  let P := (n-m)*(p*q)
  have shift : A n = A m+P := by
    dsimp [A,P]; rw [Nat.sub_mul]; have := Nat.mul_le_mul_right (p*q) (show m ≤ n by omega); omega
  have pp : 0 < P := Nat.mul_pos (by omega) (Nat.mul_pos hp hq)
  refine ⟨A m,P,(n-m)*q,D+A n,by dsimp [A]; omega,pp,by simp [P,Nat.mul_assoc,Nat.mul_comm],?_⟩
  intro i hi
  let x := i-(D+A n)
  have late : D+A n+x = i := by dsimp [x]; omega
  have early : D+A m+(x+((n-m)*p)*q) = i := by
    rw [Nat.mul_assoc]
    change D+A m+(x+P)=i
    omega
  rw [←shift, ←late]
  change f (A n) x = _
  rw [wrap (A n), ←atSlot _ (Nat.mod_lt _ hq), ←wrap (A m) x]
  have per := periodic_mul (f:=f (A m)) (T:=0) (P:=q) (fun i _ => space (A m) i) ((n-m)*p) x (by omega)
  rw [←per]
  change z (A m) (D+A m+(x+((n-m)*p)*q)) = _
  rw [early,late]

def Window (h : Nat → Int → Bool) (i : Int) (a b p : Nat) : Prop :=
  ∀ t, a ≤ t → t+p < b → h (t+p) i = h t i

/-- Any eventually spatially periodic initial east forces quiet windows of
bounded deficit from doubling, assuming a temporally periodic centre.
The wind-up, phase and spatial period of the east are unrestricted. -/
theorem periodic_tail_windows {h : Nat → Int → Bool}
    (law : EastStep (fun t i => h t (i:Int)))
    (tail : EventuallyPeriodic (fun i : Nat => h 0 (i:Int)))
    (centre : EventuallyPeriodic (fun t => h t 0)) :
    ∃ p M, 0<p ∧ ∀ N, ∃ a b, N≤a ∧ 2*a≤b+M ∧ Window h 0 a b p ∧ Window h 1 a b p := by
  obtain ⟨T,p,hp,c⟩ := centre
  obtain ⟨S,P,k,B,hS,hP,period,matchB⟩ := match_tails law tail (T:=T) hp
  have cp (t : Nat) (ht : T ≤ t) : h (t+P) 0 = h t 0 := by
    rw [period]; exact periodic_mul (f:=fun s => h s 0) (P:=p) c k t ht
  let d := fun (t i : Nat) => xor (h (S+t+P) (i:Int)) (h (S+t) (i:Int))
  have dl : EastStep d := by
    intro t i
    dsimp [d]
    rw [show S+(t+1)+P=S+t+P+1 by omega, show S+(t+1)=S+t+1 by omega]
    have l := law (S+t+P) i
    have r := law (S+t) i
    dsimp at l r
    rw [l,r]
    generalize h (S+t+P) (i:Int) = x
    generalize h (S+t+P) ((i:Int)+2) = y
    generalize h (S+t) (i:Int) = u
    generalize h (S+t) ((i:Int)+2) = v
    cases x <;> cases y <;> cases u <;> cases v <;> rfl
  have bc (t : Nat) : d t 0 = false := by simp [d,cp (S+t) (by omega)]
  have finite (i : Nat) (hi : B ≤ i) : d 0 i = false := by simp [d,matchB i hi]
  refine ⟨P,S+B,hP,?_⟩
  intro N
  let j := N+B+1
  let R := 2^j
  have big : j<R := Nat.lt_two_pow_self
  refine ⟨S+R-1,S+2*R-B,by dsimp [j] at big; omega,by dsimp [j] at big; omega,?_,?_⟩
  · intro t lo hi; exact cp t (by dsimp [j] at big; omega)
  · intro t lo hi
    have off := finite_difference_quiet dl bc finite (j:=j) (t:=t-S)
      (by change R ≤ _; dsimp [j] at big; omega)
      (by rw [Nat.pow_succ]; change _ ≤ R*2; dsimp [j] at big; omega)
    dsimp [d] at off
    rw [show S+(t-S)=t by dsimp [j] at big; omega] at off
    simpa using off

end Ruliology.CellularAutomata.Rule30HybridNinety.TailNinety
