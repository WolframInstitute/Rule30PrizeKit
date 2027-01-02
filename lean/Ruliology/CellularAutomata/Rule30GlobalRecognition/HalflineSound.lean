module

public import Ruliology.CellularAutomata.Rule30GlobalRecognition.HalflineCheck
public import Ruliology.CellularAutomata.Rule30GlobalRecognition.HalflineInvariant
public import Ruliology.CellularAutomata.Rule30GlobalRecognition.TagRepresentative

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GlobalRecognition

namespace HalflineSound
open HalflineCheck
open GlobalRecognition (evolve ruleBit)
open HalflineInvariant (window)

def encode (a b : Bool) : Nat := a.toNat+2*b.toNat
private theorem enc_mod (a b : Bool) : encode a b % 2 = a.toNat := by cases a <;> cases b <;> decide
private theorem enc_div (a b : Bool) : encode a b / 2 = b.toNat := by cases a <;> cases b <;> decide
private theorem enc_lt (a b : Bool) : encode a b < 4 := by cases a <;> cases b <;> decide
private theorem enc_same (a : Bool) : encode a a=0 ∨ encode a a=3 := by cases a <;> decide

def axisTick (r a b : Nat) : Nat := let s:=F r (b/2) (a%2) (b%2); s+2*s

private theorem tick_enc (r : Nat) (a A b B c C : Bool) :
    pairTick r (encode a A) (encode b B) (encode c C) = encode (ruleBit r a b c) (ruleBit r C B A) := by
  simp only [pairTick,enc_mod,enc_div,F,ruleBit]
  rfl

private theorem axis_enc (r : Nat) (a b B : Bool) :
    axisTick r (encode a a) (encode b B) = encode (ruleBit r B a b) (ruleBit r B a b) := by
  simp only [axisTick,enc_mod,enc_div,F,ruleBit]
  rfl

private theorem pair_dyn (r t x : Nat) : pairCell r (t+1) (x+1) =
    pairTick r (pairCell r t x) (pairCell r t (x+1)) (pairCell r t (x+2)) := by
  change encode (evolve r (t+1) (Int.ofNat (x+1))) (evolve r (t+1) (-Int.ofNat (x+1))) = _
  rw [show pairCell r t x = encode (evolve r t (Int.ofNat x)) (evolve r t (-Int.ofNat x)) from rfl]
  rw [show pairCell r t (x+1) = encode (evolve r t (Int.ofNat (x+1))) (evolve r t (-Int.ofNat (x+1))) from rfl]
  rw [show pairCell r t (x+2) = encode (evolve r t (Int.ofNat (x+2))) (evolve r t (-Int.ofNat (x+2))) from rfl]
  rw [tick_enc]
  simp only [GlobalRecognition.evolve,GlobalRecognition.next,Int.ofNat_eq_natCast, Int.natCast_add]
  congr 1 <;> congr 1 <;> congr 1 <;> omega

private theorem pair_axis (r t : Nat) : pairCell r (t+1) 0 = axisTick r (pairCell r t 0) (pairCell r t 1) := by
  change encode (evolve r (t+1) 0) (evolve r (t+1) 0) = axisTick r (encode (evolve r t 0) (evolve r t 0)) (encode (evolve r t 1) (evolve r t (-1)))
  rw [axis_enc]
  simp only [GlobalRecognition.evolve,GlobalRecognition.next,Int.zero_sub,Int.zero_add]

private theorem adv_eq (r : Nat) (z : List Nat) :
    HalflineInvariant.advance (pairTick r) z = advance r z := by
  induction z with
  | nil => rfl
  | cons a tail ih =>
    cases tail with
    | nil => rfl
    | cons b rest =>
      cases rest with
      | nil => rfl
      | cons c rest => simp only [HalflineInvariant.advance,advance,ih]

private theorem boundary_eq (r : Nat) (z : List Nat) :
    HalflineInvariant.boundary (pairTick r) (axisTick r) z = atBoundary r z := by
  cases z with
  | nil => rfl
  | cons a tail =>
    cases tail with
    | nil => rfl
    | cons b rest => simp only [HalflineInvariant.boundary,atBoundary,axisTick,adv_eq]

/-- Outside a radius-t cone from the seed, the row is spatially uniform. -/
def background (r : Nat) : Nat → Bool
  | 0 => false
  | t+1 => ruleBit r (background r t) (background r t) (background r t)

theorem outside_cone (r t : Nat) (x : Int) (h : (t:Int)<x ∨ x < -(t:Int)) : evolve r t x=background r t := by
  induction t generalizing x with
  | zero =>
    simp only [GlobalRecognition.evolve,GlobalRecognition.seed,background]
    exact decide_eq_false (by omega)
  | succ t ih =>
    simp only [GlobalRecognition.evolve,GlobalRecognition.next,background]
    rw [ih (x-1) (by omega),ih x (by omega),ih (x+1) (by omega)]

private theorem pair_far (r t x : Nat) (h:x>t) : pairCell r t x=encode (background r t) (background r t) := by
  change encode (evolve r t (Int.ofNat x)) (evolve r t (-Int.ofNat x)) = _
  rw [outside_cone r t _ (by rw [Int.ofNat_eq_natCast];omega),outside_cone r t _ (by rw [Int.ofNat_eq_natCast];omega)]

private theorem tag_eq {c : Cert} {x y : Nat} (h : TagRepresentative.tag c.R c.M x=TagRepresentative.tag c.R c.M y) : tag c x=tag c y := h

private theorem phase_allowed (c : Cert) (p x : Nat) : allowed c (p%c.word.length) x=allowed c p x := by
  simp only [allowed,Nat.mod_mod]
private theorem phase_next (c : Cert) (p x : Nat) : allowed c (p%c.word.length+1) x=allowed c (p+1) x := by
  simp only [allowed,Nat.mod_add_mod]

private theorem allowed_tag (c : Cert) (p x y : Nat) (h : tag c x=tag c y) : allowed c p x=allowed c p y := by simp only [allowed,h]

private theorem base_all (c : Cert) (h : CertificateValid c) : ∀ x, baseWord c x ∈ allowed c 0 x := by
  intro x
  by_cases hx : x≤baseLimit c
  · exact h.base x hx
  · let B:=max (c.onset+1) c.R
    have hxB : x>B := by dsimp [baseLimit,B] at *; omega
    obtain ⟨y,hby,hy,htag⟩ := TagRepresentative.base_representative c.R c.M B x h.wellformed.M_pos (by dsimp [B];omega) hxB
    have hy' : y≤baseLimit c := hy
    have hxb : x>c.onset := by dsimp [B] at hxB;omega
    have hyb : y>c.onset := by dsimp [B] at hby;omega
    have heq : baseWord c x=baseWord c y := by
      unfold baseWord
      apply List.map_congr_left
      intro i hi
      rw [pair_far c.r c.onset (x+i) (by omega),pair_far c.r c.onset (y+i) (by omega)]
    rw [heq,allowed_tag c 0 x y (tag_eq htag.symm)]
    exact h.base y hy'

private theorem interior_all (c : Cert) (h : CertificateValid c) (p x : Nat) (hx:1≤x) : InteriorClosedAt c p x := by
  let q:=p%c.word.length
  have hq : q<c.word.length := Nat.mod_lt _ h.wellformed.word_pos
  obtain ⟨y,hy,hy',h0,h1,h2⟩ := TagRepresentative.representative c.R c.M x h.wellformed.M_pos hx
  intro w a b hw ha hb hm hr
  have hw' : w∈allowed c q (y-1) := by rw [phase_allowed,allowed_tag c p (y-1) (x-1) (tag_eq h0)]; exact hw
  have hm' : w.drop 1++[a]∈allowed c q y := by rw [phase_allowed,allowed_tag c p y x (tag_eq h1)];exact hm
  have hr' : (w++[a]).drop 2++[b]∈allowed c q (y+1) := by rw [phase_allowed,allowed_tag c p (y+1) (x+1) (tag_eq h2)];exact hr
  have hh := h.interior q hq y hy hy' w a b hw' ha hb hm' hr'
  rw [phase_next,allowed_tag c (p+1) y x (tag_eq h1)] at hh
  exact hh

private theorem boundary_all (c : Cert) (h : CertificateValid c) (p : Nat) : BoundaryClosedAt c p := by
  let q:=p%c.word.length
  have hq : q<c.word.length := Nat.mod_lt _ h.wellformed.word_pos
  intro w a hw hh ha hs
  have hw' : w∈allowed c q 0 := by rw [phase_allowed];exact hw
  have hs' : w.drop 1++[a]∈allowed c q 1 := by rw [phase_allowed];exact hs
  have h' := h.boundary q hq w a hw' hh ha hs'
  rw [phase_next] at h'
  exact h'

/-- A checked finite certificate entails the stated center value at every
    future time, not merely at a bounded simulation horizon. -/
theorem certified_center (c : Cert) (h : CertificateValid c) (t : Nat) (b : Bool)
    (hb : c.word[t%c.word.length]! = some b) : evolve c.r (c.onset+t) 0 = b := by
  let row := fun t x => pairCell c.r (c.onset+t) x
  let allowed' := fun p x w => w ∈ allowed c p x
  have initial : ∀ x, allowed' 0 x (window (row 0) x c.L) := by
    intro x
    rw [HalflineInvariant.window_range_map]
    exact base_all c h x
  have H := HalflineInvariant.certified_forever row (pairTick c.r) (axisTick c.r) c.L h.wellformed.L_pos
    (fun a => a=0 ∨ a=3) (fun a => a<4) allowed'
    (by intro t x; exact pair_dyn c.r (c.onset+t) x)
    (by intro t; exact pair_axis c.r (c.onset+t))
    (by intro t; exact enc_same (evolve c.r (c.onset+t) 0))
    (by intro t x; exact enc_lt (evolve c.r (c.onset+t) (Int.ofNat x)) (evolve c.r (c.onset+t) (-Int.ofNat x)))
    initial
    (by
      intro t x w a b hw ha hb hm hr
      rw [adv_eq]
      exact interior_all c h t (x+1) (by omega) w a b hw ha hb hm hr)
    (by
      intro t w a hw hhead ha hs
      rw [boundary_eq]
      have hh : w.head! = 0 ∨ w.head! = 3 := hhead
      exact boundary_all c h t w a hw hh ha hs)
  have hwin := H t 0
  have qlt : t%c.word.length<c.word.length := Nat.mod_lt _ h.wellformed.word_pos
  have hw : window (row t) 0 c.L ∈ allowed c (t%c.word.length) 0 := by rw [phase_allowed]; exact hwin
  have hs := h.safe _ qlt b hb _ hw
  have heq : (window (row t) 0 c.L).head! = row t 0 := by
    cases hc : c.L with
    | zero => exact False.elim (by have := h.wellformed.L_pos;omega)
    | succ k => rfl
  rw [heq] at hs
  change encode (evolve c.r (c.onset+t) 0) (evolve c.r (c.onset+t) 0) % 2=b.toNat at hs
  rw [enc_mod] at hs
  cases he : evolve c.r (c.onset+t) 0 <;> cases b <;> simp_all

end HalflineSound

end Ruliology.CellularAutomata.Rule30GlobalRecognition
