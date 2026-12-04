module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Curtis-Hedlund-Lyndon shift characterization, Rule 86 duality, and shift velocity quantization

This module proves the Curtis-Hedlund-Lyndon characterization of shift-commuting
local maps on `Int -> Bool` with canonical table uniqueness and finite-seed extensionality;
proves operator composition closure and sharp minimal locality radius `t` of `evolOp t`;
proves spatial reflection conjugacy to Rule 86 and universal chiral asymmetry (`t >= 1`);
proves unconditional velocity quantization `d = tau` for adjacent-column shift locks;
and establishes the Galilean comoving cocycle.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30CurtisHedlundShift
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
/-! ### 0. Dyadic Window Algebra (`prependBit`, `appendBit`, `windowWord`, & `canonicalSeed`) -/

private theorem div_mod_unique {n d q r : Nat} (hr : r < d) (heq : r + d * q = n) :
    n % d = r ∧ n / d = q := by
  have hd0 : 0 < d := by omega
  have hm := Nat.mod_add_div n d
  have hlt := Nat.mod_lt n hd0
  have hq : n / d = q := by
    refine Classical.byContradiction fun hne => ?_
    by_cases h1 : q < n / d
    · have hm1 := Nat.mul_le_mul_left d (by omega : q + 1 ≤ n / d)
      rw [Nat.mul_add, Nat.mul_one] at hm1; omega
    · have hm2 := Nat.mul_le_mul_left d (by omega : n / d + 1 ≤ q)
      rw [Nat.mul_add, Nat.mul_one] at hm2; omega
  rw [hq] at hm; exact ⟨by omega, hq⟩

theorem prependBit_lt {k : Nat} (b : Bool) (w : Fin (2 ^ k)) : (if b then 2 ^ k else 0) + w.val < 2 ^ (k + 1) := by
  have hw := w.isLt; rw [Nat.pow_succ]; cases b <;> simp <;> omega

def prependBit {k : Nat} (b : Bool) (w : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨(if b then 2 ^ k else 0) + w.val, prependBit_lt b w⟩

theorem appendBit_lt {k : Nat} (w : Fin (2 ^ k)) (b : Bool) : 2 * w.val + (if b then 1 else 0) < 2 ^ (k + 1) := by
  have hw := w.isLt; rw [Nat.pow_succ]; cases b <;> simp <;> omega

def appendBit {k : Nat} (w : Fin (2 ^ k)) (b : Bool) : Fin (2 ^ (k + 1)) :=
  ⟨2 * w.val + (if b then 1 else 0), appendBit_lt w b⟩

def edgeDst {k : Nat} (e : Fin (2 ^ (k + 1))) : Fin (2 ^ k) :=
  ⟨e.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩

def headBit {k : Nat} (e : Fin (2 ^ (k + 1))) : Bool := decide (2 ^ k ≤ e.val)

private theorem headBit_prepend {m : Nat} (b : Bool) (w : Fin (2 ^ m)) : headBit (prependBit b w) = b := by
  dsimp only [headBit, prependBit]; have hw := w.isLt; cases b <;> simp <;> omega

private theorem edgeDst_prepend {m : Nat} (b : Bool) (w : Fin (2 ^ m)) : edgeDst (prependBit b w) = w := by
  apply Fin.ext; dsimp only [edgeDst, prependBit]; have hw := w.isLt
  cases b
  · simp [Nat.mod_eq_of_lt hw]
  · simp only [↓reduceIte]
    exact (div_mod_unique (n := 2 ^ m + w.val) (d := 2 ^ m) (q := 1) (r := w.val) hw (by omega)).1

private theorem prepend_head_edgeDst_nat (m v : Nat) (hv : v < 2 ^ (m + 1)) :
    (if decide (2 ^ m ≤ v) = true then 2 ^ m else 0) + v % 2 ^ m = v := by
  rw [Nat.pow_succ] at hv; have hm := Nat.mod_add_div v (2 ^ m)
  by_cases hb : 2 ^ m ≤ v
  · rw [decide_eq_true hb, ite_eq_left rfl]
    have hq1 : v / 2 ^ m = 1 := by
      rcases hq_eq : v / 2 ^ m with _ | _ | d
      · rw [hq_eq] at hm; have := Nat.mod_lt v (Nat.two_pow_pos m); omega
      · rfl
      · exfalso; rw [hq_eq] at hm; have hmul := Nat.mul_le_mul_left (2 ^ m) (by omega : 2 ≤ d + 1 + 1); omega
    rw [hq1] at hm; omega
  · simp only [decide_eq_false hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact Nat.mod_eq_of_lt (by omega)

private theorem prepend_head_edgeDst {m : Nat} (u : Fin (2 ^ (m + 1))) : prependBit (headBit u) (edgeDst u) = u := by
  apply Fin.ext; dsimp only [prependBit, headBit, edgeDst]; exact prepend_head_edgeDst_nat m u.val u.isLt

def wordBit : {k : Nat} -> Fin (2 ^ k) -> Nat -> Bool
  | 0, _, _ => false
  | _ + 1, w, 0 => headBit w
  | _ + 1, w, j + 1 => wordBit (edgeDst w) j

def windowWord : (k : Nat) -> (Int -> Bool) -> Int -> Fin (2 ^ k)
  | 0, _, _ => ⟨0, by decide⟩
  | k + 1, x, p => prependBit (x p) (windowWord k x (p + 1))

private theorem windowWord_congr : forall (k : Nat) {x y : Int -> Bool} (p : Int),
    (forall j : Int, p ≤ j -> j < p + (k : Int) -> x j = y j) -> windowWord k x p = windowWord k y p
  | 0, _, _, _, _ => rfl
  | k + 1, x, y, p, h => by
    dsimp only [windowWord]
    rw [h p (Int.le_refl p) (by omega), windowWord_congr k (p + 1) (fun j hj1 hj2 => h j (by omega) (by omega))]

private theorem wordBit_windowWord : forall (k : Nat) (x : Int -> Bool) (p : Int) (j : Nat),
    j < k -> wordBit (windowWord k x p) j = x (p + (j : Int))
  | 0, _, _, _, hj => by omega
  | k + 1, x, p, 0, _ => by
    dsimp only [windowWord, wordBit]; rw [headBit_prepend]; congr 1; omega
  | k + 1, x, p, j + 1, hj => by
    dsimp only [windowWord, wordBit]; rw [edgeDst_prepend, wordBit_windowWord k x (p + 1) j (by omega)]
    congr 1; omega

private theorem windowWord_wordBit : forall (k : Nat) (w : Fin (2 ^ k)) (a : Int) (f : Int -> Bool),
    (forall j : Nat, j < k -> f (a + (j : Int)) = wordBit w j) -> windowWord k f a = w
  | 0, w, _, _, _ => Fin.ext (by have := w.isLt; omega)
  | k + 1, w, a, f, h => by
    dsimp only [windowWord]
    have h0 := h 0 (by omega); rw [show a + ((0 : Nat) : Int) = a by omega] at h0; dsimp only [wordBit] at h0
    have hrest := windowWord_wordBit k (edgeDst w) (a + 1) f (fun j hj => by
      have hj1 := h (j + 1) (by omega); dsimp only [wordBit] at hj1
      rwa [show a + ((j + 1 : Nat) : Int) = (a + 1) + (j : Int) by omega] at hj1)
    rw [h0, hrest, prepend_head_edgeDst]

/-! ### 1. Curtis-Hedlund-Lyndon Local-Global Bijection & Finite-Seed Extensionality -/

def shiftCfg (d : Int) (x : Int -> Bool) (i : Int) : Bool := x (i + d)

def ShiftCommutes (G : (Int -> Bool) -> (Int -> Bool)) : Prop :=
  forall (d : Int) (x : Int -> Bool) (i : Int), G (shiftCfg d x) i = shiftCfg d (G x) i

def OriginLocal (r : Nat) (G : (Int -> Bool) -> (Int -> Bool)) : Prop :=
  forall x y : Int -> Bool, (forall j : Int, -(r : Int) ≤ j -> j ≤ (r : Int) -> x j = y j) -> G x 0 = G y 0

def slidingBlock (r : Nat) (k : Fin (2 ^ (2 * r + 1)) -> Bool) (x : Int -> Bool) (i : Int) : Bool :=
  k (windowWord (2 * r + 1) x (i - (r : Int)))

def canonicalSeed (r : Nat) (w : Fin (2 ^ (2 * r + 1))) (j : Int) : Bool :=
  if -(r : Int) ≤ j ∧ j ≤ (r : Int) then wordBit w (j + (r : Int)).toNat else false

private theorem windowWord_shiftCfg : forall (L : Nat) (d : Int) (x : Int -> Bool) (p : Int),
    windowWord L (shiftCfg d x) p = windowWord L x (p + d)
  | 0, _, _, _ => rfl
  | L + 1, d, x, p => by
    dsimp only [windowWord, shiftCfg]
    rw [windowWord_shiftCfg L d x (p + 1), show p + 1 + d = p + d + 1 by omega]

private theorem windowWord_canonicalSeed (r : Nat) (w : Fin (2 ^ (2 * r + 1))) :
    windowWord (2 * r + 1) (canonicalSeed r w) (-(r : Int)) = w := by
  refine windowWord_wordBit (2 * r + 1) w (-(r : Int)) (canonicalSeed r w) (fun j hj => ?_)
  dsimp only [canonicalSeed]
  have hc : -(r : Int) ≤ -(r : Int) + (j : Int) ∧ -(r : Int) + (j : Int) ≤ (r : Int) := ⟨by omega, by omega⟩
  rw [ite_eq_left hc]
  have hidx : (-(r : Int) + (j : Int) + (r : Int)).toNat = j := by omega
  rw [hidx]

/-- The Curtis-Hedlund-Lyndon theorem on `Int -> Bool`: `ShiftCommutes G ∧ OriginLocal r G`
holds if and only if `G = slidingBlock r k` for a unique local rule table `k`, and two
radius-`r` shift-commuting maps agree globally iff they agree at `0` on the `2 ^ (2 * r + 1)`
finite-support cylinder configurations `canonicalSeed r w`. -/
theorem curtis_hedlund_lyndon_bijection (r : Nat) :
    (forall G : (Int -> Bool) -> (Int -> Bool),
      (ShiftCommutes G ∧ OriginLocal r G) ↔
      exists k : Fin (2 ^ (2 * r + 1)) -> Bool, forall (x : Int -> Bool) (i : Int), G x i = slidingBlock r k x i) ∧
    (forall k1 k2 : Fin (2 ^ (2 * r + 1)) -> Bool,
      (forall (x : Int -> Bool) (i : Int), slidingBlock r k1 x i = slidingBlock r k2 x i) ↔ k1 = k2) ∧
    (forall G1 G2 : (Int -> Bool) -> (Int -> Bool),
      ShiftCommutes G1 -> OriginLocal r G1 -> ShiftCommutes G2 -> OriginLocal r G2 ->
      ((forall (x : Int -> Bool) (i : Int), G1 x i = G2 x i) ↔
        forall w : Fin (2 ^ (2 * r + 1)), G1 (canonicalSeed r w) 0 = G2 (canonicalSeed r w) 0)) := by
  have hchl : forall G : (Int -> Bool) -> (Int -> Bool),
      ShiftCommutes G -> OriginLocal r G ->
      forall (x : Int -> Bool) (i : Int), G x i = slidingBlock r (fun w => G (canonicalSeed r w) 0) x i := by
    intro G hsh hloc x i
    have h0 : G x i = G (shiftCfg i x) 0 := by
      have hs := hsh i x 0; dsimp only [shiftCfg] at hs; rw [Int.zero_add] at hs; exact hs.symm
    rw [h0]; dsimp only [slidingBlock]
    let w := windowWord (2 * r + 1) x (i - (r : Int))
    refine hloc (shiftCfg i x) (canonicalSeed r w) (fun j hj1 hj2 => ?_)
    dsimp only [shiftCfg, canonicalSeed]
    rw [ite_eq_left ⟨hj1, hj2⟩]
    let u := (j + (r : Int)).toNat
    have hu_lt : u < 2 * r + 1 := by dsimp only [u]; omega
    have hbit := wordBit_windowWord (2 * r + 1) x (i - (r : Int)) u hu_lt
    dsimp only [w, u]; rw [hbit]; congr 1; omega
  refine ⟨fun G => ⟨fun ⟨hsh, hloc⟩ => ⟨_, hchl G hsh hloc⟩, ?_⟩, fun k1 k2 => ⟨?_, fun h _ _ => by rw [h]⟩, fun G1 G2 hs1 hl1 hs2 hl2 => ⟨fun h w => h _ 0, fun hseed x i => ?_⟩⟩
  · rintro ⟨k, hk⟩; refine ⟨fun d x i => ?_, fun x y hxy => ?_⟩
    · change G (shiftCfg d x) i = G x (i + d); rw [hk (shiftCfg d x) i, hk x (i + d)]; dsimp only [slidingBlock, shiftCfg]
      rw [windowWord_shiftCfg, show i - (r : Int) + d = i + d - (r : Int) by omega]
    · rw [hk, hk]; dsimp only [slidingBlock]; rw [Int.zero_sub]
      congr 1; exact windowWord_congr (2 * r + 1) (-(r : Int)) (fun j hj1 hj2 => hxy j hj1 (by omega))
  · intro hall; funext w
    have hw := hall (canonicalSeed r w) 0
    dsimp only [slidingBlock] at hw; rw [Int.zero_sub] at hw
    rwa [windowWord_canonicalSeed r w] at hw
  · rw [hchl G1 hs1 hl1 x i, hchl G2 hs2 hl2 x i]
    dsimp only [slidingBlock]; exact hseed _

/-! ### 2. Composition Semigroup & Sharp Minimal Locality Radius `t` of Iterated Rule 30 -/

def stepCfg (x : Int -> Bool) (i : Int) : Bool := rule (x (i - 1)) (x i) (x (i + 1))

def evolOp : Nat -> (Int -> Bool) -> (Int -> Bool)
  | 0, x => x
  | t + 1, x => evolOp t (stepCfg x)

def spatialStepWord : (k : Nat) -> Fin (2 ^ (k + 2)) -> Fin (2 ^ k)
  | 0, _ => ⟨0, by decide⟩
  | k + 1, u =>
    let u1 := edgeDst u
    let u2 := edgeDst u1
    prependBit (rule (headBit u) (headBit u1) (headBit u2)) (spatialStepWord k u1)

def coneApex : (t : Nat) -> Fin (2 ^ (2 * t + 1)) -> Bool
  | 0, u => headBit u
  | t + 1, u => coneApex t (spatialStepWord (2 * t + 1) u)

private theorem spatialStepWord_windowWord : forall (k : Nat) (x : Int -> Bool) (p : Int),
    spatialStepWord k (windowWord (k + 2) x p) = windowWord k (stepCfg x) (p + 1)
  | 0, _, _ => Fin.ext (by simp [spatialStepWord, windowWord])
  | k + 1, x, p => by
    change prependBit (rule (headBit (windowWord (k + 3) x p)) (headBit (edgeDst (windowWord (k + 3) x p))) (headBit (edgeDst (edgeDst (windowWord (k + 3) x p)))))
        (spatialStepWord k (edgeDst (windowWord (k + 3) x p))) =
      prependBit (stepCfg x (p + 1)) (windowWord k (stepCfg x) (p + 1 + 1))
    have e1 : edgeDst (windowWord (k + 3) x p) = windowWord (k + 2) x (p + 1) := edgeDst_prepend _ _
    have e2 : edgeDst (windowWord (k + 2) x (p + 1)) = windowWord (k + 1) x (p + 1 + 1) := edgeDst_prepend _ _
    have b0 : headBit (windowWord (k + 3) x p) = x p := headBit_prepend _ _
    have b1 : headBit (windowWord (k + 2) x (p + 1)) = x (p + 1) := headBit_prepend _ _
    have b2 : headBit (windowWord (k + 1) x (p + 1 + 1)) = x (p + 1 + 1) := headBit_prepend _ _
    rw [e1, e2, b0, b1, b2, spatialStepWord_windowWord k x (p + 1)]
    congr 1; dsimp only [stepCfg]; rw [show p + 1 - 1 = p by omega]

theorem evolOp_eq_slidingBlock : forall (t : Nat) (x : Int -> Bool) (i : Int),
    evolOp t x i = slidingBlock t (coneApex t) x i
  | 0, x, i => by
    dsimp only [evolOp, slidingBlock, coneApex, windowWord]; rw [headBit_prepend]; congr 1; omega
  | t + 1, x, i => by
    dsimp only [evolOp]
    rw [evolOp_eq_slidingBlock t (stepCfg x) i]
    dsimp only [slidingBlock, coneApex]
    have hw : spatialStepWord (2 * t + 1) (windowWord (2 * (t + 1) + 1) x (i - ((t + 1 : Nat) : Int))) =
        windowWord (2 * t + 1) (stepCfg x) (i - (t : Int)) := by
      have hlen : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by omega
      have hpos : i - (t : Int) = (i - ((t + 1 : Nat) : Int)) + 1 := by omega
      rw [hpos]; exact spatialStepWord_windowWord (2 * t + 1) x (i - ((t + 1 : Nat) : Int))
    rw [hw]

def flipWest {k : Nat} (u : Fin (2 ^ (k + 1))) : Fin (2 ^ (k + 1)) :=
  prependBit (!headBit u) (edgeDst u)

private theorem rule_not_left (a b c : Bool) : rule (!a) b c = !(rule a b c) := by
  dsimp only [rule]; cases a <;> cases (b || c) <;> rfl

private theorem coneApex_flipWest : forall (t : Nat) (u : Fin (2 ^ (2 * t + 1))),
    coneApex t (flipWest u) = !(coneApex t u)
  | 0, u => by dsimp only [coneApex, flipWest]; rw [headBit_prepend]
  | t + 1, u => by
    have hstep : forall (m : Nat) (v : Fin (2 ^ (m + 3))),
        spatialStepWord (m + 1) (flipWest v) = flipWest (spatialStepWord (m + 1) v) := by
      intro m v; dsimp only [spatialStepWord, flipWest]
      rw [headBit_prepend, edgeDst_prepend, headBit_prepend, edgeDst_prepend, rule_not_left]
    dsimp only [coneApex]; rw [hstep (2 * t) u, coneApex_flipWest t]

def flipSite (p : Int) (x : Int -> Bool) (j : Int) : Bool := if j = p then !(x j) else x j

/-- Closure of shift-commuting local operators under composition with additive radius `r1 + r2`,
exact CHL table identification `evolOp t = slidingBlock t (coneApex t)`, and sharp minimal
radius `t` (`¬ OriginLocal (t - 1) (evolOp t)` for every `t >= 1`). -/
theorem chl_composition_and_sharp_rule30_radius :
    (forall (r1 r2 : Nat) (G1 G2 : (Int -> Bool) -> (Int -> Bool)),
      ShiftCommutes G1 -> OriginLocal r1 G1 -> ShiftCommutes G2 -> OriginLocal r2 G2 ->
      ShiftCommutes (fun x => G2 (G1 x)) ∧ OriginLocal (r1 + r2) (fun x => G2 (G1 x))) ∧
    (forall t : Nat, ShiftCommutes (evolOp t) ∧ OriginLocal t (evolOp t) ∧
      forall (x : Int -> Bool) (i : Int), evolOp t x i = slidingBlock t (coneApex t) x i) ∧
    (forall t : Nat, 1 ≤ t -> ¬ OriginLocal (t - 1) (evolOp t)) := by
  refine ⟨fun r1 r2 G1 G2 hs1 hl1 hs2 hl2 => ⟨?_, ?_⟩, fun t => ?_, fun t ht hloc => ?_⟩
  · intro d x i
    have hfn : G1 (shiftCfg d x) = shiftCfg d (G1 x) := funext (hs1 d x)
    dsimp only; rw [hfn, hs2 d (G1 x) i]
  · intro x y hxy
    refine hl2 (G1 x) (G1 y) (fun j hj1 hj2 => ?_)
    have hx0 : G1 x j = G1 (shiftCfg j x) 0 := by
      have hs := hs1 j x 0; dsimp only [shiftCfg] at hs; rw [Int.zero_add] at hs; exact hs.symm
    have hy0 : G1 y j = G1 (shiftCfg j y) 0 := by
      have hs := hs1 j y 0; dsimp only [shiftCfg] at hs; rw [Int.zero_add] at hs; exact hs.symm
    rw [hx0, hy0]
    refine hl1 (shiftCfg j x) (shiftCfg j y) (fun u hu1 hu2 => ?_)
    dsimp only [shiftCfg]; exact hxy (u + j) (by omega) (by omega)
  · obtain ⟨hsh, hloc⟩ := (curtis_hedlund_lyndon_bijection t).1 (evolOp t) |>.mpr ⟨coneApex t, evolOp_eq_slidingBlock t⟩
    exact ⟨hsh, hloc, evolOp_eq_slidingBlock t⟩
  · let x0 : Int -> Bool := fun _ => false
    let x1 : Int -> Bool := flipSite (-(t : Int)) x0
    have heq_inner : forall j : Int, -((t - 1 : Nat) : Int) ≤ j -> j ≤ ((t - 1 : Nat) : Int) -> x1 j = x0 j := by
      intro j hj1 _; dsimp only [x1, flipSite]; rw [ite_eq_right (by omega)]
    have hsame0 := hloc x1 x0 heq_inner
    rw [evolOp_eq_slidingBlock t x1 0, evolOp_eq_slidingBlock t x0 0] at hsame0
    dsimp only [slidingBlock] at hsame0; rw [Int.zero_sub] at hsame0
    have hw_flip : windowWord (2 * t + 1) x1 (-(t : Int)) = flipWest (windowWord (2 * t + 1) x0 (-(t : Int))) := by
      dsimp only [windowWord, flipWest]; rw [headBit_prepend, edgeDst_prepend]
      have hhd : x1 (-(t : Int)) = !(x0 (-(t : Int))) := by dsimp only [x1, flipSite]; rw [ite_eq_left rfl]
      have htail : windowWord (2 * t) x1 (-(t : Int) + 1) = windowWord (2 * t) x0 (-(t : Int) + 1) := by
        refine windowWord_congr (2 * t) (-(t : Int) + 1) (fun j hj1 _ => ?_)
        dsimp only [x1, flipSite]; rw [ite_eq_right (by omega)]
      rw [hhd, htail]
    rw [hw_flip, coneApex_flipWest] at hsame0
    cases hca : coneApex t (windowWord (2 * t + 1) x0 (-(t : Int))) <;> rw [hca] at hsame0 <;> nomatch hsame0

/-! ### 3. Spatial Mirror Conjugacy to Rule 86 & Universal Chiral Reflection Breaking -/

def mirrorCfg (x : Int -> Bool) (i : Int) : Bool := x (-i)

def rule86 (a b c : Bool) : Bool := rule c b a

def step86Cfg (x : Int -> Bool) (i : Int) : Bool := rule86 (x (i - 1)) (x i) (x (i + 1))

def evol86Op : Nat -> (Int -> Bool) -> (Int -> Bool)
  | 0, x => x
  | t + 1, x => evol86Op t (step86Cfg x)

private theorem mirror_stepCfg (x : Int -> Bool) : mirrorCfg (stepCfg x) = step86Cfg (mirrorCfg x) := by
  funext i; dsimp only [mirrorCfg, stepCfg, step86Cfg, rule86]
  have h1 : -i - 1 = -(i + 1) := by omega
  have h2 : -i + 1 = -(i - 1) := by omega
  rw [h2, h1]

private theorem mirror_evolOp : forall (t : Nat) (x : Int -> Bool),
    mirrorCfg (evolOp t x) = evol86Op t (mirrorCfg x)
  | 0, _ => rfl
  | t + 1, x => by dsimp only [evolOp, evol86Op]; rw [mirror_evolOp t (stepCfg x), mirror_stepCfg]

private theorem evolOp_step_outer : forall (t : Nat) (x : Int -> Bool),
    evolOp (t + 1) x = stepCfg (evolOp t x)
  | 0, _ => rfl
  | t + 1, x => by change evolOp (t + 1) (stepCfg x) = stepCfg (evolOp t (stepCfg x)); exact evolOp_step_outer t (stepCfg x)

private theorem cell_eq_evolOp_delta : forall (t : Nat) (i : Int),
    cell t i = evolOp t (fun j => decide (j = 0)) i
  | 0, i => by
    dsimp only [evolOp]
    by_cases hi : i = 0
    · subst hi; decide
    · simp [cell, hi]
  | t + 1, i => by
    rw [evolOp_step_outer t]; dsimp only [cell, stepCfg]
    rw [cell_eq_evolOp_delta t (i - 1), cell_eq_evolOp_delta t i, cell_eq_evolOp_delta t (i + 1)]

/-- Spatial reflection conjugacy `mirrorCfg (evolOp t x) = evol86Op t (mirrorCfg x)` (equating
Rule 86's single-seed center column identically to Rule 30 `center`) and universal chiral
reflection breaking `exists y, mirrorCfg (evolOp t y) 0 ≠ evolOp t (mirrorCfg y) 0` for all `t >= 1`. -/
theorem mirror_rule86_conjugacy_and_chiral_asymmetry :
    (forall (t : Nat) (x : Int -> Bool) (i : Int), mirrorCfg (evolOp t x) i = evol86Op t (mirrorCfg x) i) ∧
    (forall t : Nat, evol86Op t (fun j => decide (j = 0)) 0 = center t) ∧
    (forall t : Nat, 1 ≤ t -> exists y : Int -> Bool, mirrorCfg (evolOp t y) 0 ≠ evolOp t (mirrorCfg y) 0) := by
  refine ⟨fun t x i => congrFun (mirror_evolOp t x) i, fun t => ?_, fun t ht => ?_⟩
  · have hsym : mirrorCfg (fun j : Int => decide (j = 0)) = (fun j : Int => decide (j = 0)) := by
      funext j; dsimp only [mirrorCfg]; by_cases hj : j = 0 <;> simp [hj] <;> omega
    have hm := congrFun (mirror_evolOp t (fun j => decide (j = 0))) 0
    rw [hsym] at hm; dsimp only [mirrorCfg, Int.neg_zero] at hm
    rw [← hm, ← cell_eq_evolOp_delta t 0]; rfl
  · -- Take x_ones := fun _ => true, and y := flipSite (t : Int) x_ones!
    let x_ones : Int -> Bool := fun _ => true
    let y : Int -> Bool := flipSite (t : Int) x_ones
    refine ⟨y, ?_⟩
    dsimp only [mirrorCfg, Int.neg_zero]
    -- 1. After 1 step, stepCfg y agrees with stepCfg x_ones on [-(t-1), t-1] because site t - 1 is true!
    have hstep_same : forall j : Int, -((t - 1 : Nat) : Int) ≤ j -> j ≤ ((t - 1 : Nat) : Int) ->
        stepCfg y j = stepCfg x_ones j := by
      intro j hj1 hj2; dsimp only [stepCfg, y, x_ones, flipSite]
      have hm1 : j - 1 ≠ (t : Int) := by omega
      have hm0 : j ≠ (t : Int) := by omega
      rw [ite_eq_right hm1, ite_eq_right hm0]
      dsimp only [rule]; rw [Bool.true_or, Bool.true_or]
    have hevol_y : evolOp t y 0 = evolOp t x_ones 0 := by
      have ht_eq : t = (t - 1) + 1 := by omega
      rw [ht_eq]; dsimp only [evolOp]
      exact (chl_composition_and_sharp_rule30_radius.2.1 (t - 1)).2.1 (stepCfg y) (stepCfg x_ones) hstep_same
    -- 2. Meanwhile mirrorCfg y = flipSite (-(t : Int)) x_ones, which flips evolOp t at 0!
    have hmir_y : mirrorCfg y = flipSite (-(t : Int)) x_ones := by
      funext j; dsimp only [mirrorCfg, y, x_ones, flipSite]
      by_cases hj : j = -(t : Int)
      · subst hj; rw [Int.neg_neg, ite_eq_left rfl, ite_eq_left rfl]
      · have hnj : -j ≠ (t : Int) := by omega
        rw [ite_eq_right hnj, ite_eq_right hj]
    have hevol_my : evolOp t (mirrorCfg y) 0 = !(evolOp t x_ones 0) := by
      rw [hmir_y, evolOp_eq_slidingBlock t, evolOp_eq_slidingBlock t]
      dsimp only [slidingBlock]; rw [Int.zero_sub]
      have hw_flip : windowWord (2 * t + 1) (flipSite (-(t : Int)) x_ones) (-(t : Int)) =
          flipWest (windowWord (2 * t + 1) x_ones (-(t : Int))) := by
        dsimp only [windowWord, flipWest]; rw [headBit_prepend, edgeDst_prepend]
        have hhd : flipSite (-(t : Int)) x_ones (-(t : Int)) = !(x_ones (-(t : Int))) := by dsimp only [flipSite]; rw [ite_eq_left rfl]
        have htail : windowWord (2 * t) (flipSite (-(t : Int)) x_ones) (-(t : Int) + 1) =
            windowWord (2 * t) x_ones (-(t : Int) + 1) := by
          refine windowWord_congr (2 * t) (-(t : Int) + 1) (fun j hj1 _ => ?_)
          dsimp only [flipSite]; rw [ite_eq_right (by omega)]
        rw [hhd, htail]
      rw [hw_flip, coneApex_flipWest]
    rw [hevol_y, hevol_my]
    cases evolOp t x_ones 0 <;> decide

/-! ### 4. Unconditional Space-Time Shift Velocity Quantization (`d = tau`) on Rule 30 -/

private theorem cell_outside_cone : forall (t : Nat) (i : Int),
    (i < -(t : Int) ∨ (t : Int) < i) -> cell t i = false
  | 0, i, h => by
    have hne : i ≠ 0 := by omega
    simp [cell, hne]
  | t + 1, i, h => by
    dsimp only [cell, rule]
    rw [cell_outside_cone t (i - 1) (by omega), cell_outside_cone t i (by omega), cell_outside_cone t (i + 1) (by omega)]
    rfl

private theorem cell_west_edge : forall t : Nat, cell t (-(t : Int)) = true
  | 0 => by decide
  | t + 1 => by
    change rule (cell t (-((t + 1 : Nat) : Int) - 1)) (cell t (-((t + 1 : Nat) : Int))) (cell t (-((t + 1 : Nat) : Int) + 1)) = true
    have h1 : cell t (-((t + 1 : Nat) : Int) - 1) = false := cell_outside_cone t _ (Or.inl (by omega))
    have h2 : cell t (-((t + 1 : Nat) : Int)) = false := cell_outside_cone t _ (Or.inl (by omega))
    have h3 : -((t + 1 : Nat) : Int) + 1 = -(t : Int) := by omega
    rw [h1, h2, h3, cell_west_edge t]; rfl

private theorem westward_shift_lock_prop {i0 d : Int} {T0 τ : Nat}
    (h0 : forall t : Nat, T0 ≤ t -> cell (t + τ) i0 = cell t (i0 + d))
    (h1 : forall t : Nat, T0 ≤ t -> cell (t + τ) (i0 + 1) = cell t (i0 + 1 + d)) :
    forall (k : Nat) (t : Nat), T0 ≤ t ->
      cell (t + τ) (i0 - (k : Int)) = cell t (i0 - (k : Int) + d) ∧
      cell (t + τ) (i0 + 1 - (k : Int)) = cell t (i0 + 1 - (k : Int) + d)
  | 0, t, ht => by simp [h0 t ht, h1 t ht]
  | k + 1, t, ht => by
    obtain ⟨ih_a, _⟩ := westward_shift_lock_prop h0 h1 k t ht
    obtain ⟨ih_a1, ih_b1⟩ := westward_shift_lock_prop h0 h1 k (t + 1) (by omega)
    refine ⟨?_, ?_⟩
    · -- Express cell s (j - 1) = cell (s + 1) j ^^ (cell s j || cell s (j + 1))
      have inv_rule : forall (s : Nat) (j : Int), cell s (j - 1) = (cell (s + 1) j ^^ (cell s j || cell s (j + 1))) := by
        intro s j; dsimp only [cell, rule]; rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      have heq_j1 : i0 - ((k + 1 : Nat) : Int) = (i0 - (k : Int)) - 1 := by omega
      have heq_j2 : i0 - ((k + 1 : Nat) : Int) + d = (i0 - (k : Int) + d) - 1 := by omega
      have h_s1 : t + τ + 1 = (t + 1) + τ := by omega
      have heq_r1 : (i0 - (k : Int)) + 1 = i0 + 1 - (k : Int) := by omega
      have heq_r2 : (i0 - (k : Int) + d) + 1 = i0 + 1 - (k : Int) + d := by omega
      obtain ⟨_, ih_b0⟩ := westward_shift_lock_prop h0 h1 k t ht
      rw [heq_j1, show i0 - (k : Int) - 1 + d = (i0 - (k : Int) + d) - 1 by omega, inv_rule (t + τ) (i0 - (k : Int)), inv_rule t (i0 - (k : Int) + d)]
      rw [h_s1, heq_r1, heq_r2, ih_a1, ih_a, ih_b0]
    · have heq1 : i0 + 1 - ((k + 1 : Nat) : Int) = i0 - (k : Int) := by omega
      have heq2 : i0 + 1 - ((k + 1 : Nat) : Int) + d = i0 - (k : Int) + d := by omega
      rw [heq1]; exact ih_a

/-- Unconditional space-time shift velocity quantization on Rule 30 spacetime `cell`: any
adjacent-column lock `(col i0, col (i0 + 1))` with `(τ, d)` forces exact westward light-speed
`d = (τ : Int)`, unconditionally ruling out all pure space-shifts (`τ = 0, d ≠ 0`), all
non-unit-speed shifts (`d ≠ τ`), and simultaneous eventual periodicity of adjacent columns (`d = 0, τ >= 1`). -/
theorem spacetime_shift_velocity_quantization_and_exclusion :
    (forall (i0 d : Int) (T0 τ : Nat),
      (forall t : Nat, T0 ≤ t -> cell (t + τ) i0 = cell t (i0 + d)) ->
      (forall t : Nat, T0 ≤ t -> cell (t + τ) (i0 + 1) = cell t (i0 + 1 + d)) ->
      d = (τ : Int)) ∧
    (forall (i0 d : Int) (T0 : Nat), d ≠ 0 ->
      exists t : Nat, T0 ≤ t ∧
        (cell t i0 ≠ cell t (i0 + d) ∨ cell t (i0 + 1) ≠ cell t (i0 + 1 + d))) ∧
    (forall i0 : Int, ¬ (EventuallyPeriodic (fun t => cell t i0) ∧ EventuallyPeriodic (fun t => cell t (i0 + 1)))) := by
  have hquant : forall (i0 d : Int) (T0 τ : Nat),
      (forall t : Nat, T0 ≤ t -> cell (t + τ) i0 = cell t (i0 + d)) ->
      (forall t : Nat, T0 ≤ t -> cell (t + τ) (i0 + 1) = cell t (i0 + 1 + d)) ->
      d = (τ : Int) := by
    intro i0 d T0 τ h0 h1
    have hall_le : forall (i : Int) (t : Nat), i ≤ i0 -> T0 ≤ t -> cell (t + τ) i = cell t (i + d) := by
      intro i t hi ht
      let k := (i0 - i).toNat
      have hik : i = i0 - (k : Int) := by dsimp only [k]; omega
      rw [hik]; exact (westward_shift_lock_prop h0 h1 k t ht).1
    refine Classical.byContradiction fun hne => ?_
    by_cases hlt : d < (τ : Int)
    · let t := T0 + (-i0).toNat + 1
      let i_edge : Int := -((t + τ : Nat) : Int)
      have hi_le : i_edge ≤ i0 := by dsimp only [i_edge, t]; omega
      have heq := hall_le i_edge t hi_le (by dsimp only [t]; omega)
      have hlhs : cell (t + τ) i_edge = true := cell_west_edge (t + τ)
      have hrhs : cell t (i_edge + d) = false := cell_outside_cone t (i_edge + d) (Or.inl (by dsimp only [i_edge]; omega))
      rw [hlhs, hrhs] at heq; nomatch heq
    · have hgt : (τ : Int) < d := by omega
      let t := T0 + (-i0).toNat + 1
      let i_out : Int := -(t : Int) - d
      have hi_le : i_out ≤ i0 := by dsimp only [i_out, t]; omega
      have heq := hall_le i_out t hi_le (by dsimp only [t]; omega)
      have hlhs : cell (t + τ) i_out = false := cell_outside_cone (t + τ) i_out (Or.inl (by dsimp only [i_out]; omega))
      have hrhs_idx : i_out + d = -(t : Int) := by dsimp only [i_out]; omega
      rw [hlhs, hrhs_idx, cell_west_edge t] at heq; nomatch heq
  refine ⟨hquant, fun i0 d T0 hd0 => ?_, fun i0 ⟨⟨T1, P1, hP1, hp1⟩, ⟨T2, P2, hP2, hp2⟩⟩ => ?_⟩
  · refine Classical.byContradiction fun h_all => ?_
    have h0 : forall t : Nat, T0 ≤ t -> cell (t + 0) i0 = cell t (i0 + d) := fun t ht => by
      rw [Nat.add_zero]; exact Classical.byContradiction fun hne => h_all ⟨t, ht, Or.inl hne⟩
    have h1 : forall t : Nat, T0 ≤ t -> cell (t + 0) (i0 + 1) = cell t (i0 + 1 + d) := fun t ht => by
      rw [Nat.add_zero]; exact Classical.byContradiction fun hne => h_all ⟨t, ht, Or.inr hne⟩
    exact hd0 (hquant i0 d T0 0 h0 h1)
  · let P := P1 * P2
    have hP_pos : 1 ≤ P := Nat.mul_pos hP1 hP2
    let T0 := T1 + T2
    dsimp only at hp1 hp2
    have hmul1 : forall (k x : Nat), T1 ≤ x -> cell (x + k * P1) i0 = cell x i0 := by
      intro k; induction k with
      | zero => intro x _; simp
      | succ u ih => intro x hx; rw [show x + (u + 1) * P1 = (x + u * P1) + P1 by rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc], hp1 (x + u * P1) (by omega), ih x hx]
    have hmul2 : forall (k x : Nat), T2 ≤ x -> cell (x + k * P2) (i0 + 1) = cell x (i0 + 1) := by
      intro k; induction k with
      | zero => intro x _; simp
      | succ u ih => intro x hx; rw [show x + (u + 1) * P2 = (x + u * P2) + P2 by rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc], hp2 (x + u * P2) (by omega), ih x hx]
    have hc0 : forall t : Nat, T0 ≤ t -> cell (t + P) i0 = cell t (i0 + 0) := by
      intro t ht; rw [Int.add_zero, show P = P2 * P1 by dsimp only [P]; rw [Nat.mul_comm]]
      exact hmul1 P2 t (by dsimp only [T0] at ht; omega)
    have hc1 : forall t : Nat, T0 ≤ t -> cell (t + P) (i0 + 1) = cell t (i0 + 1 + 0) := by
      intro t ht; rw [Int.add_zero]; exact hmul2 P1 t (by dsimp only [T0] at ht; omega)
    have hzero_eq_P := hquant i0 0 T0 P hc0 hc1
    omega

/-! ### 5. Galilean Comoving Shift Cocycle & `Problem 1` Neighboring-Column Bridge -/

def comovingOp (v : Int) (t : Nat) (x : Int -> Bool) : Int -> Bool :=
  shiftCfg (v * (t : Int)) (evolOp t x)

private theorem evolOp_add : forall (s t : Nat) (x : Int -> Bool),
    evolOp (s + t) x = evolOp t (evolOp s x)
  | 0, t, x => by rw [Nat.zero_add]; rfl
  | s + 1, t, x => by rw [Nat.succ_add]; dsimp only [evolOp]; exact evolOp_add s t (stepCfg x)

private theorem shiftCfg_add (a b : Int) (x : Int -> Bool) :
    shiftCfg a (shiftCfg b x) = shiftCfg (b + a) x := by
  funext i; dsimp only [shiftCfg]; congr 1; omega

/-- Galilean comoving evolution `comovingOp v t x = shiftCfg (v * t) (evolOp t x)` forms an
exact shift-commuting semigroup for every drift velocity `v : Int`, and space-time velocity
quantization immediately yields `EventuallyPeriodic (col 1) -> Problem1` and
`EventuallyPeriodic (col (-1)) -> Problem1`. -/
theorem galilean_comoving_cocycle_and_problem1_bridge :
    (forall (v : Int) (s t : Nat) (x : Int -> Bool) (i : Int),
      comovingOp v (s + t) x i = comovingOp v t (comovingOp v s x) i) ∧
    (forall (v : Int) (t : Nat), ShiftCommutes (comovingOp v t)) ∧
    ((EventuallyPeriodic (fun t => cell t 1) ∨ EventuallyPeriodic (fun t => cell t (-1))) -> Problem1) := by
  refine ⟨fun v s t x i => ?_, fun v t d x i => ?_, fun hor hep0 => ?_⟩
  · dsimp only [comovingOp]
    have hsh_t := (chl_composition_and_sharp_rule30_radius.2.1 t).1
    have hev_sh : evolOp t (shiftCfg (v * (s : Int)) (evolOp s x)) = shiftCfg (v * (s : Int)) (evolOp t (evolOp s x)) :=
      funext (hsh_t (v * (s : Int)) (evolOp s x))
    rw [hev_sh, shiftCfg_add, ← evolOp_add s t x]
    have hv_add : v * ((s + t : Nat) : Int) = v * (s : Int) + v * (t : Int) := by
      rw [show ((s + t : Nat) : Int) = (s : Int) + (t : Int) by omega, Int.mul_add]
    rw [hv_add]
  · dsimp only [comovingOp]
    have hsh_t := (chl_composition_and_sharp_rule30_radius.2.1 t).1
    have hev_d : evolOp t (shiftCfg d x) = shiftCfg d (evolOp t x) := funext (hsh_t d x)
    rw [hev_d, shiftCfg_add, shiftCfg_add]
    have hcomm : d + v * (t : Int) = v * (t : Int) + d := by omega
    rw [hcomm]
  · rcases hor with hep1 | hepm1
    · exact spacetime_shift_velocity_quantization_and_exclusion.2.2 0 ⟨hep0, hep1⟩
    · have h0_eq : (fun t => cell t ((-1 : Int) + 1)) = center := rfl
      exact spacetime_shift_velocity_quantization_and_exclusion.2.2 (-1) ⟨hepm1, by rwa [h0_eq]⟩

end Ruliology.CellularAutomata.Rule30CurtisHedlundShift
