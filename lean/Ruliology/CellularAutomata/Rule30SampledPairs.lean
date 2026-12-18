module

public import Ruliology.CellularAutomata.Rule30PairReadings
public import Ruliology.CellularAutomata.Rule30UniversalLeftSide
public import Ruliology.CellularAutomata.Rule30ZeroWallDiagonals

/-!
# Testing elementary updates on any sampling schedule of fixed period

On each nonempty finite Rule 30 seed, sample *one* phase modulo any positive
integer, independently of the proposed lag. For a nonconstant Boolean reading
of adjacent bits, even a rule chosen afresh on each sampled row can only work
at lag one and drift zero, for a coordinate up to complement. A fixed rule must
be Rule 30 or its conjugate. All tests may be restricted to the deep interior
of `Rule30PairReadings`.

The left edge supplies a finite table test and a separate witness against
copying for every positive lag. Periodic right diagonals copy those tests
together into late interior rows. This avoids the odd-modulus restriction of
the inverse-layer argument. The center question remains open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SampledPairs

open Rule30PairReadings Rule30FiniteDiagonals
open Rule30Realization (evol)
open Rule30LeftReset (EvPer)
open Rule30ZeroWallDiagonals
open Rule30Jen (rule)

set_option autoImplicit false

/-! ## A finite test on the universal left strip

The eight 160-bit rows are low bits first. The first occurrence of each
four-bit block includes the white exterior. The tables are hints. The kernel
checks the bits, positions, and the actual conflicts on reported triples.
-/

private def bits (a : Fin 8) : Nat :=
  ([0xafeaafaaafd974d21462e2bd062e7e17e2f1e713,
    0x40554155409e2ebe6d6c6d0b16c706606c34737b,
    0xc1aac6aac3c6c5074a4d4b3364d317614cad3a13,
    0xc554d554c8d4db12f7eaf3ba7ebb6266ef4b967b,
    0xdaaeaaaefaae937c2054391705126f7442f1e713,
    0x954555441545fa0ce1ac9f631b7f422dcc34737b,
    0xeadaaadc6ad8162e654fc26b5202cec8ecad3a13,
    0x5495548d549866c77ae0cf52be0ce4fa4f4b967b][a.val]?).getD 0

private def first (a : Fin 8) (w : Fin 16) : Int :=
  (([
    [-4, 4, 3, 0, 2, 23, -1, 8, -3, 1, 63, 22, -2, 64, 7, 13],
    [-4, 14, 59, 8, 16, 58, -1, 4, -3, 9, 17, 0, -2, 1, 2, 3],
    [-4, 4, 3, 0, 2, 19, -1, 11, -3, 1, 8, 18, -2, 9, 10, 118],
    [-4, 41, 11, 5, 20, 10, -1, 4, -3, 6, 21, 0, -2, 1, 2, 3],
    [-4, 4, 3, 0, 2, 23, -1, 8, -3, 1, 33, 22, -2, 34, 7, 13],
    [-4, 14, 36, 8, 16, 35, -1, 4, -3, 9, 17, 0, -2, 1, 2, 3],
    [-4, 4, 3, 0, 2, 19, -1, 11, -3, 1, 8, 18, -2, 9, 10, 78],
    [-4, 51, 11, 5, 20, 10, -1, 4, -3, 6, 21, 0, -2, 1, 2, 3]][a.val]?).getD [])[w.val]?.getD 0

/-- At most seven pairs of sites to compare, per input phase and candidate first block. -/
private def tests (a : Fin 8) (w : Fin 16) : List (Int × Int) :=
  (([
    [
      [(14, 21), (25, 36), (-4, 37)],
      [(12, 28), (0, 15)],
      [(11, 27), (29, 31)],
      [(-3, 26), (29, 30), (-4, 36)],
      [(-2, 11), (1, 10), (7, 28)],
      [(8, 32), (13, 31), (3, 35)],
      [(-2, 11), (7, 28), (0, 15), (-4, 7)],
      [(8, 14), (-3, 17)],
      [(-3, 5), (-3, 26), (-4, -3), (-1, 8), (-4, 0), (-3, 8)],
      [(-2, 27), (30, 31), (0, 9)],
      [(63, 70), (-2, 75)],
      [(13, 31), (13, 30), (0, 22)],
      [(13, 30), (6, 27), (-3, 10), (-4, -2)],
      [(4, 73), (3, 72), (-2, 75)],
      [(4, 16), (7, 28)],
      [(13, 20), (3, 35)]],
    [
      [(14, 21), (1, 18), (-1, 4)],
      [(14, 21), (-4, 32)],
      [(59, 66), (-2, 62)],
      [(-3, 34), (8, 13)],
      [(-1, 25), (-2, 24), (-4, 34)],
      [(58, 65), (-3, 61)],
      [(28, 36), (-3, 23), (-4, 33), (-4, 2)],
      [(7, 25), (-2, 24), (-4, 15)],
      [(0, 5), (0, 26), (-4, -3), (-1, 12), (-4, 8), (-3, 4)],
      [(-2, 35), (-4, 31), (-4, 22)],
      [(25, 28), (20, 37)],
      [(29, 37), (-3, 15), (13, 29), (-2, 24), (-1, 12)],
      [(1, 6), (1, 27), (-4, 31), (-3, 9), (-4, -2)],
      [(4, 12), (8, 37), (-4, 31)],
      [(-1, 28), (-2, 24), (-4, 22)],
      [(-4, 33), (-4, 3), (0, 29), (-4, 23)]],
    [
      [(-1, 17), (25, 36), (-1, 25)],
      [(4, 32), (-2, 24)],
      [(3, 31), (-1, 25)],
      [(19, 21), (15, 20), (8, 29), (-4, 5), (-1, 11)],
      [(-3, 6), (2, 7), (-1, 2)],
      [(2, 28), (1, 27), (0, 37)],
      [(2, 7), (2, 28), (3, 31), (-4, 10), (1, 23), (7, 14)],
      [(8, 20), (3, 31), (0, 37)],
      [(17, 36), (-4, -3), (4, 32), (11, 17), (-4, 0), (-3, 11)],
      [(23, 27), (-4, 5), (-2, 35), (3, 22)],
      [(8, 15), (0, 26)],
      [(1, 27), (0, 26), (-1, 36)],
      [(1, 23), (1, 27), (3, 12), (3, 20)],
      [(9, 16), (-2, 24)],
      [(-1, 36), (-1, 25), (1, 23)],
      [(19, 127), (18, 126), (3, 130)]],
    [
      [(-1, 36), (15, 25), (-2, 7)],
      [(2, 50), (1, 49), (0, 52)],
      [(11, 18), (0, 26)],
      [(5, 33), (1, 27)],
      [(4, 29), (2, 28), (-1, 32)],
      [(10, 17), (-2, 13)],
      [(-1, 32), (2, 28), (2, 3), (0, 16)],
      [(0, 30), (-2, 13), (-4, 24)],
      [(5, 37), (-4, -3), (-1, 32), (-1, 15), (-4, 5), (-3, 4)],
      [(6, 12), (-1, 32)],
      [(0, 30), (4, 29), (-1, 32)],
      [(-2, 13), (0, 16), (4, 29), (-2, 35), (-1, 15)],
      [(6, 38), (22, 27), (-3, 6), (-4, -2)],
      [(4, 15), (6, 12), (5, 33)],
      [(-1, 32), (2, 23), (2, 14)],
      [(6, 19), (3, 24), (0, 16)]],
    [
      [(14, 21), (-4, -3), (5, 17)],
      [(3, 24), (22, 37), (0, 9)],
      [(21, 36), (6, 11), (0, 15), (-4, 12), (-4, 20)],
      [(-4, 26), (3, 29), (-4, 13), (-1, 8), (7, 12)],
      [(-2, 11), (1, 10), (8, 14)],
      [(2, 32), (-3, 31), (7, 35)],
      [(-2, 11), (2, 28), (0, 15), (-4, 7)],
      [(8, 14), (-3, 17)],
      [(-3, 31), (22, 37), (-4, -3), (8, 38), (-4, 0), (-3, 8)],
      [(-3, 27), (14, 36), (-4, 13)],
      [(22, 42), (8, 41), (-1, 44)],
      [(-3, 31), (4, 30), (0, 22)],
      [(12, 35), (27, 31), (-1, 36), (3, 33)],
      [(1, 46), (37, 42), (0, 45)],
      [(7, 35), (-3, 27)],
      [(13, 20), (-3, 31)]],
    [
      [(14, 21), (1, 18), (-1, 4)],
      [(14, 21), (0, 34)],
      [(17, 45), (16, 44), (2, 47)],
      [(0, 34), (8, 13)],
      [(-1, 25), (-2, 24), (-2, 28)],
      [(16, 44), (-3, 43), (1, 46)],
      [(-1, 33), (-2, 24), (-4, 2), (-3, 23)],
      [(7, 25), (-2, 24), (-4, 15)],
      [(31, 34), (0, 5), (-4, -3), (-1, 12), (-4, 8), (-3, 4)],
      [(12, 30), (-4, 22), (0, 20)],
      [(25, 33), (1, 32), (-2, 28)],
      [(0, 34), (-4, 22), (4, 12), (-1, 12)],
      [(1, 6), (9, 27), (-2, 10), (4, 7), (17, 36)],
      [(4, 12), (-3, 23), (1, 32)],
      [(-2, 28), (2, 29)],
      [(2, 29), (-1, 25), (-4, 3)]],
    [
      [(-1, 17), (-3, 32), (-4, -3), (-2, 36)],
      [(0, 30), (4, 31)],
      [(0, 12), (1, 23), (2, 14)],
      [(-1, 37), (0, 12), (-2, 24), (-4, 4)],
      [(-3, 32), (2, 33), (3, 22)],
      [(10, 28), (9, 27), (-1, 37)],
      [(-2, 36), (-1, 37), (-4, 10)],
      [(-1, 37), (2, 33), (-2, 24)],
      [(-3, 32), (3, 22), (-4, -3), (-1, 37), (-1, 29), (-4, 0), (-3, 11)],
      [(16, 27), (-4, 5), (18, 38)],
      [(8, 15), (0, 30)],
      [(9, 27), (0, 30), (4, 31)],
      [(-2, 36), (3, 34), (16, 27), (3, 30), (1, 4)],
      [(9, 16), (-2, 24)],
      [(-2, 36), (-3, 32), (0, 30)],
      [(8, 87), (78, 79)]],
    [
      [(4, 15), (5, 38), (-2, 7), (-4, -3)],
      [(0, 60), (4, 59), (6, 51)],
      [(11, 18), (1, 33)],
      [(2, 14), (5, 26)],
      [(28, 31), (3, 35), (1, 33)],
      [(10, 17), (-2, 13)],
      [(35, 36), (-2, 7), (4, 25), (-4, 2)],
      [(-2, 13), (4, 25)],
      [(14, 34), (5, 26), (-4, -3), (0, 21), (-3, 4), (-4, 5)],
      [(6, 12), (0, 9)],
      [(6, 30), (11, 29), (1, 33)],
      [(3, 36), (18, 29), (5, 26), (-1, 15)],
      [(6, 30), (6, 27), (0, 16), (-3, 6), (-4, -2)],
      [(1, 33), (19, 30), (4, 15)],
      [(2, 34), (1, 22), (-2, 13)],
      [(3, 35), (6, 19), (0, 16)]]][a.val]?).getD [])[w.val]?.getD []

private def pat (a : Fin 8) (i : Int) : Bool :=
  if i < 0 then false else (bits a).testBit i.toNat

private def block (z : Row) (i : Int) := (z i, z (i+1), z (i+2), z (i+3))
private def quad (w : Fin 16) :=
  (w.val.testBit 0, w.val.testBit 1, w.val.testBit 2, w.val.testBit 3)

private theorem low : ∀ a : Fin 16,
    Rule30UniversalLeftSide.rowAt 53209 Rule30UniversalLeftSide.B a.val % 2^160 =
      bits ⟨a.val % 8, by omega⟩ := by decide +kernel

private theorem pattern : ∀ a : Fin 8,
    pat a 0 = true ∧ pat a 1 = true ∧ pat a 2 = false := by decide +kernel

private theorem periodic : ∀ a : Fin 8, ∀ i : Fin 158,
    pat ⟨(a.val+1)%8,by omega⟩ (i.val+2) =
      rule (pat a i.val) (pat a (i.val+1)) (pat a (i.val+2)) := by decide +kernel

private theorem appears : ∀ a : Fin 8, ∀ w : Fin 16,
    -4 ≤ first a w ∧ first a w ≤ 118 ∧ block (pat a) (first a w) = quad w := by
  decide +kernel

private theorem earliest : ∀ a : Fin 8, ∀ i : Fin 123,
    ∃ w : Fin 16, first a w ≤ (i.val : Int)-4 ∧ quad w = block (pat a) (i.val-4) := by
  decide +kernel

private def start (P : Code) : Int :=
  if P false true != P false false then -1
  else if P true true != P false false then 0 else 1

private def tab (u v w z : Bool) : Code := fun l r =>
  if l then (if r then z else w) else (if r then v else u)

private def triple (P : Code) (x : Row) (i : Int) :=
  (readAt P x i, readAt P x (i+1), readAt P x (i+2))

private def clash (P : Code) (a b : Fin 8) (h : Int) (ij : Int × Int) : Bool :=
  let i := ij.1
  let j := ij.2
  decide (-4 ≤ i ∧ -4 ≤ j ∧ i ≤ 150 ∧ j ≤ 150 ∧ i+h ≤ 150 ∧ j+h ≤ 150) &&
    triple P (pat a) i == triple P (pat a) j &&
    readAt P (pat b) (i+h) != readAt P (pat b) (j+h)

private def passes (P : Code) (a b : Fin 8) (w : Fin 16) : Bool :=
  let h := start P - first a w
  (P false false == P false true && P true true == P false false &&
    P true false == P false false) ||
    (decide (0 ≤ h ∧ h ≤ 2) && a == b) ||
    (h == 2 && b.val == (a.val+1)%8 && P false false != P true true &&
      P true false != P false true) ||
    (tests a w).any (clash P a b h)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked : ∀ a : Fin 8, ∀ w : Fin 16, ∀ u v r s : Bool, ∀ b : Fin 8,
    passes (tab u v r s) a b w = true := by decide +kernel

private def agree (x : Row) (a : Fin 8) := ∀ i : Int, i < 160 → x i = pat a i

private theorem any_quad (z : Row) (i : Int) : ∃ w : Fin 16, quad w = block z i := by
  exact (show ∀ u v r s : Bool, ∃ w : Fin 16, quad w = (u,v,r,s) by decide +kernel)
    (z i) (z (i+1)) (z (i+2)) (z (i+3))

private theorem at_block {x : Row} {a : Fin 8} (hx : agree x a) (i : Int) (hi : i ≤ 156) :
    block x i = block (pat a) i := by
  unfold block
  rw [hx i (by omega), hx (i+1) (by omega), hx (i+2) (by omega), hx (i+3) (by omega)]

private theorem represented {x : Row} {a : Fin 8} (hx : agree x a) (i : Int) :
    ∃ w : Fin 16, first a w ≤ max i (-4) ∧ block x (first a w) = block x i := by
  have h : ∃ w : Fin 16, first a w ≤ max i (-4) ∧ quad w = block x i := by
    by_cases big : 118 < i
    · obtain ⟨w,hw⟩ := any_quad x i
      exact ⟨w, by have := (appears a w).2.1; omega, hw⟩
    have hq : block x i = block (pat a) (max i (-4)) := by
      rw [at_block hx i (by omega)]
      by_cases small : i < -4
      · rw [show max i (-4) = -4 by omega]
        simp [block, pat, show i < 0 by omega, show i+1 < 0 by omega,
          show i+2 < 0 by omega, show i+3 < 0 by omega]
      · rw [show max i (-4) = i by omega]
    rw [hq]
    have s := earliest a ⟨(max i (-4) + 4).toNat, by omega⟩
    simp only [show (((max i (-4) + 4).toNat : Nat) : Int) - 4 = max i (-4) by omega] at s
    exact s
  obtain ⟨w, hw, e⟩ := h
  exact ⟨w, hw, (at_block hx _ (by have := (appears a w).2.1; omega)).trans
    ((appears a w).2.2.trans e)⟩

private theorem onset {P : Code} (nc : ¬ Constant P) {y : Row} {b : Fin 8} (hy : agree y b) :
    -1 ≤ start P ∧ start P ≤ 1 ∧ readAt P y (start P) ≠ P false false ∧
      ∀ j : Int, j < start P → readAt P y j = P false false := by
  have w (i : Int) (hi : i < 0) : y i = false := by rw [hy i (by omega)]; simp [pat,hi]
  have z : y 0 = true := (hy 0 (by decide)).trans (pattern b).1
  have o : y 1 = true := (hy 1 (by decide)).trans (pattern b).2.1
  have t : y 2 = false := (hy 2 (by decide)).trans (pattern b).2.2
  have pre (j : Int) (hj : j < -1) : readAt P y j = P false false := by
    rw [readAt,w j (by omega),w (j+1) (by omega)]
  have em : readAt P y (-1) = P false true := by rw [readAt,w _ (by decide)]; exact congrArg _ z
  have ez : readAt P y 0 = P true true := by rw [readAt,z]; exact congrArg _ o
  have eo : readAt P y 1 = P true false := by rw [readAt,o]; exact congrArg _ t
  by_cases e : P false true = P false false
  · by_cases f : P true true = P false false
    · have g : P true false ≠ P false false := by
        intro g; apply nc; exact ⟨_,by intro l r; cases l <;> cases r <;> first | rfl | assumption⟩
      rw [show start P = 1 by simp [start,e,f]]
      refine ⟨by decide,by decide,by rwa [eo],fun j hj => ?_⟩
      rcases (show j < -1 ∨ j = -1 ∨ j = 0 by omega) with h|rfl|rfl
      · exact pre j h
      · exact em.trans e
      · exact ez.trans f
    · rw [show start P = 0 by simp [start,e,f]]
      refine ⟨by decide,by decide,by rwa [ez],fun j hj => ?_⟩
      rcases (show j < -1 ∨ j = -1 by omega) with h|rfl
      · exact pre j h
      · exact em.trans e
  · rw [show start P = -1 by simp [start,e]]
    exact ⟨by decide,by decide,by rwa [em],pre⟩

private def act (P : Code) (G : ECA) (x : Row) (i : Int) :=
  G (readAt P x i) (readAt P x (i+1)) (readAt P x (i+2))

private theorem act_eq {P : Code} {G : ECA} {x z : Row} {i j : Int}
    (e : block x i = block z j) : act P G x i = act P G z j := by
  simp only [block,Prod.mk.injEq] at e
  simp only [act,readAt,show i+1+1 = i+2 by omega,show i+2+1=i+3 by omega,
    show j+1+1 = j+2 by omega,show j+2+1=j+3 by omega,e.1,e.2.1,e.2.2.1,e.2.2.2]

private def Fits (x y : Row) (P : Code) (G : ECA) (h : Int) (N : Nat) :=
  ∀ i : Int, -(N:Int) ≤ i → i ≤ N → act P G x i = readAt P y (i+h)

private theorem locate {x y : Row} {a b : Fin 8} {P : Code} {G : ECA} {h : Int} {N : Nat}
    (hx : agree x a) (hy : agree y b) (nc : ¬ Constant P) (fit : Fits x y P G h N)
    (size : 160 + h.natAbs ≤ N) : ∃ w : Fin 16, h = start P - first a w := by
  obtain ⟨lo,hi,hit,pre⟩ := onset nc hy
  let i := start P - h
  have bound : i ≤ N := by unfold i; omega
  have lowi : -4 ≤ i := by
    apply Classical.byContradiction; intro bad
    have e : block x (i-1) = block x i := by
      rw [at_block hx _ (by omega),at_block hx _ (by omega)]
      simp [block,pat, show i-1 < 0 by omega,
        show i-1+2 < 0 by omega, show i-1+3 < 0 by omega, show i < 0 by omega,
        show i+1 < 0 by omega, show i+2 < 0 by omega, show i+3 < 0 by omega]
    have eq := act_eq (P:=P) (G:=G) e
    rw [fit _ (by unfold i; omega) (by omega),fit _ (by unfold i; omega) bound,show i+h=start P by unfold i; omega,
        pre _ (by unfold i; omega)] at eq
    exact hit eq.symm
  obtain ⟨w,hw,e⟩ := represented hx i
  refine ⟨w,?_⟩
  rw [show max i (-4) = i by omega] at hw
  apply Classical.byContradiction; intro ne
  have eq := act_eq (P:=P) (G:=G) e
  have wl := (appears a w).1
  rw [fit _ (by omega) (by omega),fit _ (by unfold i; omega) bound,show i+h=start P by unfold i; omega,
      pre _ (by unfold i at hw; omega)] at eq
  exact hit eq.symm

private theorem no_clash {x y : Row} {a b : Fin 8} {P : Code} {G : ECA} {h : Int} {N : Nat}
    (hx : agree x a) (hy : agree y b) (fit : Fits x y P G h N) (size : 160 ≤ N)
    (ij : Int × Int) : clash P a b h ij ≠ true := by
  rintro bad
  rcases ij with ⟨i,j⟩
  simp only [clash,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at bad
  obtain ⟨⟨⟨li,lj,hi,hj,hi',hj'⟩,eq⟩,ne⟩ := bad
  have e (u : Int) (lu : -4 ≤ u) (hu : u ≤ 150) (hv : u+h ≤ 150) :
      act P G (pat a) u = readAt P (pat b) (u+h) := by
    rw [← act_eq (at_block hx u (by omega)),fit u (by omega) (by omega)]
    unfold readAt
    rw [hy _ (by omega),hy _ (by omega)]
  apply ne
  rw [← e i li hi hi',← e j lj hj hj']
  simp only [triple,Prod.mk.injEq] at eq
  rw [act,act,eq.1,eq.2.1,eq.2.2]

private theorem shape {x y : Row} {a b : Fin 8} {P : Code} {G : ECA} {h : Int} {N : Nat}
    (hx : agree x a) (hy : agree y b) (nc : ¬ Constant P) (fit : Fits x y P G h N)
    (size : 160 + h.natAbs ≤ N) :
    (0 ≤ h ∧ h ≤ 2 ∧ a = b) ∨
    (h = 2 ∧ b.val = (a.val+1)%8 ∧ ∃ f, Pick P f) := by
  obtain ⟨w,ew⟩ := locate hx hy nc fit size
  have chk := checked a w (P false false) (P false true) (P true false) (P true true) b
  have table : tab (P false false) (P false true) (P true false) (P true true) = P := by
    funext l r; cases l <;> cases r <;> rfl
  rw [table] at chk
  simp only [passes,← ew,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,bne_iff_ne,List.any_eq_true] at chk
  rcases chk with ((⟨⟨e,f⟩,g⟩ | ⟨⟨lo,hi⟩,eq⟩) | ⟨⟨⟨eh,eb⟩,e⟩,g⟩) | ⟨ij,_,bad⟩
  · exact absurd ⟨P false false, by intro l r; cases l <;> cases r <;> first | rfl | exact e.symm | assumption⟩ nc
  · exact .inl ⟨lo,hi,eq⟩
  · refine .inr ⟨eh,eb,P false false,?_⟩
    have cases4 : ∀ u v r s : Bool, u ≠ s → r ≠ v →
        (∀ i j, tab u v r s i j = xor i u) ∨ (∀ i j, tab u v r s i j = xor j u) := by decide
    have q := cases4 _ _ _ _ e g
    rw [table] at q
    exact q
  · exact absurd bad (no_clash hx hy fit (by omega) ij)

private theorem pick_law {P : Code} {f : Bool} (p : Pick P f) (x : Row) (i : Int) :
    act P (conjugate f) x i = readAt P (fun j => rule (x (j-2)) (x (j-1)) (x j)) (i+2) := by
  have inv (v : Bool) : xor (xor v f) f = v := by cases v <;> cases f <;> rfl
  rcases p with p|p <;> simp [act,readAt,conjugate,p,inv,Int.sub_eq_add_neg,Int.add_assoc]

private theorem identify {x y : Row} {a b : Fin 8} {P : Code} {G : ECA} {f : Bool} {N : Nat}
    (hx : agree x a) (hy : agree y b) (p : Pick P f) (fit : Fits x y P G 2 N)
    (size : 160 ≤ N) (eb : b.val = (a.val+1)%8) : G = conjugate f := by
  have law (j : Int) (lo : -2 ≤ j) (hi : j ≤ 157) :
      y (j+2) = rule (x j) (x (j+1)) (x (j+2)) := by
    rw [hy _ (by omega),hx _ (by omega),hx _ (by omega),hx _ (by omega)]
    by_cases neg : j < 0
    · have t := pattern a
      have u := pattern b
      rcases (show j = -2 ∨ j = -1 by omega) with rfl|rfl
      · change pat b 0 = rule false false (pat a 0)
        rw [u.1,t.1]; rfl
      · change pat b 1 = rule false (pat a 0) (pat a 1)
        rw [u.2.1,t.1,t.2.1]; rfl
    · have e := periodic a ⟨j.toNat, by omega⟩
      rw [show (⟨(a.val+1)%8,by omega⟩ : Fin 8) = b by exact Fin.ext eb.symm] at e
      simpa only [show (j.toNat : Int) = j by omega] using e
  have single (i : Int) (lo : -4 ≤ i) (hi : i ≤ 118) :
      act P G x i = act P (conjugate f) x i := by
    rw [fit _ (by omega) (by omega),pick_law p,readAt,readAt]
    have l (j : Int) (l : -4 ≤ j) (u : j ≤ 120) :
        y (j+2) = rule (x j) (x (j+1)) (x (j+2)) := by
      by_cases lt : j < -2
      · rw [hy _ (by omega),hx _ (by omega),hx _ (by omega),hx _ (by omega)]
        simp [pat,rule,show j < 0 by omega,show j+1 < 0 by omega,show j+2 < 0 by omega]
      exact law j (by omega) (by omega)
    simp only [show i+2+1=i+1+2 by omega,show i+2-2=i by omega,show i+2-1=i+1 by omega,
      show i+1+2-2=i+1 by omega,show i+1+2-1=i+2 by omega,l i lo (by omega),
      l (i+1) (by omega) (by omega),show i+1+1=i+2 by omega]
  have all (z : Row) : act P G z 0 = act P (conjugate f) z 0 := by
    obtain ⟨w,hw⟩ := any_quad z 0
    obtain ⟨lo,hi,e⟩ := appears a w
    have eq := (at_block hx _ (by omega : first a w ≤ 156)).trans (e.trans hw)
    rw [← act_eq eq,← act_eq (G:=conjugate f) eq]
    exact single _ lo hi
  funext u v r
  have inv (v : Bool) : xor (xor v f) f = v := by cases v <;> cases f <;> rfl
  rcases p with p|p
  · have hh := all (fun i => xor (if i = 0 then u else if i = 1 then v else r) f)
    simpa [act,readAt,p,inv] using hh
  · have hh := all (fun i => xor (if i = 1 then u else if i = 2 then v else r) f)
    simpa [act,readAt,p,inv] using hh

private theorem copy {x y : Row} {a : Fin 8} {P : Code} {G : ECA} {h : Int} {N : Nat}
    (hx : agree x a) (hy : agree y a) (fit : Fits x y P G h N)
    (size : 160 ≤ N) (lo : 0 ≤ h) (hi : h ≤ 2) (j : Int) (lj : 0 ≤ j) (hj : j ≤ N) :
    readAt P y j = readAt P x j := by
  obtain ⟨w,_,eq⟩ := represented hx (j-h)
  have u := (appears a w).2.1
  have v := (appears a w).1
  have f := act_eq (G:=G) (P:=P) eq
  rw [fit _ (by omega) (by omega),fit _ (by omega) (by omega),show j-h+h=j by omega] at f
  rw [← f,readAt,hy _ (by omega),hy _ (by omega),← hx _ (by omega),← hx _ (by omega)]
  simp only [block,Prod.mk.injEq] at eq
  rcases (show h = 0 ∨ h = 1 ∨ h = 2 by omega) with rfl|rfl|rfl <;>
    simp [readAt,Int.add_assoc,Int.sub_eq_add_neg] at eq ⊢ <;> simp [eq]

/-! ## A visible change at every lag -/

def face (x : Row) (L : Int) (t : Nat) (i : Int) := evol x t (L-t+i)

private theorem aligned {x : Row} {L : Int} (hl : ∀ i, i < L → x i = false)
    (bl : x L = true) : ∃ T, ∀ t : Nat, T ≤ t → ∃ a, agree (face x L t) a := by
  obtain ⟨s, hs⟩ := Rule30UniversalLeftSide.universal_left_side hl bl
  obtain ⟨T, ht⟩ := common_time
    (fun j T => ∀ t, T ≤ t → Ld x L j (t+s) = Rule30UniversalLeftSide.C j t)
    (fun _ _ _ h p t u => p t (by omega)) 159 (fun j hj => hs j (by omega))
  refine ⟨T+s,fun t h => ?_⟩
  obtain ⟨u,rfl⟩ : ∃ u, t = u+s := ⟨t-s,by omega⟩
  refine ⟨⟨u%8,by omega⟩,fun i hi => ?_⟩
  by_cases neg : i < 0
  · rw [pat,ite_eq_left neg]; exact Rule30FiniteConfigs.evol_eq_false_of_lt hl _ _ (by omega)
  have eq := ht i.toNat (by omega) u (by omega)
  rw [Rule30UniversalLeftSide.C_mod] at eq
  have r := congrArg (fun v : Nat => v.testBit i.toNat) (low ⟨u%16,by omega⟩)
  simp only [Nat.testBit_mod_two_pow,show i.toNat < 160 by omega,decide_true,
    Bool.true_and,show u%16%8 = u%8 by omega] at r
  rw [pat,ite_eq_right neg]
  unfold Ld at eq
  rw [show (i.toNat : Int) = i by omega] at eq
  exact eq.trans r

private theorem breaks {X : Nat → Nat → Bool} (tail : TailLeft X) (k : Nat) (pos : 0 < k) :
    ∃ j, j+2 ≤ 2^(2*k) ∧ EvPer (X j) k ∧ EvPer (X (j+1)) k ∧ ¬ EvPer (X (j+2)) k := by
  let B := 2^(2*k)
  apply Classical.byContradiction; intro bad
  have all : ∀ i, i ≤ B → EvPer (X i) k := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro bound
      match i with
      | 0 =>
        obtain ⟨T,h⟩ := tail.zero_black
        exact ⟨T,fun t ht => (h _ (by omega)).trans (h t ht).symm⟩
      | 1 =>
        obtain ⟨T,h⟩ := tail.one_black
        exact ⟨T,fun t ht => (h _ (by omega)).trans (h t ht).symm⟩
      | j+2 =>
        exact Classical.byContradiction fun no => bad
          ⟨j,bound,ih j (by omega) (by omega),ih (j+1) (by omega) (by omega),no⟩
  have bp : 0 < B := Nat.two_pow_pos _
  have cap := tail_profile_bound tail (M:=B-1) pos (fun j hj => all j (by omega))
  unfold B at *
  omega

/-- Every nonconstant adjacent reading sees every prescribed lag as a
complement on one fixed left diagonal, for all sufficiently late ages.
The initial configuration needs only a leftmost black cell. -/
theorem visible_antiperiod {x : Row} {L : Int} (hl : ∀ i, i < L → x i = false) (bl : x L = true)
    {P : Code} (nc : ¬ Constant P) (k : Nat) (pos : 0 < k) :
    ∃ j : Nat, j ≤ 2^(2*k)+1 ∧ ∃ T, ∀ t : Nat, T ≤ t →
      readAt P (face x L (t+k)) j = !readAt P (face x L t) j := by
  let X := Ld x L
  have st : ∀ j t, X (j+2) (t+1) = xor (X j t) (X (j+1) t || X (j+2) t) :=
    Ld_step
  have z : ∀ t, X 0 t = true := by
    intro t; simpa [X,Ld] using Rule30FiniteConfigs.evol_left_edge bl hl t
  have tail : TailLeft X := by
    refine ⟨⟨0, fun t _ => z t⟩,⟨1,fun t ht => ?_⟩,fun j => ⟨0,fun t _ => st j t⟩⟩
    obtain ⟨r,rfl⟩ : ∃ r, t = r+1 := ⟨t-1,by omega⟩
    change Ld x L 1 (r+1) = true
    rw [Ld_one_succ hl]; exact show (X 0 r || X 1 r) = true by rw [z]; rfl
  obtain ⟨j,bnd,pa,pb,no⟩ := breaks tail k pos
  have white := (tail_evper_or_white tail pa pb).resolve_left no
  obtain ⟨B,black⟩ := tail_black_after_white tail white
  obtain ⟨A,ha⟩ := pa
  obtain ⟨W,hw⟩ := white
  let S := A+W+B
  have anti (t : Nat) (ht : S ≤ t) : X (j+2) (t+k) = !X (j+2) t := by
    suffices ne : X (j+2) (t+k) ≠ X (j+2) t by
      revert ne; cases X (j+2) (t+k) <;> cases X (j+2) t <;> decide
    intro eq
    apply no
    refine ⟨t,fun u hu => ?_⟩
    obtain ⟨n,rfl⟩ : ∃ n, u = t+n := ⟨u-t,by omega⟩
    induction n with
    | zero => exact eq
    | succ n ih =>
      unfold S at ht
      rw [show t+(n+1)+k=t+n+k+1 by omega,st,ha _ (by omega),hw _ (by omega),
        ih (by omega),show t+(n+1)=t+n+1 by omega,st,hw _ (by omega)]
  have last (t : Nat) (ht : S+1 ≤ t) : X (j+4) (t+k) = !X (j+4) t := by
    obtain ⟨u,rfl⟩ : ∃ u, t = u+1 := ⟨t-1,by omega⟩
    have a := anti u (by omega)
    unfold S at ht
    rw [show u+1+k=u+k+1 by omega, st (j+2), st (j+2), black _ (by omega),
      black _ (by omega),a]
    cases X (j+2) u <;> rfl
  have dich : P false false ≠ P false true ∨ P false true ≠ P true true ∨
      P true false ≠ P true true := by
    by_cases a : P false false = P false true
    · by_cases b : P false true = P true true
      · right; right; intro c; apply nc
        exact ⟨P true true, by intro l r; cases l <;> cases r <;> first | exact a.trans b | assumption | rfl⟩
      exact .inr (.inl b)
    exact .inl a
  have see (f : Bool → Bool) (ne : f false ≠ f true) (v : Bool) : f (!v) = !f v := by
    cases v <;> simp only [Bool.not_false,Bool.not_true] <;>
      revert ne <;> cases f false <;> cases f true <;> decide
  have atj (i t : Nat) :
      readAt P (face x L t) i = P (X i t) (X (i+1) t) := by simp [readAt,face,X,Ld]
  rcases dich with a|a|a
  · refine ⟨j+1,by omega,S+1,fun t ht => ?_⟩
    have r := anti t (by omega)
    unfold S at ht
    rw [atj,atj,hw _ (by omega),hw _ (by omega),r]
    exact see (P false) a _
  · refine ⟨j+2,by omega,S+1,fun t ht => ?_⟩
    have r := anti t (by omega)
    unfold S at ht
    rw [atj,atj,black _ (by omega),black _ (by omega),r]
    exact see (fun v => P v true) a _
  · refine ⟨j+3,by omega,S+1,fun t ht => ?_⟩
    have r := last t ht
    unfold S at ht
    rw [atj,atj,black _ (by omega),black _ (by omega),r]
    exact see (P true) a _

/-- The conclusion for a proposed table. -/
def Standard (P : Code) (k : Nat) (d : Int) (G : ECA) :=
  k = 1 ∧ d = 0 ∧ ∃ f, Pick P f ∧ G = conjugate f

private theorem face_step (x : Row) (L : Int) (t : Nat) :
    face x L (t+1) = fun j => rule (face x L t (j-2)) (face x L t (j-1)) (face x L t j) := by
  funext j
  exact evol_succ' x t _ _ _ _ (by omega) (by omega) (by omega)

/-- All late left edges have a bounded test that identifies the rule.
The test size may depend on the observation, lag and displacement. -/
private theorem edge {x : Row} {L : Int} (hl : ∀ i, i < L → x i = false) (bl : x L = true)
    {P : Code} (nc : ¬ Constant P) (k : Nat) (pos : 0 < k) (d : Int) :
    ∃ N T : Nat, ∀ t : Nat, T ≤ t → ∀ G,
      Fits (face x L t) (face x L (t+k)) P G (d+k+1) N → Standard P k d G := by
  obtain ⟨A,ha⟩ := aligned hl bl
  obtain ⟨j,_,U,hu⟩ := visible_antiperiod hl bl nc k pos
  obtain ⟨l,_,V,hv⟩ := visible_antiperiod hl bl nc (max 1 (k-1)) (by omega)
  let N := 160+(d+(k:Int)+1).natAbs+j+l
  refine ⟨N,A+U+V,fun t ht G fit => ?_⟩
  obtain ⟨a,hx⟩ := ha t (by omega)
  obtain ⟨b,hy⟩ := ha (t+k) (by omega)
  have size : 160+(d+(k:Int)+1).natAbs ≤ N := by unfold N; omega
  rcases shape hx hy nc fit size with ⟨lo,hi,rfl⟩ | ⟨eh,eb,f,p⟩
  · have eq := copy hx hy fit (by omega) lo hi j (by omega) (by unfold N; omega)
    rw [hu t (by omega)] at eq
    exact absurd eq (by cases readAt P (face x L t) j <;> decide)
  · rw [eh] at fit
    obtain rfl := identify hx hy p fit (by omega) eb
    by_cases one : k = 1
    · exact ⟨one,by omega,f,p,rfl⟩
    have eq := fit (l-2) (by unfold N; omega) (by unfold N; omega)
    rw [pick_law p,← face_step,show (l:Int)-2+2=l by omega] at eq
    have anti := hv (t+1) (by omega)
    rw [show t+1+max 1 (k-1)=t+k by omega,← eq] at anti
    exact absurd anti (by cases readAt P (face x L (t+1)) l <;> decide)

/-! ## Moving the test to any progression -/

private theorem evolve_add (x : Row) (t k : Nat) : evol (evol x t) k = evol x (t+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    simp only [evol, ih]
    rfl

/-- A fixed right-hand suffix at an arbitrary age returns after every
multiple of one common power of two, translated by the elapsed time. -/
private theorem return_right {x : Row} {R : Int} (hr : ∀ i, R < i → x i = false)
    (t m n : Nat) (i : Int) (lo : R+t-m ≤ i) :
    evol x (t+n*2^m) (i+↑(n*2^m : Nat)) = evol x t i := by
  by_cases r : R+t < i
  · rw [evol_eq_false_of_gt hr t i r,evol_eq_false_of_gt hr _ _ (by omega)]
  let j := (R+t-i).toNat
  have hj : j ≤ m := by unfold j; omega
  have hi : R+t-(j:Int)=i := by unfold j; omega
  obtain ⟨v,hv⟩ := Nat.pow_dvd_pow 2 hj
  have eq := Rd_periodic_mul hr j (n*v) t
  rw [show n*v*2^j=n*2^m by rw [hv,Nat.mul_comm (2^j),Nat.mul_assoc]] at eq
  unfold Rd at eq
  rw [hi,show R+↑(t+n*2^m : Nat)-(j:Int)=i+↑(n*2^m : Nat) by omega] at eq
  exact eq

/-- All eligible sites on one row, allowing a new rule on the next row. -/
def OnRow (x : Row) (L R : Int) (D t : Nat) (P : Code) (k : Nat) (d : Int) (G : ECA) :=
  ∀ i, Interior x L R D 1 t i → Law P k d (elementary G) (evol x t) i

private theorem transport {x : Row} {L R e d : Int} {k N D t b m n : Nat} {P : Code} {G : ECA}
    (s : Seed x L R) (el : L ≤ e)
    (hb : N+3+D < b) (anchor : Ld x e b t = true) (bt : e-t+b < R+t)
    (depth : (R+t-(e-t)+N+d.natAbs+k+6).toNat ≤ m) (gap : N+D+2 ≤ n*2^m)
    (ok : OnRow x L R D (t+n*2^m) P k d G) :
    Fits (face x e t) (face x e (t+k)) P G (d+k+1) N := by
  intro i li hi
  let u := n*2^m
  let z := e-t
  have low : R+t-(z:Int)+N+d.natAbs+k+6 ≤ (m:Int) := by unfold z; omega
  have ins : Interior x L R D 1 (t+u) (z+i+1+u) := by
    refine ⟨by unfold u z; omega,z+b+u,by omega,by unfold z; omega,?_⟩
    exact (return_right s.east t m n (z+b) (by omega)).trans anchor
  have eq := ok _ ins
  unfold Law elementary readAt at eq
  rw [evolve_add,show t+n*2^m+k=t+k+u by unfold u; omega] at eq
  have pull (a : Int) (h : i ≤ a) :
      evol x (t+n*2^m) (z+a+u) = face x e t a :=
    return_right s.east t m n (z+a) (by omega)
  have later (a : Int) (h : i+d+k ≤ a) :
      evol x (t+k+u) (e-↑(t+k : Nat)+a+u) = face x e (t+k) a :=
    return_right s.east (t+k) m n _ (by omega)
  have past (j : Int) (hj : -1 ≤ j) :
      readAt P (evol x (t+n*2^m)) (z+i+1+u+j) = readAt P (face x e t) (i+1+j) := by
    rw [readAt,readAt,show z+i+1+u+j=z+(i+1+j)+u by omega,
      show z+(i+1+j)+u+1=z+(i+1+j+1)+u by omega,pull _ (by omega),pull _ (by omega)]
  have after :
      readAt P (evol x (t+k+u)) (z+i+1+u+d) = readAt P (face x e (t+k)) (i+(d+k+1)) := by
    let a := i+(d+k+1)
    rw [readAt,readAt,show z+i+1+u+d=e-↑(t+k : Nat)+a+u by unfold z a; omega,
      show e-↑(t+k : Nat)+a+u+1=e-↑(t+k : Nat)+(a+1)+u by omega,
      later _ (by unfold a; omega),later _ (by unfold a; omega)]
  change readAt P (evol x (t+k+u)) (z+i+1+u+d) =
    G (readAt P (evol x (t+n*2^m)) (z+i+1+u+(-1)))
      (readAt P (evol x (t+n*2^m)) (z+i+1+u+0))
      (readAt P (evol x (t+n*2^m)) (z+i+1+u+1)) at eq
  rw [after,past _ (by decide),past _ (by decide),past _ (by decide),
    show i+1+(-1)=i by omega,show i+1+0=i+1 by omega,show i+1+1=i+2 by omega] at eq
  exact eq.symm

/-- Inside every arithmetic progression of tested ages there is a whole
subprogression on which *each row separately* forces the standard answer.
The lag and displacement are fixed. The elementary table may depend on age. -/
theorem forcing_progression {x : Row} {L R : Int} (s : Seed x L R) (a q T D : Nat)
    (hq : 0 < q) {P : Code} (nc : ¬ Constant P) {k : Nat} (pos : 0 < k) (d : Int) :
    ∃ r m : Nat, T ≤ a+q*r ∧ ∀ n : Nat, ∀ G : ECA,
      OnRow x L R D (a+q*(r+n*2^m)) P k d G → Standard P k d G := by
  have fin : Rule30PeriodTwoSideways.FinConfig x := by
    refine ⟨L.natAbs+R.natAbs,fun i hi => ?_⟩
    by_cases h : i < L
    · exact s.west i h
    exact s.east i (by omega)
  obtain ⟨e,be,he⟩ := Rule30FiniteConfigs.exists_leftmost fin ⟨R,s.tip⟩
  have el : L ≤ e := by
    by_cases h : e < L
    · have := s.west e h; simp [be] at this
    omega
  obtain ⟨N,A,rigid⟩ := edge he be nc k pos d
  have z (t : Nat) : Ld x e 0 t = true := by
    simpa [Ld] using Rule30FiniteConfigs.evol_left_edge be he t
  have tail : TailLeft (Ld x e) := by
    refine ⟨⟨0,fun t _ => z t⟩,⟨1,fun t ht => ?_⟩,fun j => ⟨0,fun t _ => Ld_step j t⟩⟩
    obtain ⟨r,rfl⟩ : ∃ r, t = r+1 := ⟨t-1,by omega⟩
    rw [Ld_one_succ he,z]; rfl
  obtain ⟨b,hb,B,hB⟩ := tail_black_unbounded tail (N+3+D)
  let u := T+A+B+b+e.natAbs+R.natAbs+1
  let t := a+q*u
  have hu : u ≤ q*u := Nat.le_mul_of_pos_left _ hq
  have large : T ≤ t ∧ A ≤ t ∧ B ≤ t ∧ e-t+b < R+t := by
    unfold t; unfold u at *; omega
  let m := (R+t-(e-t)+N+d.natAbs+k+6).toNat
  let c := N+D+2
  refine ⟨u+c*2^m,m,by rw [Nat.mul_add]; unfold t at large; omega,fun n G ok => ?_⟩
  have eq : a+q*(u+c*2^m+n*2^m) = t+(q*(c+n))*2^m := by
    unfold t
    rw [Nat.add_assoc u,← Nat.add_mul,Nat.mul_add,← Nat.mul_assoc, ← Nat.add_assoc a]
  rw [eq] at ok
  have gap : c ≤ q*(c+n)*2^m := Nat.le_trans (by omega : c ≤ c+n)
    (Nat.le_trans (Nat.le_mul_of_pos_left _ hq) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
  exact rigid t large.2.1 G
    (transport s el hb (hB t large.2.2.1) large.2.2.2 (Nat.le_refl m) gap ok)

/-- A single phase of any positive modulus suffices, independently of
the lag. This includes sampling every even number of ticks. -/
theorem sampled_iff {x : Row} {L R : Int} (s : Seed x L R) (a q T D : Nat)
    (hq : 0 < q) {P : Code} (nc : ¬ Constant P) {k : Nat} (pos : 0 < k) (d : Int) (G : ECA) :
    (∀ n : Nat, T ≤ a+q*n → OnRow x L R D (a+q*n) P k d G) ↔
      k = 1 ∧ d = 0 ∧ ∃ f, Pick P f ∧ G = conjugate f := by
  constructor
  · intro ok
    obtain ⟨r,m,hr,force⟩ := forcing_progression s a q T D hq nc pos d
    have h := force 0 G
    simp only [Nat.zero_mul,Nat.add_zero] at h
    exact h (ok r hr)
  · rintro ⟨rfl,rfl,f,p,rfl⟩ n _ i _
    have inv (v : Bool) : xor (xor v f) f = v := by cases v <;> cases f <;> rfl
    rcases p with p|p <;>
      simp [Law,readAt,elementary,conjugate,evol,p,inv,Int.sub_eq_add_neg,Int.add_assoc]

end Ruliology.CellularAutomata.Rule30SampledPairs
