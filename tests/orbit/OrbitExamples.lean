module

public import Ruliology.CellularAutomata.Rule30DrivenLeftComplexity
public import Ruliology.CellularAutomata.Rule30Orbit.Leading
public import Ruliology.CellularAutomata.Rule30Orbit.WestTree
public import Ruliology.CellularAutomata.Rule30Window

/-!
# Finite regression examples

These tests exercise the packed row and fork predicates on particular rows and ages.
The catalog does not import them.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.Coupled
open Rule30Jen

def row19 : Nat := 0x5e24236c93ceb41f83f79a3ea109ddeb9aaf86f5d4a3a85115ad85708df1c5f7ee293f4bddb717dec7d5e77e84c51176fba8c8613ae61f7e1e62fafee9cbddc96189de43e43e43ea2e89ce1fab8aa09343f8bdb4551de76c422afa84040927156f2aca9f3631a5de0ef14f2881f433a145db18ac7f6f20b59e6b897bd9fc764b674b973
def row16 : Nat := 0xe285fba460bacb0be7d6d6f399d1a1ca2b09122f90889615fecca29cbfd65cf304f9c0ac8ecd23c79eebe79aabeaf93eb5507ecd03f211c053bf689de43e43e43ea2e89ce1fab8aa09343f8bdb4551de76c422afa84040927156f2aca9f3631a5de0ef14f2881f433a145db18ac7f6f20b59e6b8256925

def mark (m t : Nat) : Bool :=
  decide (t=0 ∨ (45 ≤ t ∧ (t-45)%24=0 ∧ t≤45+24*m) ∨ t=90+24*m)

def Fits (z o n m : Nat) : Prop :=
  ∀ t<n, evolve (unpack z o) t 0 = decide (t%3≠0) ∧
    (t%3=0 → (!(evolve (unpack z o) t 1)) = mark m t)

def chk (m : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | n+1, z, o, t =>
    (unpack z o 0 == decide (t%3≠0)) &&
    ((decide (t%3≠0)) || ((!unpack z o 1) == mark m t)) &&
    chk m n (tick z) (o+1) (t+1)

theorem chk_sound {z o n m : Nat} (h : chk m n z o 0 = true) : Fits z o n m := by
  have check : ∀ n t, chk m n (run z t) (o+t) t = true →
      ∀ j<n, evolve (unpack z o) (t+j) 0 = decide ((t+j)%3≠0) ∧
        ((t+j)%3=0 → (!(evolve (unpack z o) (t+j) 1)) = mark m (t+j)) := by
    intro n
    induction n with
    | zero => intro t _ j hj; omega
    | succ n ih =>
      intro t ht j hj
      simp only [chk, Bool.and_eq_true, beq_iff_eq] at ht
      cases j with
      | zero =>
        rw [Nat.add_zero, ← run_sound]
        exact ⟨ht.1.1, fun hz => by simpa [hz] using ht.1.2⟩
      | succ j =>
        rw [show t+(j+1)=t+1+j by omega]
        exact ih (t+1) ht.2 j (by omega)
  simpa [Fits] using check n 0 h

set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem plateau : Fits row19 525 525 19 ∧
    H row19 525 100 275 = 46 ∧ H row19 525 250 275 = 46 :=
  ⟨chk_sound (by decide +kernel), by decide +kernel, by decide +kernel⟩

theorem two_markers : Fits row16 477 477 16 ∧
    H row16 477 100 227 = 46 ∧ H row16 477 250 227 = 69 :=
  ⟨chk_sound (by decide +kernel), by decide +kernel, by decide +kernel⟩

end Ruliology.CellularAutomata.Rule30Orbit.Coupled

namespace Ruliology.CellularAutomata.Rule30Orbit.Seed
open Rule30Jen Rule30Prize Rule30DrivenLeftComplexity Coupled WestTree

def visit : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | n+1, t, z, a =>
      let z' := tick z
      let inj := z.testBit t && z'.testBit (t+1)
      (1 <<< (a%1024)) ||| visit n (t+1) z' (G a ^^^ (if inj then 1 else 0))

theorem visit_sound (n t k : Nat) :
    (visit n t (run 1 t) (leftInt t)).testBit k = true ↔
      ∃ i, t≤i ∧ i<t+n ∧ low i 10 = k := by
  induction n generalizing t with
  | zero => simp [visit]; omega
  | succ n ih =>
    have ctr (i : Nat) : (run 1 i).testBit i = center i := by
      have e := congrFun (singleton i) 0
      simpa [unpack,center] using e
    have bit (x : Nat) : ((1:Nat) <<< x).testBit k = true ↔ x=k := by
      rw [Nat.testBit_shiftLeft]
      by_cases h : x=k
      · simp [h]
      by_cases j : k<x
      · simp [h,show ¬ k≥x by omega]
      · rw [show k-x=(k-x-1)+1 by omega,Nat.testBit_succ]
        simp [h]
    rw [visit]
    change (((1:Nat) <<< (leftInt t%1024)) ||| visit n (t+1) (run 1 (t+1))
      (G (leftInt t) ^^^ (if (run 1 t).testBit t && (run 1 (t+1)).testBit (t+1) then 1 else 0))).testBit k = true ↔ _
    rw [ctr,ctr,←singleton_leftInt_step,Nat.testBit_or,Bool.or_eq_true,bit,ih]
    change (low t 10 = k ∨ _) ↔ _
    constructor
    · rintro (e|⟨i,hi,hj,eq⟩)
      · exact ⟨t,by omega,by omega,e⟩
      · exact ⟨i,by omega,by omega,eq⟩
    · rintro ⟨i,hi,hj,e⟩
      by_cases ti : i=t
      · subst i;exact .inl e
      · exact .inr ⟨i,by omega,by omega,e⟩

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

def seen := 0xf652639de3d499b46ed3af9fb7f7fe7d0d87c557d4febedaadb9f1cb7ef69e87da596b37bf890cdfb4fee0fa85d7b3e91fffbe98ceb74ba55ffdbb64d5b33b9bf64e7fae5ae94ffdf6cf5376fb13c6fdbfb77ffe33d0beb5b7effdd9a65cfe5f9b6b67f4e5f77b1f7cf6fb5b6d0947c5dddadd60df7eb3540366ddd7da41baef

theorem coverage (k : Nat) :
    seen.testBit k=true ↔ ∃ t, t<1024 ∧ low t 10=k := by
  have hit : visit 1024 0 1 0 = seen := by decide +kernel
  have e := visit_sound 1024 0 k
  have z : leftInt 0 = 0 := by rfl
  rw [z,show run 1 0=1 from rfl,hit] at e
  simpa using e

def addr : Array Nat := #[0, 320, 128, 192, 1, 257, 513, 769, 2, 66, 130, 194, 3, 835, 387, 195, 260, 68, 388, 196, 5, 325, 389, 453, 6, 70, 134, 454, 7, 327, 135, 455, 520, 72, 136, 200, 9, 73, 137, 201, 266, 330, 138, 458, 11, 331, 907, 203, 12, 76, 652, 204, 13, 77, 653, 205, 270, 590, 142, 206, 15, 79, 399, 975, 16, 592, 144, 208, 529, 81, 401, 209, 274, 82, 658, 210, 275, 83, 147, 467, 276, 84, 404, 212, 533, 85, 917, 213, 22, 86, 662, 214, 535, 343, 663, 215, 536, 88, 152, 216, 25, 89, 409, 473, 282, 90, 154, 218, 27, 91, 155, 475, 28, 92, 412, 476, 285, 349, 157, 221, 30, 94, 158, 222, 31, 95, 415, 223, 32, 864, 160, 736, 33, 353, 161, 481, 34, 354, 418, 226, 291, 355, 163, 483, 36, 356, 164, 228, 549, 101, 421, 229, 38, 102, 166, 230, 39, 359, 679, 231, 40, 104, 168, 232, 553, 361, 169, 233, 42, 106, 938, 234, 43, 107, 171, 491, 44, 108, 172, 492, 301, 365, 173, 237, 46, 110, 174, 238, 47, 175, 303, 943, 304, 368, 432, 240, 49, 113, 177, 241, 50, 370, 178, 498, 307, 115, 435, 243, 564, 116, 180, 756, 53, 373, 181, 245, 54, 118, 182, 246, 567, 183, 311, 439, 56, 312, 568, 824, 57, 377, 441, 249, 314, 122, 186, 506, 571, 123, 187, 251, 316, 124, 188, 252, 317, 381, 189, 509, 574, 126, 190, 510, 319, 127, 447, 255]

def depth (r : Nat) :=
  if r=1 ∨ r=56 then 8 else if r=47 ∨ r=55 then 7 else 6

private theorem lookup : ∀ r : Fin 64, ∀ j : Fin 4,
    let k := addr[4*r.val+j.val]!
    let d := depth r.val
    seen.testBit k=true ∧ d+2≤10 ∧ k%64=r.val ∧ k%2^d=r.val ∧
      k%2^(d+2)=r.val+2^d*j.val := by decide +kernel

private theorem down {i w n r : Nat} (h : low i n = r) (le : w≤n) :
    low i w = r%2^w := by
  rw [←h, low, low, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 le)]

private def num (b : Four) := b.1.toNat+2*b.2.toNat
private theorem small (b : Four) : num b<4 := by
  rcases b with ⟨x,y⟩
  cases x <;> cases y <;> decide
private theorem inj (r d : Nat) (b c : Four)
    (eq : r+2^d*num b=r+2^d*num c) : b=c := by
  have h := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos d) (Nat.add_left_cancel eq)
  rcases b with ⟨x,y⟩
  rcases c with ⟨z,t⟩
  cases x <;> cases y <;> cases z <;> cases t <;> first | rfl | contradiction

private theorem monotone {S R : Nat → Prop} {h : Nat} (tr : Tree S h)
    (sub : ∀ t, S t → R t) : Tree R h := by
  induction h generalizing S R with
  | zero =>
    obtain ⟨t,ht⟩ := tr
    exact ⟨t,sub t ht⟩
  | succ h ih =>
    obtain ⟨w,x,y,injection,all⟩ := tr
    exact ⟨w,x,y,injection,fun b => ih (all b) (fun t ht => ⟨sub t ht.1,ht.2⟩)⟩

def Level (w h : Nat) :=
  ∀ r<2^w, Tree (fun i => i<1024 ∧ low i w = r) h

theorem base : Level 6 1 := by
  intro r hr
  let d := depth r
  refine ⟨d,r,fun b => r+2^d*num b,inj _ _,?_⟩
  intro b
  have entry := lookup ⟨r,hr⟩ ⟨num b,small b⟩
  dsimp only at entry
  obtain ⟨seenK,le,a,x,y⟩ := entry
  obtain ⟨i,hi,eq⟩ := (coverage _).mp seenK
  exact ⟨i,⟨hi,(down eq (show 6≤10 by decide)).trans a⟩,
    (down eq (show d≤10 by dsimp [d];omega)).trans x,(down eq le).trans y⟩

theorem raise {w h : Nat} (a : Level (w+2) h) : Level w (h+1) := by
  intro r hr
  refine ⟨w,r,fun b => r+2^w*num b,inj _ _,?_⟩
  intro b
  have lt : r+2^w*num b < 2^(w+2) := by
    have e := Nat.mul_le_mul_left (2^w) (show num b ≤ 3 from Nat.le_of_lt_succ (small b))
    rw [Nat.pow_add,show 2^2=4 by decide]
    omega
  apply monotone (a _ lt)
  intro i hi
  have v := down hi.2 (show w≤w+2 by omega)
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr] at v
  exact ⟨⟨hi.1,v⟩,v,hi.2⟩

theorem seed_four : Tree (fun t => t<1024) 4 := by
  have lv : Level 0 4 := raise (raise (raise base))
  exact monotone (lv 0 (by decide)) fun _ h => h.1

/-- A full four-step extension tree does not require the full 8-bit vocabulary. -/
theorem gap : ¬ ∃ i, i<1024 ∧ low i 8=129 := by
  rintro ⟨i,hi,e⟩
  let k := low i 10
  have lt : k < 1024 := Nat.mod_lt _ (by decide : 0<2^10)
  have md : k%256=129 := (down (r:=k) (i:=i) (n:=10) rfl (show 8≤10 by decide)).symm.trans e
  have bit := (coverage k).mpr ⟨i,hi,rfl⟩
  have opts : k=129 ∨ k=385 ∨ k=641 ∨ k=897 := by omega
  rcases opts with q|q|q|q <;> rw [q] at bit <;> revert bit <;> decide +kernel

end Ruliology.CellularAutomata.Rule30Orbit.Seed

namespace Ruliology.CellularAutomata.Rule30Orbit.Sharp
open Coupled

def pulsesA : List Nat := [0, 24, 69, 93, 117, 141, 165, 189, 213, 237, 261, 285, 309, 333, 357, 381, 405, 429, 453]
def zA : Nat := 0x3eb0bbf03c0b8e08c4c72dfcd7703a51e627ec1e04443088b5ad65421a5cefda9fed86b847ae2e4dcf7efaba9a4867a9e89e40212f598708fbdf98c4ef21f2e2b9a0958d0c1d98dcf76d4e27dc6378c575aaeb2f2b9802df70726dafe212e6156cef74f3a79440fa19d0a2ed8c563fb7905acf35c4bdecf9
def pulsesB : List Nat := [0, 24, 69, 93, 117, 141, 165, 189, 213, 237, 261, 285, 309, 333, 357, 381, 405, 429, 453, 477]
def zB : Nat := 0x68cc58708c8569fb9c922d2a0ab14d8939a65a6cefa78f063f46c3e01fa1327d84627cb7199c18ec9390213000c1b91dddc80371b120060e69d34344ef21f2e2b9a0958d0c1d98dcf76d4e27dc6378c575aaeb2f2b9802df70726dafe212e6156cef74f3a79440fa19d0a2ed8c563fb7905acf35c4bdecfe
def pulsesC : List Nat := [0, 24, 48, 72, 117, 141, 165, 189, 213, 237, 261, 285, 309, 333, 357, 381, 405, 429, 453, 477]
def zC : Nat := 0x7db12ffdc656efec8218524a324e636cbe30abb37ba72793fa9f13a87ce0dface7c9a98fbb1913c06ec39603a07e64790bc378f7d6748b2057f2dd44ef21f2e2b9a066f14bc4ed6709693f8bbc7edf74ee05a4c0264f1e407bb6588d70c5fdf08b8709c4e68f9fe6ac159897fb3aadba1086d37e4522c922
def pulsesD : List Nat := [0, 24, 48, 72, 96, 120, 144, 168, 192, 216, 240, 264, 288, 312, 336, 360, 384, 408, 432, 456]
def zD : Nat := 0x369376c836680526d169e591e493a859e66cb058fcd55211598da787deb299a7cffbfcd1760beab96f30e523054ca03c5002535f6b951e271476ad44ef21f2e2b9a066f14bc4ed67f49082993fdf1f67a461ac1425a4eddbae86a98552e04a91cb1787d1c7c161ccefcb70a02c9e4c5f38797e72f608c651
def Fits (z o n : Nat) (m : List Nat) : Prop :=
  ∀ t<n, evolve (unpack z o) t 0 = decide (t%3≠0) ∧
    (t%3=0 → (!(evolve (unpack z o) t 1)) = m.contains t)

def chk (m : List Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | n+1, z, o, t =>
    (unpack z o 0 == decide (t%3≠0)) &&
    ((decide (t%3≠0)) || ((!unpack z o 1) == m.contains t)) &&
    chk m n (tick z) (o+1) (t+1)

theorem chk_sound {z o n : Nat} {m : List Nat} (h : chk m n z o 0 = true) : Fits z o n m := by
  have check : ∀ n t, chk m n (run z t) (o+t) t = true →
      ∀ j<n, evolve (unpack z o) (t+j) 0 = decide ((t+j)%3≠0) ∧
        ((t+j)%3=0 → (!(evolve (unpack z o) (t+j) 1)) = m.contains (t+j)) := by
    intro n
    induction n with
    | zero => intro t _ j hj; omega
    | succ n ih =>
      intro t ht j hj
      simp only [chk, Bool.and_eq_true, beq_iff_eq] at ht
      cases j with
      | zero =>
        rw [Nat.add_zero, ← run_sound]
        exact ⟨ht.1.1, fun hz => by simpa [hz] using ht.1.2⟩
      | succ j =>
        rw [show t+(j+1)=t+1+j by omega]
        exact ih (t+1) ht.2 j (by omega)
  simpa [Fits] using check n 0 h

set_option maxRecDepth 65536
set_option maxHeartbeats 32000000


def west (z w : Nat) := (z >>> (480-w)) % 2^w

def Split (x y w : Nat) := west x w = west y w ∧ west x (w+1) ≠ west y (w+1)

theorem west_sound (z w k : Nat) (h : k<w) (v : w≤480) :
    (west z w).testBit k = unpack z 480 ((k:Int)-w) := by
  rw [west, Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,unpack]
  rw [ite_eq_left (by omega : 0 ≤ ((480:Nat):Int)+((k:Int)-w))]
  rw [show (((480:Nat):Int)+((k:Int)-w)).toNat=480-w+k by omega]
  simp [h]

theorem four_episodes :
    Fits zA 480 480 pulsesA ∧ Fits zB 480 480 pulsesB ∧
    Fits zC 480 480 pulsesC ∧ Fits zD 480 480 pulsesD :=
  ⟨chk_sound (by decide +kernel),chk_sound (by decide +kernel),
    chk_sound (by decide +kernel),chk_sound (by decide +kernel)⟩

theorem radius :
    Split zA zC 48 ∧ Split zA zB (48+429) ∧ Split zC zD 96 := by
  unfold Split
  decide +kernel
end Ruliology.CellularAutomata.Rule30Orbit.Sharp

namespace Ruliology.CellularAutomata.Rule30Orbit.WidthWitness
open Rule30DrivenLeftComplexity
def drive (t : Nat) : Bool := decide (t % 3 = 1)
def row (a t : Nat) : Nat := drivenL a drive t
def parity (a t : Nat) : Bool := (row a t).testBit 0

private theorem xor_cancel (a b c : Bool) : xor a c = xor b c ↔ a = b := by
  cases a <;> cases b <;> cases c <;> decide

/-- For two finite seeds under the same driver, an exact finite near-wall
parity word determines precisely the corresponding number of low bits. -/
theorem prefix_iff_residue (a b n : Nat) :
    (∀ t < n, parity a t = parity b t) ↔ a % 2^n = b % 2^n := by
  constructor
  · intro h
    have lower : ∀ d t, t+d < n → (row a t).testBit d = (row b t).testBit d := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        intro t ht
        cases d with
        | zero => exact h t (by omega)
        | succ d =>
          cases d with
          | zero =>
            have next := ih 0 (by omega) (t+1) (by omega)
            change (drivenL a drive (t+1)).testBit 0 = (drivenL b drive (t+1)).testBit 0 at next
            rw [testBit_drivenL_succ_zero, testBit_drivenL_succ_zero] at next
            have same := ih 0 (by omega) t (by omega)
            change (drivenL a drive t).testBit 0 = (drivenL b drive t).testBit 0 at same
            rw [same] at next
            exact (xor_cancel _ _ _).mp ((xor_cancel _ _ _).mp next)
          | succ d =>
            have next := ih (d+1) (by omega) (t+1) (by omega)
            change (drivenL a drive (t+1)).testBit (d+1) =
              (drivenL b drive (t+1)).testBit (d+1) at next
            rw [testBit_drivenL_succ_succ, testBit_drivenL_succ_succ] at next
            have near := ih d (by omega) t (by omega)
            have mid := ih (d+1) (by omega) t (by omega)
            change (drivenL a drive t).testBit d = (drivenL b drive t).testBit d at near
            change (drivenL a drive t).testBit (d+1) = (drivenL b drive t).testBit (d+1) at mid
            rw [near, mid] at next
            exact (xor_cancel _ _ _).mp next
    apply Nat.eq_of_testBit_eq
    intro d
    by_cases hd : d < n
    · simpa [Nat.testBit_mod_two_pow, hd, row, drivenL] using lower d 0 (by omega)
    · simp [Nat.testBit_mod_two_pow, hd]
  · intro h
    have lower : ∀ t d, t+d < n → (row a t).testBit d = (row b t).testBit d := by
      intro t
      induction t with
      | zero =>
        intro d hd
        have eq := congrArg (fun x => x.testBit d) h
        simpa [row, drivenL, Nat.testBit_mod_two_pow, show d < n by omega] using eq
      | succ t ih =>
        intro d hd
        unfold row
        cases d with
        | zero =>
          rw [testBit_drivenL_succ_zero, testBit_drivenL_succ_zero]
          have i0 := ih 0 (by omega)
          have i1 := ih 1 (by omega)
          unfold row at i0 i1
          rw [i0, i1]
        | succ d =>
          rw [testBit_drivenL_succ_succ, testBit_drivenL_succ_succ]
          have i1 := ih d (by omega)
          have i2 := ih (d+1) (by omega)
          have i3 := ih (d+2) (by omega)
          unfold row at i1 i2 i3
          rw [i1, i2, i3]
    intro t ht
    exact lower t 0 (by omega)

private def step (t a : Nat) : Nat := G a ^^^ (if drive t then 1 else 0)

private def check (trace : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, t, a => (a.testBit 0 == trace t) && check trace n (t+1) (step t a)

private theorem check_sound (trace : Nat → Bool) {a : Nat} :
    ∀ n t, check trace n t (row a t)=true → ∀ j<n, parity a (t+j)=trace (t+j) := by
  intro n
  induction n with
  | zero => intro t h j hj; omega
  | succ n ih =>
    intro t h j hj
    simp only [check, Bool.and_eq_true, beq_iff_eq] at h
    cases j with
    | zero => simpa only [Nat.add_zero, parity] using h.1
    | succ j =>
      have stepEq : step t (row a t) = row a (t+1) := by rfl
      have later := ih (t+1) (by simpa only [stepEq] using h.2) j (by omega)
      simpa only [show t+1+j=t+(j+1) by omega] using later


def x := 0x4071eb6bdb17d2a13a3bd273a198c3803a620cfdcab4c7e7a31e2d5e01f602097774476a2153fecc4cc7f2e78fb8676f519fb2025f136a3c9ad0648d1c39546558dd0d1e734316fe1e0896939c3f0cc2df0c8289becb23fb4f12fe8236dbe309ec77b233a6650a5bb2e131f3447fe3c405ad8aafdb4903cc1f8a8ad79055c3e441ab2ad59910578e8c2ed26f02539cc758d208faa0c7f0285411fc8c368abd49c363e0b832b43adcf58ec76a561d5e1e373177492d483acf35a09edfc6a31b7450b985f0229e51ee0f74b18d9f2a6a9ed51c9204042bea8846dcf71545b7a3f85920aa3abf0e722e8af84f84f84f7
def y := 0x460c61345ae549b5e8d69f5ed7f7845c92ce01f9a873a09023f8c212cc7dda9376f413cb1c930f42a7ee12d8126dbd09e9eaa5a8b548cced9e95860a4620851eeb4a8c99bfb552c1d18cff726468ff18fdff19f6f28e0949c037aeedc1cd7aa44ded3f0a2b1effe3909802568fa23186e44fe9c1a9ac31ba01a53c34584dd79681ab2ad59910578e8c2ed26f02539cc758d208faa0c7f0285411fc8c368abd49c363e0b832b43adcf58ec76a561d5e1e373177492d483acf35a09edfc6a31b7450b985f0229e51ee0f74b18d9f2a6a9ed51c9204042bea8846dcf71545b7a3f85920aa3abf0e722e8af84f84f84f7
def z := 0x34071eb6bdb17d2a13a3bd273a198c3803a620cfdcab4c7e7a31e2d5e01f602097774476a2153fecc4cc7f2e78fb8676f519fb2025f136a3c9ad0648d1c39546558dd0d1e734316fe1e0896939c3f0cc2df0c8289becb23fb4f12fe8236dbe309ec77b233a6650a5bb2e131f3447fe3c405ad8aafdb4903cc1f8a8ad79055c3e441ab2ad59910578e8c2ed26f02539cc758d208faa0c7f0285411fc8c368abd49c363e0b832b43adcf58ec76a561d5e1e373177492d483acf35a09edfc6a31b7450b985f0229e51ee0f74b18d9f2a6a9ed51c9204042bea8846dcf71545b7a3f85920aa3abf0e722e8af84f84f84f7
def p : List Nat := [0, 15, 23, 31, 39, 47, 55, 63, 71, 79, 87, 95, 103, 111, 119, 127, 135, 143, 158, 166, 174, 182, 190, 198, 206, 214, 222, 230, 238, 246, 254, 262, 270, 278, 286, 301, 309, 317, 325, 333, 341, 349, 357, 365, 373, 381, 389, 397, 405, 413, 421, 429, 437, 445, 453, 468, 476, 484, 492, 500, 508, 516, 524, 532, 540, 548, 556, 564, 572, 580, 588, 596, 604, 612, 620, 635]
def q : List Nat := [0, 15, 23, 31, 39, 47, 55, 63, 71, 79, 87, 95, 103, 111, 119, 127, 135, 143, 158, 166, 174, 182, 190, 198, 206, 214, 222, 230, 238, 246, 254, 262, 270, 278, 286, 294, 302, 310, 325, 333, 341, 349, 357, 365, 373, 381, 389, 397, 405, 413, 421, 429, 437, 445, 453, 468, 476, 484, 492, 500, 508, 516, 524, 532, 540, 548, 556, 564, 572, 580, 588, 596, 604, 612, 620, 635]

def word (pulses : List Nat) (t : Nat) : Bool :=
  if t%3=0 then pulses.contains (t/3) else decide (t%3=2)

def Fits (a : Nat) (pulses : List Nat) (n : Nat) : Prop :=
  ∀ t<n, parity a t = word pulses t

set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

private theorem checks : check (word p) 1911 0 z = true ∧
    check (word q) 1911 0 y = true := by decide +kernel

private theorem from_check (a : Nat) (P : List Nat) (v : check (word P) 1911 0 a=true) :
    Fits a P 1911 := by
  intro t ht
  simpa only [Nat.zero_add] using check_sound (word P) (a:=a) 1911 0 v t ht

/-- Each of these two 1908-tick observations fits a west row of
width exactly 1907. Their next three required head bits are 001.
The minimum widths afterwards are 1910 and 1907. -/
theorem width_separation :
    2^1906 ≤ x ∧ x < 2^1907 ∧ 2^1906 ≤ y ∧ y < 2^1907 ∧
    Fits x p 1908 ∧ Fits y q 1908 ∧
    z = x + 3*2^1908 ∧ 2^1909 ≤ z ∧ z < 2^1910 ∧
    (∀ a, Fits a p 1911 ↔ a%2^1911=z) ∧
    (∀ a, Fits a q 1911 ↔ a%2^1911=y) ∧
    (∀ a, Fits a p 1908 ↔ a%2^1908=x) ∧
    (∀ a, Fits a q 1908 ↔ a%2^1908=y) := by
  have ep := from_check z p checks.1
  have eq := from_check y q checks.2
  have iffmod (u : Nat) (s : List Nat) (h : Fits u s 1911) (n : Nat)
      (hn : n≤1911) (a : Nat) : Fits a s n ↔ a%2^n=u%2^n := by
    rw [←prefix_iff_residue]
    exact ⟨fun fit t ht => (fit t ht).trans (h t (by omega)).symm,
      fun hits t ht => (hits t ht).trans (h t (by omega))⟩
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    (iffmod z p ep 1908 (by decide) x).mpr (by decide +kernel),
    (iffmod y q eq 1908 (by decide) y).mpr rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [iffmod z p ep 1911 (by decide),show z%2^1911=z by decide +kernel]
  · intro a
    rw [iffmod y q eq 1911 (by decide),show y%2^1911=y by decide +kernel]
  · intro a
    rw [iffmod z p ep 1908 (by decide),show z%2^1908=x by decide +kernel]
  · intro a
    rw [iffmod y q eq 1908 (by decide),show y%2^1908=y by decide +kernel]
end Ruliology.CellularAutomata.Rule30Orbit.WidthWitness

namespace Ruliology.CellularAutomata.Rule30Orbit.DelayExample
open Rule30Jen Rule30Prize Rule30Window Leading LeadingStep UpperLanding
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

private theorem test : (∀ p : Fin 16, (row 160 23).testBit (149+p.val) =
    (row 160 148).testBit (149+p.val)) ∧
    (row 160 23).testBit 148 ≠ (row 160 148).testBit 148 ∧
    (row 160 23).testBit 165 ≠ (row 160 148).testBit 165 ∧
    (row 160 34).testBit 161 = (row 160 159).testBit 161 ∧
    (row 160 33).testBit 160 ≠ (row 160 158).testBit 160 := by decide +kernel

/-- On the actual singleton a radius-four win with western depth twelve
and first eastern difference five. The center already splits at offset ten. -/
theorem loose : Win 23 148 4 12 ∧ cell 23 5≠cell 148 5 ∧ center 33≠center 158 := by
  obtain ⟨f,w,e,a,b⟩ := test
  have common (i : Int) (l : -11≤i) (r : i≤4) : cell 23 i=cell 148 i := by
    have c := f ⟨(i+11).toNat,by omega⟩
    rw [row_testBit 160 23 (by decide),row_testBit 160 148 (by decide)] at c
    dsimp only at c
    rwa [show (↑(149+(i+11).toNat : Nat):Int)-↑(160:Nat)=i by omega] at c
  rw [row_testBit 160 23 (by decide),row_testBit 160 148 (by decide)] at w e
  rw [row_testBit 160 34 (by decide),row_testBit 160 159 (by decide)] at a
  rw [row_testBit 160 33 (by decide),row_testBit 160 158 (by decide)] at b
  exact ⟨⟨fun i l r => common i (by omega) (by omega),
    ⟨fun i l => common _ (by omega) (by omega),w⟩,.inr (.inr a)⟩,e,b⟩

theorem diagonal : Win 27 152 0 8 ∧ Equal 27 152 4 ∧ center 27=center 152 := by
  obtain ⟨w,d⟩ := (DelayLift.diagonal (t:=27) (s:=152) (k:=4) (d:=8)
    (by decide) (by decide)).mp loose.1
  exact ⟨w,d,w.1 0 (by decide) (by decide)⟩

end Ruliology.CellularAutomata.Rule30Orbit.DelayExample
