module
public import Ruliology.CellularAutomata.Rule30StripCertificates

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WindowEleven
open Rule30Jen Rule30Prize Rule30MaskedJen Rule30StripCertificates

def drive (p : Nat) : Bool := p == 7 || p == 9 || p == 10
def idx (d : Nat) := if d < 33 then d else 33 + d % 11
def nxt (i : Nat) := if i = 43 then 33 else i+1
def live (i : Nat) (s : List Bool) : Bool :=
  (([0xffffffffffffffff, 0xfbebfaebbb6afaeb, 0xaa6bba6bab6aba6b, 0xaa6bba6bab6aba2b, 0xaa6bb26bab6ab22b, 0xa86bb26ba96ab22b, 0xa86bb26ba96a322b, 0xa869b26ba968322b, 0x5496719752943117, 0xd2ebd0e99862c8c9, 0x1517059717154597, 0xe7c6e5c66684e5c6, 0x9aaa9aaa982a9aaa, 0xaa6aa26aaa62a26a, 0xa82aaa2aa82aaa2a, 0xaa2aa22aaa22222a, 0xa828a22aa820a22a, 0xa02aa22aa022222a, 0xa828a02aa820202a, 0x1014111510101115, 0x50c150c1904040c1, 0x506058702050587, 0x6746654666006546, 0x18a898a8982898a8, 0x2262226222622262, 0xa828a8288828a828, 0x2222222222222222, 0xa828a0288820a028, 0x2022222220222222, 0xa828a02888202028, 0x1010111110101111, 0x5041504110404041, 0x406048602040486, 0x4544454444004544, 0x1888188898081888, 0x2260026222420262, 0xa808a8288828a828, 0x2222222222222222, 0xa828a0288820a028, 0x2022222220222222, 0xa828a02888202028, 0x1010111110101111, 0x5041504110404041, 0x406048602040486] : List Nat).getD i 0).testBit (encList s)
def marked (i : Nat) (s : List Bool) : Bool :=
  (([0x4444444444004444, 0x888088888080888, 0x2220022222020222, 0xa808a0288820a028, 0x2022222220222222, 0xa828a02888202028, 0x2020222220202222, 0xa028a02880202028, 0x1010101110101011, 0x4041404100404041, 0x406040602040406] : List Nat).getD (i % 11) 0).testBit (encList s)
def output (p : Nat) (m : Bool) : Bool :=
  if p == 1 || p == 2 then m else p != 0 && p != 8
def update (i : Nat) (s : List Bool) (x : Bool) :=
  lin3 (drive (i % 11) :: (s ++ [x]))

def check (i : Nat) (s : List Bool) (x : Bool) : Bool :=
  let r := update i s x
  decide ((i = 0 → live i s = true) ∧ (live i s = true →
    live (nxt i) r = true ∧ (33 ≤ i →
    (marked i s = true → marked (nxt i) r = true) ∧
    (drive (i%11) || s.headD false) = output (i%11) (marked i s))))

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

theorem checked : (List.range 44).all (fun i =>
    (allLists 6).all fun s => [false,true].all (check i s)) = true := by decide +kernel

theorem facts (i : Nat) (hi : i < 44) (s : List Bool) (hs : s.length = 6) (x : Bool) :
    (i = 0 → live i s = true) ∧ (live i s = true →
    live (nxt i) (update i s x) = true ∧ (33 ≤ i →
    (marked i s = true → marked (nxt i) (update i s x) = true) ∧
    (drive (i%11) || s.headD false) = output (i%11) (marked i s))) := by
  have h := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
  have j := List.all_eq_true.mp h s (allLists_mem s 6 hs)
  have e := List.all_eq_true.mp j x (by cases x <;> simp)
  exact of_decide_eq_true e

theorem indexFacts (d : Nat) : idx d < 44 ∧ idx d % 11 = d % 11 ∧
    idx (d+1) = nxt (idx d) ∧ (33 ≤ d → 33 ≤ idx d) := by
  unfold idx nxt
  repeat' first | split | omega | apply And.intro


end Ruliology.CellularAutomata.Rule30WindowEleven
