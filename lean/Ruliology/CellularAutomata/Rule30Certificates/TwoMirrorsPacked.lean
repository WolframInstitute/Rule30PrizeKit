module
public meta import Lean.Elab.Term
public import Ruliology.CellularAutomata.Rule30Prize

/-!
Data for the simultaneous two-question observer. The literal reader
only constructs Nat literals. The data are untrusted. The kernel checks
all the equations used in the proof in Rule30TwoMirrors.
-/
namespace Ruliology.CellularAutomata.Rule30TwoMirrors
set_option maxRecDepth 8000
set_option Elab.async false
set_option maxHeartbeats 0


open Lean Elab Term
/- The certificate bytes are encoded as RFC 1924 base85 over raw DEFLATE.
   All decoding occurs during elaboration; the results are ordinary Nat
   literals. A corrupt payload cannot bypass the kernel's certificate checks. -/
private meta def from85 (s : String) : ByteArray := Id.run do
  let alphabet := "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz!#$%&()*+-;<=>?@^_`{|}~".toUTF8
  let mut digits := Array.replicate 256 0
  for i in [:alphabet.size] do digits := digits.set! alphabet[i]!.toNat i
  let mut out := ByteArray.empty
  let src := s.toUTF8
  for i in [: (src.size+4)/5] do
    let start := i*5
    let count := min 5 (src.size-start)
    let mut v := 0
    for j in [:5] do
      v := v*85 + (if j < count then digits[src[start+j]!.toNat]! else 84)
    for j in [:count-1] do
      out := out.push (UInt8.ofNat (v >>> (24-8*j)))
  return out

private meta def peekBits (src : ByteArray) (p : Nat) : Nat :=
  let i := p / 8
  ((src[i]?.getD 0).toNat ||| ((src[i+1]?.getD 0).toNat <<< 8) |||
    ((src[i+2]?.getD 0).toNat <<< 16)) >>> (p % 8)

private meta def bits (src : ByteArray) (n : Nat) : StateT Nat (Except String) Nat := do
  let p ← get
  if p+n > src.size*8 then throw "truncated mirror certificate"
  set (p+n)
  return peekBits src p &&& ((1 <<< n)-1)

private meta def huffman (lens : Array Nat) : Nat × Array (Nat × Nat) := Id.run do
  let width := lens.foldl max 0
  let mut counts := Array.replicate (width+1) 0
  let mut next := counts
  for n in lens do
    if n != 0 then counts := counts.modify n (·+1)
  for i in [1:width+1] do
    next := next.set! i ((next[i-1]! + counts[i-1]!) * 2)
  let mut table := Array.replicate (1 <<< width) (0, 0)
  for i in [:lens.size] do
    let n := lens[i]!
    if n != 0 then
      let c := next[n]!
      next := next.set! n (c+1)
      let mut rev := 0
      for j in [:n] do rev := (rev <<< 1) ||| ((c >>> j) &&& 1)
      for j in [:1 <<< (width-n)] do
        table := table.set! (rev ||| (j <<< n)) (i,n)
  return (width,table)

private meta def symbol (src : ByteArray) (h : Nat × Array (Nat × Nat)) :
    StateT Nat (Except String) Nat := do
  let p ← get
  let (v,n) := h.2[peekBits src p &&& ((1 <<< h.1)-1)]!
  if n == 0 || p+n > src.size*8 then throw "invalid mirror Huffman code"
  set (p+n)
  return v

private meta def inflate (src : ByteArray) : StateT Nat (Except String) ByteArray := do
  let mut out := ByteArray.empty
  let mut final := 0
  while final == 0 do
    final ← bits src 1
    let kind ← bits src 2
    if kind == 0 then
      modify fun p => ((p+7)/8)*8
      let n ← bits src 16
      let inv ← bits src 16
      if (n ^^^ inv) != 65535 then throw "invalid mirror stored block"
      for _ in [:n] do out := out.push (UInt8.ofNat (← bits src 8))
    else
      let mut lh := #[]
      let mut dh := #[]
      if kind == 1 then
        lh := (Array.replicate 144 8 ++ Array.replicate 112 9 ++
          Array.replicate 24 7 ++ Array.replicate 8 8)
        dh := Array.replicate 32 5
      else if kind == 2 then
        let nl := (← bits src 5)+257
        let nd := (← bits src 5)+1
        let nc := (← bits src 4)+4
        let order := #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]
        let mut lengths := Array.replicate 19 0
        for j in [:nc] do lengths := lengths.set! order[j]! (← bits src 3)
        let cl := huffman lengths
        let mut all : Array Nat := #[]
        while all.size < nl+nd do
          let v ← symbol src cl
          if v < 16 then all := all.push v else
            let n ← if v == 16 then do pure ((← bits src 2)+3)
                    else if v == 17 then do pure ((← bits src 3)+3)
                    else do pure ((← bits src 7)+11)
            let x := if v == 16 then all[all.size-1]! else 0
            for _ in [:n] do all := all.push x
        if all.size != nl+nd then throw "invalid mirror code lengths"
        lh := all.extract 0 nl
        dh := all.extract nl all.size
      else throw "invalid mirror compression block"
      let lit := huffman lh
      let dist := huffman dh
      repeat
        let v ← symbol src lit
        if v < 256 then out := out.push (UInt8.ofNat v)
        else if v == 256 then break
        else
          if v > 285 then throw "invalid mirror match length"
          let j := v-257
          let lb := #[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258]
          let n := lb[j]! + (← bits src (if j == 28 then 0 else j/4-1))
          let d ← symbol src dist
          if d >= 30 then throw "invalid mirror match distance"
          let e := d/2-1
          let k := if d < 4 then d+1 else ((2+d%2) <<< e) + 1
          let k := k + (← bits src e)
          if k > out.size then throw "mirror match before beginning of block"
          for _ in [:n] do out := out.push out[out.size-k]!
  return out

/- The packed swap masks omit the upper half of each lane pair. -/
private meta def expandLanes (src : ByteArray) (dist : Nat) : ByteArray := Id.run do
  if dist == 0 then return src
  let mut out := ByteArray.empty
  if dist >= 8 then
    let width := dist/8
    for i in [:src.size] do
      out := out.push src[i]!
      if (i+1)%width == 0 then
        for _ in [:width] do out := out.push 0
  else
    for c in src do
      for half in [:2] do
        let mut v := 0
        for j in [:4/dist] do
          let w := (c.toNat >>> (half*4+j*dist)) &&& ((1 <<< dist)-1)
          v := v ||| (w <<< (2*j*dist))
        out := out.push (UInt8.ofNat v)
  return out

private meta def bytesNat (src : ByteArray) : Nat := Id.run do
  let mut out := 0
  let mut word := 0
  let mut n := 0
  for j in [:src.size] do
    word := word*256 + src[src.size-1-j]!.toNat
    n := n+8
    if n == 512 then
      out := (out <<< n) ||| word
      word := 0
      n := 0
  return (out <<< n) ||| word

elab "mirrorPacked%" d:num n:num payload:str : term => do
  match (inflate (from85 payload.getString)).run 0 with
  | .error e => throwError e
  | .ok (src, _) =>
    if src.size != n.getNat then throwError "incorrect packed mirror certificate length"
    return mkRawNatLit (bytesNat (expandLanes src d.getNat))

@[expose] public section
/- The information recorded in one lane of a mask is one Boolean.
The same calculation checks every controller state at once. -/
structure Triple where
  l : Nat
  m : Nat
  r : Nat

structure Tape where
  a : Triple
  b : Triple
  c : Triple

structure Col where
  lo : Nat
  hi : Nat
  u : Triple
  v : Triple

structure Slot where
  key : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat
  val : Col

structure Switch where
  dist : Nat
  mask : Nat
  swap : Bool

end
end Ruliology.CellularAutomata.Rule30TwoMirrors
