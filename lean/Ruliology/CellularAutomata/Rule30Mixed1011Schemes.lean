module
public import Ruliology.CellularAutomata.Rule30Mixed1011Pass
/-! Variable-length Rule 30 blocks with two repeatable subwords.
Each block maps all strips down four nested envelopes. One exceptional
block can remain in V. The final envelope A synchronizes the observations. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Mixed1011
open Rule30StripCertificates

def U : Nat := 0xe7c6e5c66684e5c6
def V : Nat := 0x6746654666006546
def D : Nat := 0x6646644666006446
def A : Nat := 0x4444444444004444
def top : Nat := fullSet 6

structure Scheme where
  pre : Word
  loop1 : Word
  mid : Word
  loop2 : Word
  post : Word
  strong : Bool
  bridge : List (Nat × Nat)

def copies (w : Word) : Nat → Word
  | 0 => []
  | n+1 => w ++ copies w n

def expand (b : Scheme) (m n : Nat) : Word :=
  b.pre ++ copies b.loop1 m ++ b.mid ++ copies b.loop2 n ++ b.post

def link (b : Scheme) (k : Nat) (s : Bool) (X Y : Nat) : Bool :=
  let p := b.bridge.getD k (0,0)
  check s X p.1 b.pre && check s p.1 p.1 b.loop1 && check s p.1 p.2 b.mid &&
  check s p.2 p.2 b.loop2 && check s p.2 Y b.post

def valid (b : Scheme) : Bool :=
  link b 0 false top U && link b 1 false U V &&
  link b 2 false V (if b.strong then D else V) &&
  link b 3 false D A && link b 4 true A A && !b.post.isEmpty

theorem copiesPass {s X w} (f : Pass s X X w) (n : Nat) : Pass s X X (copies w n) := by
  induction n with
  | zero => apply checked; simp [copies,check,sub]
  | succ n ih => exact f.join ih

theorem linkPass {b k s X Y} (h : link b k s X Y = true) (m n : Nat) :
    Pass s X Y (expand b m n) := by
  simp only [link,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨p,l⟩,u⟩,r⟩,v⟩ := h
  exact ((((checked p).join (copiesPass (checked l) m)).join (checked u)).join
    (copiesPass (checked r) n)).join (checked v)

structure Contracts (b : Bool) (w : Word) : Prop where
  pos : 0 < w.length
  first : Pass false top U w
  second : Pass false U V w
  third : Pass false V (if b then D else V) w
  fourth : Pass false D A w
  sync : Pass true A A w

theorem valid_contracts (b : Scheme) (h : valid b = true) (m n : Nat) :
    Contracts b.strong (expand b m n) := by
  simp only [valid,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨p,q⟩,r⟩,s⟩,t⟩,z⟩ := h
  refine ⟨?_,linkPass p m n,linkPass q m n,linkPass r m n,linkPass s m n,linkPass t m n⟩
  have pos : 0 < b.post.length := by cases he : b.post <;> simp_all
  simp only [expand,List.length_append];omega

theorem Pass.widen {s X Y Z w} (h : Pass s X Y w) (inc : sub Y Z = true) :
    Pass s X Z w := by
  intro x i t r e
  exact ⟨weaken inc (h x i t r e).1,(h x i t r e).2⟩

theorem Contracts.join {a b u v} (f : Contracts a u) (g : Contracts b v) :
    Contracts (a || b) (u++v) := by
  have fv : Pass false V V u := f.third.widen (by cases a <;> decide)
  refine ⟨by rw [List.length_append];have := f.pos;omega,
    (f.first.join g.second).widen (by decide), f.second.join (g.third.widen (by cases b <;> decide)),
    ?_,?_,f.sync.join g.sync⟩
  · cases a
    · exact fv.join g.third
    · exact (f.third.join g.fourth).widen (by cases b <;> decide)
  · have ga : Pass false A A v := by
      intro x i t r e
      exact ⟨(g.sync x i t r e).1,by simp⟩
    exact f.fourth.join ga
end Ruliology.CellularAutomata.Rule30Mixed1011
