"""Rule 30 singleton. Usage: python3 -B check_grow.py [path/to/ages.txt].
The top limit and width are finite. Absence only applies in this rectangle.
"""
from collections import defaultdict
from pathlib import Path
from itertools import product
import re, sys

N = 32768
M = 64
src = (Path(sys.argv[1]) if len(sys.argv)>1 else
       Path(__file__).resolve().parent/'ages.txt')
line, = [s for s in src.read_text().splitlines() if s.startswith("fixed prediction witness")]
length,k,d,ref,ages = line.split()[3:]
F = list(map(int,ages.split(',')))
assert (int(length),int(k),int(d),int(ref)) == (1060,4,12,10)
assert len(set(F)) == len(F) == 1060 and min(F)>0 and max(F)<N

# Position p is bit t+p, updated untruncated on every tick.
def advance(z):
    return (z<<2)^((z<<1)|z)

E,C,W,R = [],[],[],{}
z=1
for t in range(N+14):
    if t in (66,226):
        R[t]=z
    E.append(format((z>>(t+1))&((1<<M)-1),'064b')[::-1])
    C.append(str((z>>t)&1))
    W.append(format(((z<<13)>>t)&8191,'013b'))
    z=advance(z)
C=''.join(C)

def protected(t,k,d):
    for j in range(d):
        b = E[t+j][k-1] if k else C[t+j]
        if b=='0':
            k-=1
            if k<0: return False
    return True

assert all(E[t].startswith('0101') and protected(t,4,12) for t in F)
assert len({W[t][:12] for t in F}) == len({C[t:t+13] for t in F}) == len(F)
assert all(C[t-1]=='1' for t in F)
assert len({W[t-1] for t in F})==len(F)
assert 68 in F and C[68]=='0'
extended=[t-1 for t in F]+[68]
assert len({C[t:t+14] for t in extended}) == len(F)+1
print('Forecast terminal',len(F),'black',sum(C[t]=='1' for t in F),'white',sum(C[t]=='0' for t in F))
print('Predecessors plus age 68:',len(extended),'different length-14 center words')
assert {67,227} <= set(F)
def split(x,y):
    return next(i+1 for i,(a,b) in enumerate(zip(W[x],W[y])) if a!=b)
assert split(67,227)==4 and split(66,226)==5 and E[66][0]!=E[226][0]
for t,pos in [(66,1),(226,2)]:
    z=R[t]^(1<<(t+pos))
    trace=''
    for j in range(4):
        trace+=str((z>>(t+j))&1)
        z=advance(z)
    assert trace[:3]==C[t:t+3] and trace[3]!=C[t+3]
    print('At age',t,'flipping +'+str(pos),'changes',C[t:t+4],'to',trace)
assert 63 in F and 64 in F and C[61]!=C[62]
print('A common two-tick past already fails for ages 63 and 64.')

# Decode a predecessor prefix deterministically from the rightmost marker.
# k is a zero-based string index and the physical site forced black.
# Any smaller marker yields the corresponding shorter predecessor.
def unwind(w):
    for k in range(len(w)-3,-1,-1):
        if re.match('01(?:111)*0',w[k:]):
            v=[1,0] # forced site k and an irrelevant exterior bit
            for a in w[:k][::-1]:
                v.insert(0,int(a)^(v[0]|v[1]))
            return str(v[0]),''.join(map(str,v[1:k+1]))
    return None

def height(w,age=None):
    h=0
    while (p:=unwind(w)) is not None:
        c,w=p
        h+=1
        if age is not None:
            assert age>=h and C[age-h]==c and E[age-h].startswith(w)
    return h

def narrow(n):
    return {''.join(p)+('01'*(2*n))[n-1:-1] for p in product('01',repeat=n-1)}

for n in range(1,5):
    width=4*n-1
    assert {''.join(p) for p in product('01',repeat=width)
            if height(''.join(p))>=n} == narrow(n)
    assert all(height(''.join(p))<n for p in product('01',repeat=width-1))
print('Exhaustive minimum-width word test for n=1..4 passed.')
print('Ambiguity checked on terminal ages 0 through',N-1,'at widths through',M)
for n in range(1,5):
    for w in sorted(narrow(n)):
        occ=[t for t in range(N) if E[t].startswith(w)]
        if {C[t] for t in occ}!={'0','1'}:continue
        start=[next(t for t in occ if C[t]==b) for b in '01']
        for t in start:
            assert height(w,t)>=n
        result=None
        for width in range(len(w)+1,M+1):
            seen=defaultdict(dict)
            for t in occ:
                p=E[t][:width]
                seen[p].setdefault(C[t],t)
            for p,a in seen.items():
                if len(a)==2 and height(p)>=n+1:
                    for t in a.values():
                        assert height(p,t)>=n+1
                    result=(p,a['0'],a['1'])
                    break
            if result: break
        print(n,w,*start,'=>',result or 'none in rectangle')
