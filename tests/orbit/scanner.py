"""Finite diagnostics. An emitted scan symbol is the current strict east bit,
with the next symbol forced after a reset. State symbols S,Z,A,B,F = 0..4.
All site numbers start at 1. No simulating a second seed for the visits.
"""
from functools import lru_cache
from collections import defaultdict
assert __debug__
up=(0,2,3,1,0)

@lru_cache(None)
def slots(n):
    if not n:return (1,)*5
    p=slots(n-1)
    return tuple(p[up[s]]+(0 if s==4 else p[4 if s==2 else 1]) for s in range(5))

def scan(w,f,terminal=False):
    s=D=q=0
    for i in range(w,0,-1):
        bit=f(i,D)
        if bit: s=up[s]
        else:
            assert s!=4
            q+=slots(i-1)[up[s]]
            if s==2:
                D+=1
                s=4
            else:s=1
    return (q,D,s==4) if terminal else (q,D)

def eastbits(t,w):return (rows[t]>>(t+1)) & ((1<<w)-1)

def true_scan(t,w):
    def read(i,d):
        assert t>=d
        return (rows[t-d]>>(t-d+i))&1
    return scan(w,read)

def from_word(a,w,terminal=False):
    # Arbitrarily complete the right boundary by two zero precursor cells.
    prev=[a]
    def read(i,d):
        if d>=len(prev):
            u=prev[-1]
            v=0
            for j in range(w-1,0,-1):
                b=((u>>j) ^ (1 if v & (3<<j) else 0)) & 1
                v |= b<<(j-1)
            prev.append(v)
        return (prev[d]>>(i-1))&1
    return scan(w,read,terminal)

def ladder(t,w):
    # All possible current markers in the *actual* past.
    if t==0:return 0
    x=eastbits(t,w)
    d=0
    for k in range(w-2):
        if (x>>k)&1:continue
        j=k+1
        while j<w and (x>>j)&1:j+=1
        if j<w and (j-k-1)%3==1:d=max(d,1+ladder(t-1,k))
    return d

def string(a,w):
    return format(a,'0%db'%w)[::-1]

for n in range(301):
    assert slots(n)[0]*531*250**n<=1000*471**n
for n in range(1,15):
    # Independent raw strings, not claimed to be on the singleton.
    raw=defaultdict(list)
    for a in range(1<<n):
        r,d,end=from_word(a,n,True)
        assert 0<=r<slots(n)[0]
        raw[r].append((a,d,end))
    assert len(raw)==slots(n)[0]
    for group in raw.values():
        a,d,end=group[0]
        assert all(k==d and e==end and a>>d==b>>d for b,k,e in group)
        assert len(group)==2**(d-int(end))
print('All ambient words through width 14 use every slot. Weighted bound tested through width 300.')
print('w : slots', [(w,slots(w)[0]) for w in (3,7,10,14,20,35)])

rows=[1]
for _ in range(1600):
    v=rows[-1]
    rows.append((v<<2)^(v|(v<<1)))
# Check the whole row against the decimal truth table, independently of bit packing.
ref={0}
for t,v in enumerate(rows[:130]):
    assert v==sum(1<<(i+t) for i in ref)
    ref={i for i in range(-t-1,t+2) if (30>>sum(1<<(1-j) for j in (-1,0,1) if i+j in ref))&1}
center=[(x>>t)&1 for t,x in enumerate(rows)]
def hist(t,d):
    assert t>=d
    return tuple(center[t-d:t])
def common(x,y):
    return next((i for i,(a,b) in enumerate(zip(x,y)) if a!=b),len(x))
def inspect(t,w):
    a=eastbits(t,w)
    q,d=true_scan(t,w)
    assert from_word(a,w)==(q,d)
    if w<15:assert ladder(t,w)==d
    return a,q,d,hist(t,d)

examples={}
for w in range(3,25):
    groups=defaultdict(list)
    for t in range(1601):
        a,q,d,z=inspect(t,w)
        for u,b,h,j in groups[q]:
            assert d==h and a>>d==b>>d
            assert (a==b)==(z==j)
            if a==b:continue
            k=common(z,j)
            assert k==d-(a^b).bit_length()
            if k<1:continue
            if (a^b).bit_length()>2:continue
            def info(w):
                l,x,r,f=inspect(t,w)
                m,y,s,g=inspect(u,w)
                return w,(string(m,w),string(l,w)),(y,x),(s,r),(''.join(map(str,g)),''.join(map(str,f)))
            A=info(w)
            B=info(w+1)
            if B[1][0][-1]!=B[1][1][-1]:
                mode='branches separate'
            else:
                assert B[2][0]==B[2][1] and B[3][0]>=d
                mode='stalls' if B[3][0]==d else 'gains'
            if mode not in examples:examples[mode]=(u,t,k,A,B)
        groups[q].append((t,a,d,z))
assert len(examples)==3
for name,v in examples.items():print(name,v)
assert examples['stalls'][:3]==(67,69,1)
assert examples['branches separate'][:3]==(69,195,1)
assert examples['gains'][:3]==(632,767,1)
for w in range(7,200):
    q,d=from_word(0b0101010,w)
    assert from_word(0b0101011,w)==(q,d) and d==2
print('checked singleton ages 0..1600, widths 3..24. No infinite recurrence inferred.')
