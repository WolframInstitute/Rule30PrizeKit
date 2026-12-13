"""Regenerate the two-layer decoder and exhibit a spatial prefix missed by one layer."""
from itertools import product
from fractions import Fraction
from math import floor

def turn(q, b):
    bit=b^(q!=0)
    return (2 if bit else int(q==2)), bit

def feed(st, bit):
    vals=[]
    for q in st:
        nxt,bit=turn(q,bit)
        vals.append(nxt)
    return tuple(vals)

def machine(d):
    states=[frozenset(product(range(3), repeat=d))]
    table=[]
    for s in states:
        drop=len({q[0] for q in s})==1
        edges=[]
        for b in (0,1):
            if drop:
                t=frozenset(q[1:]+(a,) for q in s for a in range(3))
            else:
                t=frozenset(feed(q,b) for q in s)
            if t not in states:
                states.append(t)
            edges.append(states.index(t))
        table.append((drop,*edges))
    weights=[1]*len(states)
    for _ in range(150):
        weights=[weights[lo]+(0 if drop else weights[hi]) for drop,lo,hi in table]
    wt=[floor(Fraction(w*10000,weights[0])+Fraction(1,2)) for w in weights]
    if d==2:
        assert len(states)==44
        assert min(wt)==2844
        assert all(250*(wt[lo]+(0 if drop else wt[hi]))<=469*wt[i]
                   for i,(drop,lo,hi) in enumerate(table))
        for i,s in enumerate(states):
            drop,lo,hi=table[i]
            mask=sum(1<<(3*a+b) for a,b in s)
            print(i,mask,int(drop),lo,hi,wt[i])
    return table

def walk(table,rows,t,w):
    s=0
    d=0
    for j in range(w,0,-1):
        drop,lo,hi=table[s]
        if drop:
            d+=1
            s=lo
        else:
            s=hi if rows[t-d]>>j&1 else lo
    return d

def old(rows,t,w):
    # Original RungScan one-layer convention counts a terminal anchor at n=0.
    layer=0
    state=None
    for j in range(w,0,-1):
        bit=(rows[t-layer]>>j)&1
        if bit==1:
            if state is not None:
                state=(state+1)%3
        elif state==1:
            layer+=1
            state=None
        else:
            state=0
    return layer

def prefixes(N):
    x=1
    for t in range(N+1):
        yield x>>t
        x=(x<<2) ^ ((x<<1)|x)

def run(N):
    table=machine(2)
    rows=list(prefixes(N))
    for w in range(3,17):
        first={}
        for y in range(w+2,N+1):
            code=(rows[y]>>2)&((1<<(w-1))-1)
            bit=(rows[y]>>1)&1
            d=walk(table,rows,y,w)
            if d<2 or old(rows,y,w)>=d:
                continue
            if (code,1-bit) in first:
                x=first[code,1-bit]
                hist=lambda t: ''.join(str(rows[t-d+j]&1) for j in range(d))
                word=lambda t: ''.join(str((rows[t]>>i)&1) for i in range(1,w+1))
                assert hist(x)[:-1]==hist(y)[:-1] and hist(x)[-1]!=hist(y)[-1]
                print('matched width',w,'ages',x,y,'new depth',d,'old depths',old(rows,x,w),old(rows,y,w))
                for t in (x,y):
                    print(t,word(t),hist(t))
                return
            first.setdefault((code,bit),y)
    raise AssertionError("no witness by chosen horizon")

if __name__=="__main__":
    run(10000)
