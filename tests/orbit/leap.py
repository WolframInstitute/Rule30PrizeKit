"""Quadratic separating words, exact inversion and a singleton example."""
import re
from itertools import product
assert __debug__

def shift(state, b):
    """T(x,y) stores 0 for 00, 1 for 01, 2 for 1*. Input b."""
    nxt = []
    for q in state:
        r = ((0,2,2), (2,0,1))[b][q]
        nxt.append(r)
        b = int(r==2)
    return nxt, b

def state(s,b):
    if b: return (s+1)%3 if s!=3 else 3
    if s==1: return -1
    return 0

def force(s,q):
    """Extend the marker-free Y on its left while forcing a fresh mark in level j."""
    j=len(q)
    t=3  # no zero yet in the output block
    B=[]
    aligned=False
    while t!=-1:
        assert len(B)<4*j+6, (j, s,t,q)
        _, e=shift(q,0)
        if len(B)>=2*j+1 and s==2: aligned=True
        if not aligned:
            b=1
        elif t==1:
            b=1 if s==1 else e
        else:
            assert s!=1 and t in (0,2)
            b=e^1  # demand a one at the older row
        q,r=shift(q,b)
        s,t=state(s,b),state(t,r)
        assert s>=0
        B.append(str(b))
    return s, q+[2],B

def construct(d):
    assert d>=2
    q=[2,1]  # after Y(p+2)=1, Y(p+1)=0
    s=0
    L=['1','0']
    for j in range(2,d+1):
        s,q,block=force(s,q)
        L.extend(block)
    L.extend(['1']*d)
    Y=''.join(L[::-1])
    assert not marker(Y)
    Z=''.join(str(int(a)^(int(b)|int(c))) for a,b,c in zip(Y,Y[1:],Y[2:]+'0'))+'0101100110'
    return ('0'+Z,'1'+Z)

def marker(Y):
    return list(re.finditer('(?=0(?:111)*10)',Y))

def inv(Z):
    # invert a string with arbitrary right boundary state
    q,v=[0],[]
    for c in Z[::-1]:
        q,b=shift(q,int(c))
        v.append(str(b))
    return ''.join(v[::-1])

def depth(Z):
    n=0
    while (p:=marker(Z)):
        Z=inv(Z)[1:p[-1].start()+1]
        n+=1
    return n

def test(Z):
    assert Z.endswith('0101100110')
    assert depth(Z)==1
    p=len(Z)-12
    Y=inv(Z)
    A=inv(Y)
    B=inv(A)
    assert Y[p+2]==A[p+3]==B[p+2]=='1'
    return 3+depth(B[3:p+3])

def simulate(t):
    a=1
    rows=[]
    for x in range(t+1):
        rows.append(a)
        a=a^((a<<1)|(a<<2))
    return rows

def scalar(t):
    a='1'
    for x in range(t+1):
        yield a
        b='00'+a+'00'
        a=''.join(str(30>>int(b[i:i+3],2)&1) for i in range(len(a)+2))

if __name__=='__main__':
    for q in product(range(3),repeat=3):
        for b in '0101100110'[::-1]:
            q,_=shift(q,int(b))
        assert q==[2,1,2]
    print("All 27 initial register states force 212")
    for n in [2,3,4,5,10,20,40,80,120]:
        P,Q=construct(n)
        assert P[0]!=Q[0] and P[1:]==Q[1:]
        assert test(P)==test(Q)>=n+2
        print(f"d={n} width={len(P)} ordinary={depth(P)} triple+ordinary={test(P)}",P if n<=4 else '')
    rows=simulate(6030)
    traces=[]
    for x,w in enumerate(scalar(6030)):
        assert int(w,2)==rows[x]
        if x in (135,6030):
            P=w[x+1:x+13]
            assert P==('0' if x==135 else '1')+'00101100110'
            assert test(P)==3
            h=''.join(str(rows[j]>>j&1) for j in range(x-3,x))
            traces.append(h)
            print(f"singleton age={x} P={P} ordinary={depth(P)} triple={test(P)} anchored={h}")
    assert traces[0][:2]==traces[1][:2] and traces[0]!=traces[1]
