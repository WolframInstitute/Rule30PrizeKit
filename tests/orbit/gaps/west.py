"""Build exact west rows for the width-85 relaxed paths.
White pulse = gate zero. The least significant bit is the western neighbor.
"""
from itertools import product
from hashlib import sha256

def gaps(word):
    return [15]+[g for n in word for g in [8]*n+[15]]

def head(gs):
    yield from (1,0,1)
    for g in gs:
        for u in range(1,g+1):
            yield from (int(u==g),0,1)

def inverse(bits):
    x=y=r=0
    for t,b in enumerate(bits,1):
        a=((x<<1|y<<2)&~3)|b<<1
        mask=(2<<t)-1
        d=1
        while d<=t:
            a=(a^a<<d)&mask
            d*=2
        y,x=x,a|int(t%3==1)
        r|=(x>>t)<<(t-1)
    return r

def forward(r,gs):
    pulses={}; t=0
    for g in gs:
        pulses[t]=g
        t+=3*g
    a=r
    for t,b in enumerate(head(gs)):
        if t in pulses:
            g=pulses[t]
            p=3*g
            assert (1365*a+1789)%(1<<(p+3))==(1<<p)*{8:3,15:7}[g]
            assert a%4==3
            assert ((1365*(a>>2)+1471)%(1<<(p+1)))==(1<<(p-2))*{8:3,15:7}[g]
        assert (a&1)==b
        a=(a>>1)^(a|a<<1)^int(t%3==1)
    return a

def compute(w):
    g=gaps(w)
    bits=tuple(head(g))
    r=inverse(bits)
    forward(r,g)
    return bits,r
def test():
    for v in [(),(16,),(19,),(16,19),(19,16), (16,19,16),(19,16,16)]:
        bits,r=compute(v)
        print(v,len(bits),r.bit_length(),sha256(hex(r).encode()).hexdigest())
    a,x=compute([16,19]); b,y=compute([19,16])
    d=next(t for t in range(len(a)) if a[t]!=b[t])
    assert (x^y)&-(x^y)==1<<d
    print('first difference in both west rows and physical words at index',d)
    # Search for two equal clocks, same final 16/19 return, same required
    # width, but different extra capacity needed for the next sample.
    for n in range(2,8):
        seen={}
        for v in product([16,19],repeat=n):
            a,x=compute(v)
            extension=inverse(a+(0,0,1)) # first sample en route to next 8
            key=(len(a),v[-1],x.bit_length())
            fits=x==extension
            if key in seen and seen[key][0]!=fits:
                print('equal clock and same final class, width test',key,
                      seen[key],(fits,v,extension>>len(a)))
                assert extension%(1<<len(a))==x
                return
            seen[key]=(fits,v,extension>>len(a))
    print('no separation on this finite test')
if __name__=='__main__':
    test()
