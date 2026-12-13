"""Finite certificate search for the Cover hypotheses in WestRetreat.
A temporal center c and west head a of length p are packed low time first.
All cyclic residues are checked with both initial inverse bits free.
"""
from itertools import product

def rot(z,p):
    return (z>>1)|((z&1)<<(p-1))

def orbit(c,a,p):
    cols=[c,a]
    seen={}
    while tuple(cols[-2:]) not in seen:
        x,y=cols[-2:]
        seen[x,y]=len(cols)-2
        cols.append(rot(y,p)^(x|y))
    cut=seen[tuple(cols[-2:])]
    return cut,tuple(cols[cut:-2])

def coverage(cyc,p):
    r=len(cyc)
    req=0
    for i in range(p):
        prev=(i-1)%p
        for j in range(r):
            states=frozenset(product(range(2),repeat=2))
            seen=set()
            black=False
            n=0
            while (states,black,n%r) not in seen:
                seen.add((states,black,n%r))
                bit=(cyc[(j+n)%r]>>i)&1
                black |= bit==1
                states=frozenset((y,bit^(x|y)) for x,y in states)
                n+=1
                wanted=(cyc[(j+n)%r]>>prev)&1
                actual={y for x,y in states}
                assert wanted in actual
                if black and len(actual)==1 and (wanted==1 or len(states)==1):
                    req=max(req,n)
                    break
            else:
                return None
    return req

def test(p):
    cache={}
    cut=W=ok=bad=0
    example=None
    for c in range(1,(1<<p)-1):
        for a in range(1<<p):
            # Necessity from the next center at each black phase.
            if c & ~(a ^ rot(c,p)):continue
            k,cyc=orbit(c,a,p)
            key=min(cyc[i:]+cyc[:i] for i in range(len(cyc)))
            if key not in cache:cache[key]=coverage(key,p)
            u=cache[key]
            if u is None:
                if example is None:example=(c,a,k,len(cyc))
                bad+=1
            else:
                ok+=1
                cut=max(cut,max(1,k))
                W=max(W,u)
    # Direct check of the common width. The variable length matches alone
    # would be insufficient if they produced only a common white bit.
    for cyc,passing in cache.items():
        if passing is None:
            continue
        for j in range(len(cyc)):
            for i in range(p):
                bits=[(cyc[(j+n)%len(cyc)]>>i)&1 for n in range(W)]
                assert any(bits)
                for a,b in product(range(2),repeat=2):
                    for bit in bits:a,b=b,bit^(a|b)
                    assert b==((cyc[(j+W)%len(cyc)]>>((i-1)%p))&1)
    assert ok+bad==3**p-2**p-1
    return p,ok,bad,cut,W,example

if __name__=="__main__":
    print('p, passing pairs, uncovered pairs, A and W for passing pairs, first miss (c,a,cut,cycle length)')
    for p in range(2,9):
        print(test(p))

    # The 4-phase, 7-site wave. Depth increases westward.
    def forward(row):
        return ''.join(str(int(row[(i+1)%7])^int(max(row[i],row[i-1]))) for i in range(7))
    ring=['1111101','0000100','0001110','0010011']
    assert list(map(forward,ring))==ring[1:]+ring[:1]
    assert forward('1001000')==forward('0010011')==ring[0]
    print('Cyclic four-phase counterexample',ring,'common image of 1001000 and 0010011:',ring[0])
