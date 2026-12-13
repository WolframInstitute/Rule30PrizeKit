"""Finite witness for the Path hypotheses of Retreat.window.
Columns are packed least-significant bit at physical time zero.
"""
from itertools import product

P = 24
mask = (1<<P)-1
col = [sum(int(t%3!=0)<<t for t in range(P)),
       sum(int(t==0 or t%3==2)<<t for t in range(P))]
pairs = {}
while (col[-2],col[-1]) not in pairs:
    a,b=col[-2:]
    pairs[a,b]=len(col)-2
    col.append(((b>>1)|((b&1)<<(P-1)))^(b|a))
first=pairs[tuple(col[-2:])]
period=len(col)-2-first
assert (first,period)==(1508,14985)
def reduce(d):
    return d if d<first else first+(d-first)%period
def ref(t,d):
    return (col[reduce(d)]>>(t%P))&1

# Direct check by scalar Rule 30 for all spatial and temporal residues.
for t in range(P):
    assert ref(t,0)==int(t%3!=0)
    assert ref(t,1)==int(t==0 or t%3==2)
    for d in range(1,first+period+1):
        assert ref(t+1,d)==(ref(t,d+1)^(ref(t,d)|ref(t,d-1)))
longest=0
for t in range(P):
    run=0
    for d in range(1,first+period+17):
        run=0 if ref(t,d) else run+1
        longest=max(longest,run)
assert longest==16
print('column pairs start at depth',first,'period',period,'maximum whites',longest)

# h counts backward steps. Read the current reference at phase -h from i_h.
# K consumes depths i_h,...,i_{h+1} inclusive. At the last depth,
# all four starts have the same previous-row pair at (i_{h+1}, i_{h+1}+1).
def advance(i,h):
    avail=list(product(range(2),repeat=2))
    for j in range(i,i+256):
        bit=ref(-h,j)
        avail=[(b,bit^(a|b)) for a,b in avail]
        if len(set(avail))==1:
            assert j>i and avail[0]==(ref(-h-1,j),ref(-h-1,j+1))
            return j
    raise ArithmeticError('failed synchronization')
seen={}; h=0;i=1
while (h%P,reduce(i)) not in seen:
    seen[h%P,reduce(i)]=(h,i)
    assert 512*i<=254*512+4995*h
    i=advance(i,h);h+=1
u,d=seen[h%P,reduce(i)]
assert (u,d,h,i)==(274,2801,1810,17786)
assert (h-u)%P==0 and i-d==period and 512*(i-d)==4995*(h-u)
print('cycle from',u,d,'to',h,i,'max scaled excess',max(512*i-4995*h for h,i in seen.values()))
assert 4483*18+1024*270==357174
print('5507*N <= 4483*A + 357174 for N=24*r+3 at a run of r complete gap-8 returns')
