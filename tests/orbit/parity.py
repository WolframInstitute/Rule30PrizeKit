"""Exact finite counterexamples to using only marginal data of the precursor."""
from itertools import product

def row(t, i):
    return int(i in black[t])

black=[{0}]
for t in range(27):
    black.append({i for i in range(-t-1,t+2)
                  if row(t,i-1) ^ (row(t,i) or row(t,i+1))})

def visits(j, t):
    key=tuple(row(t,i) for i in range(1-j,j+1))
    label=row(t,-j)
    color=(row(t-1,j),row(t-1,j+1))
    return key,label,color

def saturated(group):
    colors = [{p for t,c,p in group if c==b} for b in (0,1)]
    return (colors[0].isdisjoint(colors[1]) and
            all({z[k] for z in colors[b]}=={0,1} for b in (0,1) for k in (0,1)))

groups={}
events=[]
for t in range(1,28):
    # For j>t all labels are 0 by support. The j=t right edge is unique.
    for j in range(1,28):
        k,c,p=visits(j,t)
        g=groups.setdefault((j,k),[])
        g.append((t,c,p))
        if saturated(g):
            events.append((t,j,k,tuple(g)))
assert events[0]==(18,1,(0,1),((10,1,(0,0)),(11,1,(1,1)),(12,0,(1,0)),(18,0,(0,1))))
print('First saturated visit set',events[0])
g=groups[1,(0,1)]
extensions=[(x,y) for (x,b,p),(y,c,q) in product(g,g) if x<y and b!=c and p==q]
assert extensions==[(10,27)]
assert all(row(9,i)==row(26,i) for i in range(-1,3))
assert row(9,-2)!=row(26,-2)
print('All positive visits through 27',g)
print('All successful extension pairs through 27',extensions)
