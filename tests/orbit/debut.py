"""First-crossing verifier for a single black cell, with independent scan replay.
Python 3. Row t stores physical site i at bit t+i. Strings start at site +1.
"""
import argparse
import re
assert __debug__
marker=re.compile(r"0(?:111)*10")
args=argparse.ArgumentParser()
args.add_argument('--ages',type=int,default=6000,help='inclusive final age')
args.add_argument('--levels',type=int,default=4)
a=args.parse_args()
assert a.ages>=0 and a.levels>0
levels=range(1,a.levels+1)
buckets={k:{} for k in levels}
first={}
old=[0]+[None]*(a.levels+1)
row=1
archive=[]
def spatial(t,w):
    return format(archive[t]>>(t+1),'b')[::-1].ljust(w,'0')[:w]
def actual(t,j):
    assert 0<=t<len(archive)
    return archive[t]>>(t+j)&1
def path(t,w):
    d=s=0
    bits=[]
    for j in range(w,0,-1):
        bit=actual(t-d,j)
        bits.append(bit)
        if bit:s=(0,2,3,1,0)[s]
        else:
            assert s!=4
            if s==2:d+=1;s=4
            else:s=1
    hist=''.join(str(actual(z,0)) for z in range(t-d,t))
    return bits,d,hist

for t in range(a.ages+1):
    archive.append(row)
    # The last possible marker ends immediately to the right of the rightmost 1.
    u=spatial(t,t+1)
    cur=[0]
    for k in range(a.levels+1):
        # old[k] is an endpoint in one-based numbering. It is the
        # zero-based index of the earliest allowed start in the next row.
        hit=marker.search(u,old[k]) if old[k] is not None else None
        r=hit.end() if hit else None
        cur.append(r)
        if k==0 or r is None or k in first:continue
        key=u[1:r]
        x=buckets[k].setdefault(key,t)
        if actual(x,1)==actual(t,1):continue
        f,d,h=path(x,r);g,e,b=path(t,r)
        assert f==g and d==e and d>k and h[:k]==b[:k] and h!=b
        assert path(x,r-1)[1]<=k and path(t,r-1)[1]<=k
        assert r<t and x<t and spatial(x,r)[1:]==key
        assert all(spatial(z,r)[1:]!=key or actual(z,1)==actual(x,1) for z in range(t))
        first[k]=(x,t,r)
        print('k',k,'ages',x,t,'width',r,'depth',d,'words',spatial(x,r),u[:r],'histories',h,b)
    old=cur
    row=(row<<2)^(row|(row<<1))
for k in levels:
    if k not in first:print('No witness of delay',k,'with both ages at most',a.ages)
print('Earliest second ages are finite computational conclusions only.')
