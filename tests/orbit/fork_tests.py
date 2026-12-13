"""Small comparisons of real single-cell histories. Python 3, assertions required."""
from itertools import combinations
assert __debug__
N=4000
row=1
seen=[]
for t in range(N+24):
    # Site 0 at bit 30 of observation
    seen.append(((row<<30)>>t)&((1<<45)-1))
    row=(row<<2)^(row|(row<<1))

def X(t,i):
    assert -30<=i<=14
    return (seen[t]>>(i+30))&1

def word(t,a,b):return ''.join(str(X(t,i)) for i in range(a,b+1))
def tr(t,i,n):return ''.join(str(X(t+u,i)) for u in range(n))

def first(x,y):
    return next(j for j in range(30) if X(x,-1-j)!=X(y,-1-j))
def gate(x,y,d):
    return X(x+d,0)==X(y+d,0)==0 and X(x+d,1)!=X(y+d,1)

def example(k,d,r,s,visits,clean):
    x,y,z,u=visits
    assert len(set(visits))==4
    assert k<=d<min(r,s)
    assert len({word(t,-d,k) for t in visits})==1
    assert [first(x,y),first(x,z),first(y,u)]==[d,r,s]
    n=max(r,s)+2
    print('k d r s',k,d,r,s,'ages',*visits,'cost',r+s-2*d)
    for v in visits:
        print('t',v,'west',word(v,1-n,-1)[::-1],'centered',word(v,-k,k),
              'c',tr(v,0,n),'e',tr(v,1,n))
    assert all(gate(i,j,first(i,j)) for i,j in combinations(visits,2))
    assert (len({tr(t,0,n) for t in visits})==1)==clean
    print('Six separate cancellation tests consistent. Common center word through last split + 1:',clean)

def sharp(k,d,a,b):
    # Seek a four-point configuration with a genuine matching center word.
    patterns={}
    both={}
    n=d+max(a,b)+2
    for t in range(N):
        outer=(word(t,-d,k),tr(t,0,n))
        start=X(t,-d-1)
        for jump in [a,b]:
            idx=(outer,start,jump,word(t,-d-jump,-d-2))
            end=X(t,-d-jump-1)
            if (idx,1-end) in patterns:
                both[outer,start,jump]=(t,patterns[idx,1-end])
                if (outer,1-start,a+b-jump) in both:
                    j=start if jump==a else 1-start
                    x,z=both[outer,j,a]
                    y,u=both[outer,1-j,b]
                    return x,y,z,u
            patterns[idx,end]=t
    return None

# All six first-disagreement tests pass separately even at cost 3.
example(1,7,8,9,(3148,1313,2132,848),False)
for a,b in [(1,4),(2,3)]:
    v=sharp(1,1,a,b)
    if v:example(1,1,1+a,1+b,v,True)
    else:print('No cost-five witness with offsets',a,b,'under cutoff',N)
# Cross-check the actual bits by direct scalar local rule table for all tested ages.
tab=[(30>>j)&1 for j in range(8)]
arr=bytearray([1])
for t in range(N+24):
    assert all((arr[t+i] if abs(i)<=t else 0)==X(t,i) for i in range(-30,15))
    p=bytearray(2)+arr+bytearray(2)
    arr=bytearray(tab[a*4+2*b+d] for a,b,d in zip(p,p[1:],p[2:]))
print('Independent scalar simulation matched.')
