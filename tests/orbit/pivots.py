"""Compare landing profiles on the actual one-cell orbit. Standard Python only."""
assert __debug__
N=900
rows=[1]
for _ in range(2*N+15):
    z=rows[-1];rows.append((z<<2)^(z|(z<<1)))
def X(t,i):
    return 0 if i < -t else rows[t]>>(t+i)&1
def central(t,k):
    return tuple(X(t,i) for i in range(-k,k+1))
def west(t,k):
    return tuple(X(t,-i) for i in range(1,k+1))
def c(t):
    return X(t,0)
def land(x,j):
    t=x+j-1
    return tuple(X(t,i) for i in (-1,0,1))
def wd(x,y):
    return next(i for i in range(1,max(x,y)+1) if X(x,-i)!=X(y,-i))
def cancel(x,y,j):
    a,b,d=land(x,j);e,f,g=land(y,j)
    return not b and not f and d!=g and a!=e
def witness(x,j,Y):
    m=len(Y);t=x+j-1
    assert not any(central(t,m-1))
    z=c(t+m)
    assert z==X(t,-m)^X(t,m)
    for s,y in enumerate(Y):
        assert wd(x,y)==j+s
        assert cancel(x,y,j+s)
        R=m-1-s
        u=y+j-1
        assert not any(central(u,s))
        if R:
            assert X(u,s+1)==X(u,-s-1)==1
            assert west(u+s,R+1)==tuple((d%2)^(z if d==R+1 else 0) for d in range(1,R+2))
            assert 5*R<=3*(u+s)+7
        else:
            assert X(u,m)!=X(t,m) and X(u,-m)!=X(t,-m)
def check(k,m):
    countok=0
    best={}
    def record(name,x,j,Y):
        z=(max((x,*Y)),j,x,tuple(Y))
        best[name]=min(z,best.get(name,z))
    for x in range(N+1):
        allpairs={}
        for y in range(N+1):
            if x!=y and central(x,k)==central(y,k):
                allpairs.setdefault(wd(x,y),[]).append(y)
        for j in allpairs:
            bands=[allpairs.get(j+s,[]) for s in range(m)]
            if not all(bands):continue
            record('pivots',x,j,[min(u) for u in bands])
            def agree(y):
                return all(c(x+i)==c(y+i) for i in range(j+m))
            ok=[[y for y in u if agree(y)] for u in bands]
            if all(ok):
                Y=[min(u) for u in ok]
                record('common future window',x,j,Y)
                witness(x,j,Y);countok+=1
                # Replacing any one partner that shares the same center window is legal.
                for s,options in enumerate(ok):
                    for y in options:witness(x,j,Y[:s]+[y]+Y[s+1:])
            # Local landing success need not give the histories required by the theorem.
            fake=[[y for y in u if cancel(x,y,j+s)] for s,u in enumerate(bands)]
            if all(fake) and any(central(x+j-1,m-1)):
                record('cancellations only, nonwhite patch',x,j,[min(u) for u in fake])
            if all(fake) and not any(central(x+j-1,m-1)):
                bad=[y for y in fake[0] if west(y+j-1,m-1)!=tuple(i%2 for i in range(1,m))]
                if bad:record('cancellations only, bad stripe',x,j,[min(bad)]+[min(u) for u in fake[1:]])
    print('radius',k,'pivots',m,'through age',N,'eligible (x,j)',countok)
    for name,(_,j,x,Y) in sorted(best.items()):
        print(' ',name,'x',x,'j',j,'partners',Y,'patch',''.join(map(str,central(x+j-1,m-1))),'first stripe',''.join(map(str,west(Y[0]+j-1,m-1))))
        for y in (x,*Y):print('   ',y,''.join(str(c(y+i)) for i in range(j+m)))
if __name__=='__main__':
    for m in (2,3,4):
        check(1,m)
