"""Exact continuation count from a possible fork, in 3-tick sample units.
Two independent integer recurrences and short direct enumeration."""
def allowed(k):return k>=16 and k not in (18,20,21,27)
# State is the number of completed 8s since the last 15, capped at 28.
# Time zero is the first possible bit distinguishing 8 from 15.
def budgets(n,show=False):
    hist=[[1]*29 for _ in range(16)]
    a=[0]; b=[0]
    d=[15+8*k for k in range(28) if allowed(k)]
    first=None
    for t in range(1,n+1):
        short=hist[(t-8)%16]; long=hist[(t-15)%16]
        v=[short[min(28,k+1)]+allowed(k)*long[0] for k in range(29)]
        hist[t%16]=v
        # Alternative count by the first and second long decisions.
        a.append(1+sum(a[t-u] for u in d if t>u)+(b[t-239] if t>239 else 0))
        b.append(a[t]+(b[t-8] if t>8 else 0))
        assert 1+b[t]==max(v)==v[28]
        if t%50==0 and 1+b[t]<1<<(t//50) and first is None:first=t//50
        if show and t in (8,50,143,144,38950,39000):print(t,'samples',3*t,'ticks',v[28],'choices')
    return 1+b[-1],first
def enum(n):
    # Prefix mask after a pulse eight samples before index zero.
    # Enumerate the gap sequences until a gap endpoint is out of range.
    def tails(t,k):
        if t>=n:
            yield 0;return
        for bits in tails(t+8,k+1):
            yield (1<<t)|bits
        if allowed(k):
            for bits in tails(t+15,0):
                yield (1<<(t+7) if t+7<n else 0)|bits
    return len(set(tails(0,28)))
if __name__=='__main__':
    for t in range(1,240):
        assert enum(t)==budgets(t)[0]
    count,first=budgets(39000,True)
    assert first==780 and count<2**780
    print('first strict inequality at',first,'blocks')
    print('integer slack',2**780-count)
