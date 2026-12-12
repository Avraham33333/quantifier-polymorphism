"""Finite consistency test only. Python 3, assertions enabled."""
from itertools import product
from functools import cache
from collections import Counter
def trees(n):
    if n==0: return [()]
    choices=[None]+trees(n-1)
    return [(x,y) for x in choices for y in choices]
def levels(t):
    layer={():t}
    while True:
        yield layer
        if not any(layer.values()):return
        layer={p+(a,):u for p,t in layer.items() for a,u in enumerate(t) if u is not None}
def check(t,w):
    ls=list(levels(t))
    n=len(w)
    ls += [{} for _ in range(n+1-len(ls))]
    def fold(j,ld,rd,mask):
        def f(p,table,isAll):
            value=mask if isAll else 0
            for a,kid in enumerate(ls[j][p]):
                if kid is not None:
                    b=table[p+(a,)]
                    value=(value&b) if isAll else (value|b)
            return value
        return ({p:f(p,ld,w[j]!='E') for p in ls[j]}, {p:f(p,rd,w[j]=='U') for p in ls[j]})
    # Bits 0 and 1 encode evaluations under constant false and constant true.
    const=[None]*(n+1)
    const[n]=({p:2 for p in ls[n]}, {p:2 for p in ls[n]})
    for j in reversed(range(n)):const[j]=fold(j,*const[j+1],3)
    for r in range(n+1):
        # Compute both prefixes for every possible truth table on the visible nodes.
        bits={p:1<<i for i,p in enumerate(ls[r])}
        mask=(1<<(1<<len(bits)))-1
        columns={p:(mask//((1<<v)+1))<<v for p,v in bits.items()}
        left=right={p:columns[p[:r]] for p in ls[n]}
        for j in reversed(range(n)):
            left,right=fold(j,left,right,mask)
        failures=left[()] & ~right[()]
        # Compute D and W by equations 10 to 12. Only one witness is returned.
        rows={p:(bool(a & ~const[r][1][p]), (bits[p] if a & ~const[r][1][p]&2 else 0),bits[p]) for p,a in const[r][0].items()}
        for j in reversed(range(r)):
            prev={}
            for p in ls[j]:
                xs=[rows[p+(a,)] for a,k in enumerate(ls[j][p]) if k is not None]
                u,e=const[j][0][p]&2,not(const[j][1][p]&1)
                if w[j]=='U':d,mark=u and any(x[0] for x in xs),sum(b if ok else m for ok,b,m in xs)
                elif w[j]=='E':d,mark=e and any(x[0] for x in xs),sum(b for ok,b,m in xs if ok)
                else:d,mark=all(x[0] for x in xs),sum(x[1] for x in xs)
                prev[p]=bool(d),mark,sum(x[2] for x in xs)
            rows=prev
        d,out,_=rows[()]
        assert bool(failures)==d==bool(failures&(1<<out)), (t,w,r,failures,rows)
        yield d
assert __debug__
total=Counter()
for n in [1,2,3]:
    tn=trees(n)
    sub=Counter()
    for t in tn:
        for w in product('UEC',repeat=n):
            sub.update(check(t,w))
    print(f'length {n}, trees {len(tn)}, failures {sub[True]}, valid {sub[False]}')
    total.update(sub)
assert sum(total.values())==73707
print(f'All {sum(total.values())} cases agree. {total[True]} admit a separator and {total[False]} do not.')
