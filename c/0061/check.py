"""Independent finite checks for the reveal argument in the 0061 draft.
Only abstract permutations and finite field incidence counts are used.
Exact integer/rational identities except KL, evaluated to 1e-9 tolerance.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from functools import lru_cache
from math import log, perm

count = Counter()

def close(x, y):
    assert abs(x-y) < 1e-9, (x,y)

def vals(p, B):
    return tuple(p[i] for i in sorted(B))

def groups(rows, B):
    g=defaultdict(list)
    for p in rows:
        g[vals(p,B)].append(p)
    return g

def divergence(rows, B, n):
    return sum(len(ps)/len(rows)*log(len(ps)/len(rows)*perm(n,len(B)))
               for ps in groups(rows,B).values())

def test(N, lengths):
    I=frozenset(range(N))
    m=sum(lengths)
    E=frozenset(range(m))
    U=list(permutations(range(N)))
    blocks=[]
    start=0
    for b in lengths:
        blocks.append(frozenset(range(start,start+b)))
        start+=b
    @lru_cache(None)
    def f(p):
        a=p[:m]
        return ((sum((i+2)*x**2 for i,x in enumerate(a)) +
                 13*a[0]*a[-1]+a[-2]*a[1]**2+sum(a)**3)%11) < 5
    @lru_cache(None)
    def table(B):
        return {k:F(sum(map(f,g)),len(g)) for k,g in groups(U,B).items()}
    def mean(p,B):
        return table(B)[vals(p,B)]
    def J(p,R):
        return sum(mean(p,R|B) for B in blocks)-(len(blocks)-1)*mean(p,R)
    for n in range(1,N+1):
        for rem in combinations(range(N),n):
            rem=frozenset(rem)
            R=I-rem
            Bs=[B-R for B in blocks if B-R]
            S=E-R
            for labels,rows in groups(U,R).items():
                choices=I-set(labels)
                if S and rem-S:
                    o=min(rem-S)
                    for p in rows:
                        step=sum(J(p,R|{i})-J(p,R) for i in rem)
                        mixed=0
                        for B in Bs:
                            for i in S-B:
                                # Swap i and an outside position to condition on the same label.
                                t=list(p)
                                t[o],t[i]=p[i],p[o]
                                def d(A):
                                    return mean(p,R|A|{i})-mean(t,R|A|{o})
                                h=d(B)-d(set())
                                g=lambda j: table(R|{j})[tuple(p[i] if k==j else p[k] for k in sorted(R|{j}))]-mean(p,R)
                                def k(j):
                                    w=tuple(p[i] if v==j else p[v] for v in sorted(R|B|{j}))
                                    return table(R|B|{j})[w]-mean(p,R|B)-g(j)
                                assert h == k(i)+(sum(k(j) for j in S-B)-sum(g(j) for j in B))/(n-len(S))
                                count["projection"]+=1
                                mixed+=h
                        assert step==mixed
                        count["reveal"]+=1
                for cell in (rows, rows[:1], [p for p in rows if (p[0]*p[-1]+p[1]+2*p[2])%5<2]):
                    if not cell:
                        continue
                    for B in Bs:
                        b=len(B)
                        db=divergence(cell,B,n)
                        occ={a:sum(a in vals(p,B) for p in cell)/len(cell) for a in choices}
                        inside=outside=change=K=corr=0.
                        by=groups(cell,B)
                        for i in rem:
                            by_i=groups(cell,{i})
                            di=divergence(cell,{i},n)
                            change+=sum(len(c)/len(cell)*divergence(c,B-{i},n-1)
                                        for c in by_i.values())-db
                            if i in B:
                                inside+=di
                                continue
                            cond=sum(len(c)/len(cell)*divergence(c,{i},n-b) for c in by.values())
                            out=cond-di
                            outside+=out
                            dot=sum(occ[a]*len(c)/len(cell) for (a,),c in by_i.items())
                            correction=(b/n-dot)/(1-b/n)
                            corr+=correction
                            kval=0.
                            for y,c in by.items():
                                for (a,),v in by_i.items():
                                    if a in y:
                                        continue
                                    p=sum(w[i]==a for w in c)/len(cell)
                                    q=len(c)*len(v)/len(cell)**2/(1-b/n)
                                    kval+=q-p+(p*log(p/q) if p else 0)
                            close(kval, out+correction)
                            assert kval>=-1e-9
                            K+=kval
                            count["relative entropy"]+=1
                        close(change,outside-inside)
                        if b<n:
                            close(corr,sum((x-b/n)**2 for x in occ.values())/(1-b/n))
                        if 2*b<=n:
                            assert K<=change+inside+2*db+1e-9
                        count["block chain rule"]+=1
    assert all(J(p,I)==f(p) for p in U)
    count["terminal"]+=len(U)

for s in [(2,1),(2,1,1),(1,1,1,1)]:
    test(5,s)

for p in (2,3,5,7,11):
    forms=[v for v in product(range(p), repeat=3) if any(v) and next(x for x in v if x)==1]
    values=[]
    for a,b,c in forms:
        w=[(a*x+b*y+c*x*y)%p for x,y in product(range(p),repeat=2)]
        table=Counter(w)
        assert max(table.values())<=2*p
        assert sum(abs(table[i]-p) for i in range(p))<=2*p
        values.append(w)
        count["scalar"]+=1
    for f,g in combinations(values,2):
        exceptional=[k for k in Counter(zip(f,g)).values() if k>2]
        assert not exceptional or exceptional==[p]
        count["two classes"]+=1
# Good steps with many more labels than slots. Color K of n labels red.
# An arbitrary Boolean function of the slot colors is integrated exactly.
def good(n, K, lengths):
    m=sum(lengths)
    assert 4*m*m<=n and m<=K<=n-m
    masks=list(product((0,1),repeat=m))
    blocks=[]
    start=0
    for b in lengths:
        blocks.append(tuple(range(start,start+b)))
        start+=b
    @lru_cache(None)
    def wt(r,t):
        return F(perm(K,r)*perm(n-K,t-r),perm(n,t))
    def f(z):
        return (sum((i+2)**2*x for i,x in enumerate(z))+z[-1]*z[0]*3)%5<2
    @lru_cache(None)
    def value(B,y,i=-1,a=-1):
        # i=m means an outside position is fixed, and -1 means no fixed label.
        ans=F(0)
        for z in masks:
            if tuple(z[k] for k in B)!=y or (0<=i<m and z[i]!=a):
                continue
            w=wt(sum(z)+a,m+1) if i==m else wt(sum(z),m)
            ans+=w*f(z)
        return ans/wt(sum(y)+max(0,a),len(B)+(i>=0))
    total=F(0)
    for B in blocks:
        b=len(B)
        for i in set(range(m))-set(B):
            cols=[F(0),F(0)]
            for y in product((0,1),repeat=b):
                row=F(0)
                for a in (0,1):
                    d=value((),(),i,a)-value((),(),m,a)
                    h=value(B,y,i,a)-value(B,y,m,a)-d
                    color=K if a else n-K
                    present=y.count(a)
                    v=F(color-present,color)*h-F(present,color)*d
                    row+=wt(a,1)*v
                    cols[a]+=wt(sum(y),b)*v
                    total+=wt(a,1)*wt(sum(y),b)*(
                        F(color-present,color)*h*h+F(present,color)*d*d)
                assert row==0
                count["row"]+=1
            for a in (0,1):
                assert cols[a]==-F(b,n)*(value((),(),i,a)-value((),(),m,a))
                count["column"]+=1
    assert 0<total<=4
    count["norm examples"]+=1

for n in (101,211):
    for k in (5,n//2,n-5):
        for sizes in [(2,2,1),(1,1,1,1,1),(4,1)]:
            good(n,k,sizes)
print(dict(count))
