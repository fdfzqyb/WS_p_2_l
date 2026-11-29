import sys, random
from math import gcd
sys.path.insert(0,'.')
from ws import make
def cv(items,m):
    a=[0]*m
    for t in items: a[t%m]+=1
    return tuple(a)
def construct(m,l):
    """rigorous swap construction for odd m>=5"""
    n=2*l+2
    inv2=pow(2,-1,m)
    tgt=(l+1)*(2*l+3)*inv2%m
    cls=lambda r:[x for x in range(1,n+1) if x%m==r]
    for u in range(m):
        v=(tgt-u)%m
        if u==v: continue
        Cu,Cv=cls(u),cls(v)
        # two pool residues with unit difference
        pair=None
        for r1 in range(m):
            r2=(r1+1)%m
            if r1 not in (u,v) and r2 not in (u,v): pair=(r1,r2);break
        if not pair: continue
        r1,r2=pair
        X1,X2=cls(r1),cls(r2)
        pool=[x for x in range(1,n+1) if x%m not in (u,v)]
        w=l+1-len(Cv)
        if w<m-1 or len(pool)-w<m-1 or len(X1)<m-1 or len(X2)<m-1: continue
        # W0: m-1 elements of X1, none of m-1 reserved elements of X2, rest arbitrary from others
        keep=X1[:m-1]; reserve=set(X2[:m-1])
        rest=[x for x in pool if x not in set(keep) and x not in reserve]
        W0=keep+rest[:w-(m-1)]
        assert len(W0)==w
        need=(2*u-sum(Cv))%m
        s0=sum(W0)%m
        d=(r2-r1)%m
        for j in range(m):
            # replace j elements of keep by j elements of reserve: sum changes by j*(r2-r1)
            if (s0+j*d)%m==need:
                W=set(W0); 
                for t in range(j): W.remove(keep[t]); W.add(X2[t])
                U=sorted(set(Cv)|W); Us=set(U); V=[x for x in range(1,n+1) if x not in Us]
                return U,V
    return None
for m in [5,7,9,11,13,15,21,25,27]:
    bad=[];none=[]
    ls=list(range(m*m,m*m+4))+[m*m+17]
    for l in ls:
        r=construct(m,l)
        if r is None: none.append(l); continue
        U,V=r; f=make(m,l)
        if not (len(U)==l+1 and len(V)==l+1 and f(cv(U,m)) and f(cv(V,m))): bad.append(l)
    print(m,'l=m^2..:', 'no-construction',none,'BAD',bad,flush=True)
