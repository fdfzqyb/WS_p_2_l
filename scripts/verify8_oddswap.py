import sys
from ws import make
def cv(items,m):
    a=[0]*m
    for t in items: a[t%m]+=1
    return tuple(a)
def construct2(m,l):
    n=2*l+2
    t=(l+1)*(2*l+3)%m
    inv2=pow(2,-1,m)
    # choose u != v with 2(u+v) = t
    if t%m!=0: u,v=0,(t*inv2)%m
    else: u,v=1,m-1
    assert u!=v and (2*(u+v)-t)%m==0
    cls=lambda a:[x for x in range(1,n+1) if x%m==a]
    Cu,Cv=cls(u),cls(v)
    P=[x for x in range(1,n+1) if x%m not in (u,v)]
    Q=[a for a in range(m) if a not in (u,v)]
    reps={}
    for q in Q:
        xs=[x for x in P if x%m==q]
        if len(xs)<2: return None,'class<2'
        reps[q]=(xs[0],xs[1])
    X0=[reps[q][0] for q in Q]; Y0=set(reps[q][1] for q in Q)
    w=l+1-len(Cv)
    if w<len(Q) or w+len(Q)>len(P): return None,'size'
    extra=[x for x in P if x not in set(X0) and x not in Y0]
    W0=X0+extra[:w-len(Q)]
    tau=(2*u-sum(Cv))%m
    d=(tau-sum(W0))%m
    W=list(W0)
    if d!=0:
        ok=False
        for a in Q:
            if (a+d)%m in Q:
                W.remove(reps[a][0]); W.append(reps[(a+d)%m][1]); ok=True; break
        if not ok: return None,'nopair'
    U=sorted(set(Cv)|set(W)); Us=set(U); V=[x for x in range(1,n+1) if x not in Us]
    return (U,V),None
bad=[];fails=[]
for m in range(5,34,2):
    for l in range(m+1,m+31):
        r,err=construct2(m,l)
        if r is None: fails.append((m,l,err)); continue
        U,V=r; f=make(m,l)
        if not (len(U)==l+1 and len(V)==l+1 and f(cv(U,m)) and f(cv(V,m))): bad.append((m,l))
print("construction failures (could not build):",fails[:5],len(fails))
print("verification failures:",bad[:5],len(bad))
