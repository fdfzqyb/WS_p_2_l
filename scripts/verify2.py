import sys, random
sys.path.insert(0,'.')
from ws import make
def cv(items,m):
    a=[0]*m
    for t in items: a[t%m]+=1
    return tuple(a)
def construct(p,l):
    n=2*l+2
    inv2=pow(2,-1,p)
    tot=(l+1)*(2*l+3)%p        # sigma_U+sigma_V
    tgt=tot*inv2%p             # u+v
    # need class u (no item of U ≡ u where u = sigma_U/2), class v for V
    for u in range(p):
        v=(tgt-u)%p
        if u==v: continue
        cu=[x for x in range(1,n+1) if x%p==u]   # must go to V
        cv_=[x for x in range(1,n+1) if x%p==v]  # must go to U
        pool=[x for x in range(1,n+1) if x%p not in (u,v)]
        w=l+1-len(cv_)
        if w<0 or w>len(pool): continue
        need=(2*u-sum(cv_))%p
        # randomized search for w-subset W of pool with sum ≡ need
        for _ in range(3000):
            W=random.sample(pool,w)
            if sum(W)%p==need:
                U=cv_+W; Us=set(U); V=[x for x in range(1,n+1) if x not in Us]
                if len(U)==l+1 and len(V)==l+1: return U,V
    return None
ok=bad=0
for p in [5,7,11,13]:
    res=[]
    for l in range(4,61):
        r=construct(p,l)
        if r is None: res.append((l,'noconstr')); continue
        U,V=r; f=make(p,l)
        good=f(cv(U,p)) and f(cv(V,p))
        res.append((l,'ok' if good else 'BAD'))
    print(p,[(l,s) for l,s in res if s!='ok'] or 'all ok for l=4..60',flush=True)
