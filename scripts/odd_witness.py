# Builds a free set with l+2 elements in [1,2l+3] from the exact class-level model and re-checks it from the definition.
import sys, itertools
from ortools.sat.python import cp_model
def witness(m,l):
    n=2*l+3
    c=[0]*m
    for i in range(1,n+1): c[i%m]+=1
    md=cp_model.CpModel()
    a=[md.NewIntVar(0,c[r],f"a{r}") for r in range(m)]
    p=[md.NewBoolVar(f"p{r}") for r in range(m)]
    q=[md.NewBoolVar(f"q{r}") for r in range(m)]
    for r in range(m):
        md.Add(a[r]>=1).OnlyEnforceIf(p[r]); md.Add(a[r]==0).OnlyEnforceIf(p[r].Not())
        md.Add(a[r]>=2).OnlyEnforceIf(q[r]); md.Add(a[r]<=1).OnlyEnforceIf(q[r].Not())
    md.Add(sum(a)==l+2)
    sg=md.NewIntVar(0,m-1,"sg"); t=md.NewIntVar(0,10**7,"t")
    md.Add(sum(r*a[r] for r in range(m))==sg+m*t)
    for x in range(m):
        for y in range(m):
            if x!=y: md.Add(sg!=(2*x+y)%m).OnlyEnforceIf([p[x],p[y]])
        md.Add(sg!=(3*x)%m).OnlyEnforceIf(q[x])
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=60
    st=s.Solve(md)
    assert st in (cp_model.OPTIMAL,cp_model.FEASIBLE)
    cnt=[s.Value(x) for x in a]
    T=[]
    for r in range(m):
        elems=[x for x in range(1,n+1) if x%m==r][:cnt[r]]
        T+=elems
    return sorted(T),n
def check(T,m,l):
    # direct definition: no l pairwise distinct x_i and y (distinct from them) in T with sum x_i = y mod m
    Ts=set(T)
    for X in itertools.combinations(T,l):
        sx=sum(X)
        for y in T:
            if y not in X and (sx-y)%m==0: return False
    return True
for m,l in ((5,5),(7,11),(13,27),(17,44)):
    T,n=witness(m,l)
    ok=check(T,m,l)
    print(f"m={m} l={l}: |T|={len(T)} (= l+2: {len(T)==l+2}), T in [1,{n}], free by direct enumeration: {ok}; halved threshold 8l>=m(m+3): {8*l>=m*(m+3)}",flush=True)
