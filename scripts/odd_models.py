# Class-level CP-SAT models for odd m: feasible(m, l, tie) decides whether a free set with l+2 elements exists in [2l+3]
# (tie=True: sigma is the actual sum, i.e. the exact model; tie=False: sigma is free, a relaxation). usage: python3 odd_models.py m
import sys
from ortools.sat.python import cp_model
def feasible(m,l,tie):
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
    sg=md.NewIntVar(0,m-1,"sg")
    if tie:
        t=md.NewIntVar(0,10**7,"t")
        md.Add(sum(r*a[r] for r in range(m))==sg+m*t)
    for x in range(m):
        for y in range(m):
            if x!=y: md.Add(sg!=(2*x+y)%m).OnlyEnforceIf([p[x],p[y]])
        md.Add(sg!=(3*x)%m).OnlyEnforceIf(q[x])
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=60; s.parameters.num_workers=4
    st=s.Solve(md)
    return st in (cp_model.OPTIMAL,cp_model.FEASIBLE), st==cp_model.UNKNOWN
if __name__=="__main__":
    m=int(sys.argv[1])
    for tie in (True,False):
        last=None
        for l in range(m, m*m//2):
            ok,unk=feasible(m,l,tie)
            if ok: last=l
        print("m",m,"tie" if tie else "relaxed (sigma free)","largest l with free (l+2)-set in [2l+3]:",last,"; proved threshold m(m+3)/4 =",m*(m+3)/4,flush=True)
