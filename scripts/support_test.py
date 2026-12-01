# Class-level CP-SAT test: does a free (l+2)-set in [n] (n = 2l+2..2l+4) exist that meets more than M = m/2 residue classes? usage: python3 support.py m l1 l2 ...
import sys
from ortools.sat.python import cp_model
def test(m, l, n, minsupp, extra=0):
    c=[0]*m
    for i in range(1,n+1): c[i%m]+=1
    md=cp_model.CpModel()
    a=[md.NewIntVar(0,c[r],f"a{r}") for r in range(m)]
    p=[md.NewBoolVar(f"p{r}") for r in range(m)]
    q=[md.NewBoolVar(f"q{r}") for r in range(m)]
    for r in range(m):
        md.Add(a[r]>=1).OnlyEnforceIf(p[r]); md.Add(a[r]==0).OnlyEnforceIf(p[r].Not())
        md.Add(a[r]>=2).OnlyEnforceIf(q[r]); md.Add(a[r]<=1).OnlyEnforceIf(q[r].Not())
    N=l+2+extra
    md.Add(sum(a)==N)
    sg=md.NewIntVar(0,m-1,"sg"); t=md.NewIntVar(0,10**6,"t")
    md.Add(sum(r*a[r] for r in range(m))==sg+m*t)
    # (l+2)-subset criterion only valid for N==l+2
    for x in range(m):
        for y in range(m):
            if x!=y:
                md.Add(sg!=(2*x+y)%m).OnlyEnforceIf([p[x],p[y]])
        md.Add(sg!=(3*x)%m).OnlyEnforceIf(q[x])
    md.Add(sum(p)>=minsupp)
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=120; s.parameters.num_workers=4
    st=s.Solve(md)
    if st in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return [s.Value(x) for x in a]
    return None if st==cp_model.INFEASIBLE else "unknown"
if __name__=="__main__":
    m=int(sys.argv[1]); M=m//2
    for l in map(int,sys.argv[2:]):
        for n in (2*l+2,2*l+3,2*l+4):
            for ms in (M+1,):
                print(m,l,n,"supp>=",ms,test(m,l,n,ms),flush=True)
