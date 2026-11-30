import sys
from ortools.sat.python import cp_model
def exists_free(m,l,N=None,size=None,tl=20):
    N=N or 2*l+3; size=size or l+2
    c=[0]*m
    for i in range(1,N+1): c[i%m]+=1
    M=cp_model.CpModel()
    mu=[M.NewIntVar(0,c[r],f'mu{r}') for r in range(m)]
    pres=[M.NewBoolVar(f'p{r}') for r in range(m)]
    heavy=[M.NewBoolVar(f'h{r}') for r in range(m)]
    for r in range(m):
        M.Add(mu[r]>=1).OnlyEnforceIf(pres[r]); M.Add(mu[r]==0).OnlyEnforceIf(pres[r].Not())
        M.Add(mu[r]>=2).OnlyEnforceIf(heavy[r]); M.Add(mu[r]<=1).OnlyEnforceIf(heavy[r].Not())
    M.Add(sum(mu)==size)
    sg=M.NewIntVar(0,m-1,'sg'); q=M.NewIntVar(0,size*m,'q')
    M.Add(sum(r*mu[r] for r in range(m))==sg+m*q)
    eqv=[]
    for v in range(m):
        e=M.NewBoolVar(f'e{v}'); M.Add(sg==v).OnlyEnforceIf(e); M.Add(sg!=v).OnlyEnforceIf(e.Not()); eqv.append(e)
    for a in range(m):
        for b in range(m):
            v=(2*a+b)%m
            if a!=b: M.AddBoolOr([pres[a].Not(),pres[b].Not(),eqv[v].Not()])
            else: M.AddBoolOr([heavy[a].Not(),eqv[v].Not()])
    S=cp_model.CpSolver(); S.parameters.max_time_in_seconds=tl; S.parameters.num_workers=1
    st=S.Solve(M)
    if st in (cp_model.OPTIMAL,cp_model.FEASIBLE): return True
    if st==cp_model.INFEASIBLE: return False
    return None
if __name__=="__main__":
    m=int(sys.argv[1]); hi=int(sys.argv[2])
    last=None; unknown=[]
    for l in range(2,hi+1):
        r=exists_free(m,l)
        if r is None: unknown.append(l)
        if r: last=l
    print(f"m={m}: largest l<= {hi} with a free (l+2)-set in [1,2l+3]: {last}; unknown={unknown}; m^2={m*m}",flush=True)
