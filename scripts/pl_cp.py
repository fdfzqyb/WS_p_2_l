import sys
from ortools.sat.python import cp_model
def maxX(m,l,par,n=None,timelimit=60):
    n=n or 2*l+5
    c=[0]*m
    for i in range(1,n+1): c[i%m]+=1
    M=cp_model.CpModel()
    mu=[M.NewIntVar(0,c[r],f'mu{r}') for r in range(m)]
    pres=[M.NewBoolVar(f'p{r}') for r in range(m)]
    heavy=[M.NewBoolVar(f'h{r}') for r in range(m)]
    for r in range(m):
        M.Add(mu[r]>=1).OnlyEnforceIf(pres[r]); M.Add(mu[r]==0).OnlyEnforceIf(pres[r].Not())
        M.Add(mu[r]>=2).OnlyEnforceIf(heavy[r]); M.Add(mu[r]<=1).OnlyEnforceIf(heavy[r].Not())
    M.Add(sum(mu)==l+2)
    sg=M.NewIntVar(0,m-1,'sg'); q=M.NewIntVar(0,(l+2)*m,'q')
    M.Add(sum(r*mu[r] for r in range(m))==sg+m*q)
    # parity of sigma fixed (m even so parity of sigma mod m is well defined)
    k=M.NewIntVar(0,m,'k'); M.Add(sg==2*k+par)
    # sg != 2a+b mod m  for present a,b (a!=b) ; heavy a: sg != 3a
    eqv={}
    for v in range(m):
        e=M.NewBoolVar(f'e{v}'); M.Add(sg==v).OnlyEnforceIf(e); M.Add(sg!=v).OnlyEnforceIf(e.Not()); eqv[v]=e
    for a in range(m):
        for b in range(m):
            v=(2*a+b)%m
            if a!=b: M.AddBoolOr([pres[a].Not(),pres[b].Not(),eqv[v].Not()])
            else: M.AddBoolOr([heavy[a].Not(),eqv[v].Not()])
    X=sum(mu[r] for r in range(m) if r%2==par)
    M.Maximize(X)
    S=cp_model.CpSolver(); S.parameters.max_time_in_seconds=timelimit; S.parameters.num_workers=4
    st=S.Solve(M)
    if st in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return int(S.ObjectiveValue()), S.StatusName(st), [S.Value(x) for x in mu], S.Value(sg)
    return None, S.StatusName(st), None, None
if __name__=="__main__":
    m=int(sys.argv[1]); ls=eval(sys.argv[2])
    for l in ls:
        res=[]
        for par in (0,1):
            v,st,mu,sg=maxX(m,l,par)
            res.append((par,v,st))
        print(f"m={m} l={l} floor(l/2)={l//2}  maxX (sigma even / odd):",res,flush=True)
