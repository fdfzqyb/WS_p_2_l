import sys, itertools, functools
def make(m,l):
    full=(1<<m)-1
    def rot(mask,t):
        t%=m
        return ((mask<<t)|(mask>>(m-t)))&full if t else mask
    @functools.lru_cache(maxsize=None)
    def free(a):
        # a: tuple counts per residue 0..m-1 ; weakly l-sum-free mod m ?
        for y in range(m):
            if a[y]==0: continue
            b=list(a); b[y]-=1
            # reach[j] = bitmask of sums mod m using j items
            reach=[0]*(l+1); reach[0]=1
            for r in range(m):
                cap=min(b[r],l)
                if cap==0: continue
                new=reach[:]
                for j in range(l+1):
                    if reach[j]==0: continue
                    for t in range(1,cap+1):
                        if j+t>l: break
                        new[j+t]|=rot(reach[j],t*r)
                reach=new
            if (reach[l]>>y)&1: return False
        return True
    return free
def counts(n,m):
    c=[0]*m
    for i in range(1,n+1): c[i%m]+=1
    return c
def feasible(n,m,l,k,free):
    c=counts(n,m)
    # k-partition of count vector into k free vectors; DFS
    def rec(c,k,first_bound=None):
        if k==1: return free(tuple(c))
        # enumerate a <= c with free(a)
        rng=[range(x+1) for x in c]
        for a in itertools.product(*rng):
            if not free(a): continue
            rest=tuple(x-y for x,y in zip(c,a))
            if rec(rest,k-1): return True
        return False
    return rec(c,k)
def WS(m,l,k):
    free=make(m,l)
    n=1
    while feasible(n+1,m,l,k,free): n+=1
    return n
if __name__=="__main__":
    k=int(sys.argv[1]); ms=eval(sys.argv[2]); ls=eval(sys.argv[3])
    for m in ms:
        print("m=",m,[ (l,WS(m,l,k)) for l in ls],flush=True)
