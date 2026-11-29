import sys
def exists_free_T(p,l,n=None):
    n=n or 2*l+3
    c=[0]*p
    for i in range(1,n+1): c[i%p]+=1
    # state: (total, sigma, statuses) statuses tuple of 0/1/2 (absent/single/heavy)
    cur={(0,0,()):1}
    for r in range(p):
        nxt={}
        for (tot,sg,st) in cur:
            for mu in range(0,min(c[r],l+2-tot)+1):
                s=0 if mu==0 else (1 if mu==1 else 2)
                key=(tot+mu,(sg+mu*r)%p,st+(s,))
                nxt[key]=1
        cur=nxt
    for (tot,sg,st) in cur:
        if tot!=l+2: continue
        R=[r for r in range(p) if st[r]>0]
        forb=set()
        for a in R:
            for b in R:
                if a!=b: forb.add((2*a+b)%p)
                elif st[a]==2: forb.add((3*a)%p)
        if sg not in forb: return True
    return False
p=int(sys.argv[1]); ls=eval(sys.argv[2])
print(p,[(l,exists_free_T(p,l)) for l in ls],flush=True)
