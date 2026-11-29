import sys, math
sys.path.insert(0,'.')
from ws import make
def cv(items,m):
    a=[0]*m
    for t in items: a[t%m]+=1
    return tuple(a)
def construct(m,l):
    """l = 2 mod 4, m = 0 mod 4, m>=8, n=2l+3 : B = evens \ E* U O*, A = rest"""
    n=2*l+3
    Se=(l+1)*(l+2)
    evens=[x for x in range(2,n+1,2)]
    O=[1,1+m,1+2*m]
    for e1 in range(4,60,4):
        for e2 in range(e1+4,80,4):
            if (e1+e2)%4==0 and (e1+e2-Se)%m!=0:
                E=[e1,e2]
                B=[x for x in evens if x not in E]+O
                A=[x for x in range(1,n+1) if x not in set(B)]
                return n,A,B
    return None
bad=[]
for m in [8,12,16,20,24,28,32,40,48]:
    for l in range(2,200,4):  # l = 2 mod 4
        if l<m-1: continue
        r=construct(m,l)
        if r is None: bad.append((m,l,'none')); continue
        n,A,B=r; f=make(m,l)
        assert sorted(A+B)==list(range(1,n+1))
        if not(len(A)==l+1 and len(B)==l+2 and f(cv(A,m)) and f(cv(B,m))): bad.append((m,l,'FAIL'))
print("l=2 mod 4 construction failures:",bad)
# non-saturated bound:  c*(M/2-1)+M <= floor(l/2)  for l>=m^2
worst=[]
for m in range(8,2001,4):
    M=m//2
    for l in [m*m, m*m+1, m*m+7, 3*m*m]:
        n=2*l+5; c=-(-n//m)
        if c*(M//2-1)+M > l//2: worst.append((m,l))
print("non-saturated bound violations (m up to 2000):",worst[:5],len(worst))
