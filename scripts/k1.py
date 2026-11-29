import sys
sys.path.insert(0,'.')
from ws import WS
def formula(m,l):
    best=l  # any l distinct elements: no y
    # n=l+1: differences T_{l+1}-2y, y=1..l+1
    n=l+1
    T=(l+1)*(l+2)//2
    if all((T-2*y)%m for y in range(1,l+2)): best=l+1
    else: return best
    # n>=l+2: differences fill [min,max]
    n=l+2
    while True:
        mn=l*(l+1)//2-n; mx=l*n-l*(l-1)//2-1
        if mn<=0: break
        if (mn//m!=mx//m) or mn%m==0 or mx%m==0: break
        best=n; n+=1
    return best
bad=0
print("WS_23(1,4) brute:",WS(23,4,1),"formula:",formula(23,4))
for m in range(1,26):
    for l in range(2,13):
        a=WS(m,l,1); b=formula(m,l)
        if a!=b: bad+=1; print("MISMATCH",m,l,a,b)
print("mismatches:",bad)
