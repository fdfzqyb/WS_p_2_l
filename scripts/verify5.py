import sys, random, itertools
sys.path.insert(0,'.')
from ws import make
def cv(items,m):
    a=[0]*m
    for t in items: a[t%m]+=1
    return tuple(a)
# Lemma 2 (m=4): for l>=2, n<=2l+5, T of size l+2 in [1,n] is free iff
#   (I) all odd and l even ; (II) exactly one even e, rest odd, l odd, e ≡ sigma (mod 4);
#   (III) exactly one odd o, rest even, o ≡ sigma+2 (mod 4)
def lemma(T,l):
    s=sum(T); E=[t for t in T if t%2==0]; O=[t for t in T if t%2]
    if len(E)==0 and l%2==0: return True
    if len(E)==1 and l%2==1 and E[0]%4==s%4: return True
    if len(O)==1 and O[0]%4==(s+2)%4: return True
    return False
bad=0;tot=0;freecount=0
for l in range(2,9):
    f=make(4,l)
    for n in range(l+2,2*l+6):
        for T in itertools.combinations(range(1,n+1),l+2):
            if sum(1 for _ in [0])==0: pass
            tot+=1
            a=f(cv(T,4)); b=lemma(T,l)
            freecount+=a
            if a!=b: bad+=1; print("MISMATCH",l,n,T,a,b)
    print("l=",l,"checked, mismatches so far",bad,flush=True)
print("total subsets",tot,"free",freecount,"mismatch",bad)
