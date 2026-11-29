import random, itertools, sys
sys.path.insert(0,'.')
from ws import make
# 1. criterion test: |T|=l+2 free  <=>  for all distinct items x,y: sigma != 2y+x (mod m)
def counts_vec(items,m):
    a=[0]*m
    for t in items: a[t%m]+=1
    return tuple(a)
bad=0;tot=0
for trial in range(4000):
    m=random.choice([3,4,5,6,7,8,9,10,11,13]); l=random.randint(2,7)
    n=random.randint(l+2,3*l+6)
    T=random.sample(range(1,n+1),l+2)
    free=make(m,l)(counts_vec(T,m))
    s=sum(T)
    crit=all((s-(2*y+x))%m!=0 for y in T for x in T if x!=y)
    tot+=1
    if free!=crit: bad+=1
print("criterion mismatches:",bad,"of",tot)
