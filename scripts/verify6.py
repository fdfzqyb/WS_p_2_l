import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from ws import make
TABLE = os.path.join(HERE, '..', 'data', 'WS_m_2_l_table.txt')
def cv(items,m):
    a=[0]*m
    for t in items: a[t%m]+=1
    return tuple(a)
def construct(l):
    if l%2==1:
        n=2*l+4
        o0=1
        e0=next(e for e in range(2,n+1,2) if (e-((l+2)*(l+3)+2))%4==0)
        odds=[x for x in range(1,n+1) if x%2]; evens=[x for x in range(1,n+1) if x%2==0]
        A=[x for x in odds if x!=o0]+[e0]; B=[x for x in evens if x!=e0]+[o0]
    elif l%4==0:
        n=2*l+3
        A=[x for x in range(1,n+1) if x%2 and x!=1]; B=[x for x in range(1,n+1) if x%2==0]+[1]
    else:
        n=2*l+1
        A=[x for x in range(1,n+1) if x%2]; B=[x for x in range(1,n+1) if x%2==0]
    return n,A,B
bad=[]
for l in range(2,81):
    n,A,B=construct(l); f=make(4,l)
    assert sorted(A+B)==list(range(1,n+1))
    if not(f(cv(A,4)) and f(cv(B,4))): bad.append(l)
print("construction failures:",bad)
# compare formula with brute-force table
formula=lambda l: 2*l+4 if l%2 else (2*l+3 if l%4==0 else 2*l+1)
d={}
with open(TABLE) as fh:
    for line in fh:
        r = line.split()
        if len(r) == 3 and r[0] == '4':          # rows: m l WS
            d[int(r[1])] = int(r[2])
mismatch = [l for l in d if d[l] != formula(l)]
print("table range",min(d),max(d),"formula mismatches:",mismatch)
if bad or mismatch:
    sys.exit(1)
