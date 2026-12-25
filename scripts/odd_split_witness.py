# Verified splittings of [1,2l+3] (odd m) from the class-level solver ws_cls.py; re-checked from the definition.
import sys, itertools
sys.path.insert(0,'/home/user/ws_p_2_l/scripts')
from ws_cls import feasible, class_counts
def free_def(S,m,l):
    S=list(S)
    for X in itertools.combinations(S,l):
        sx=sum(X); Xs=set(X)
        for y in S:
            if y not in Xs and (sx-y)%m==0: return False
    return True
def build(m,l):
    n=2*l+3
    ok,res=feasible(m,l,n,3,workers=4,timelimit=200)
    assert ok, "not feasible"
    A=[]
    for r in range(m):
        cl=[x for x in range(1,n+1) if x%m==r]
        A+=cl[:res[r]]
    B=[x for x in range(1,n+1) if x not in set(A)]
    return sorted(A),sorted(B),n
if __name__=="__main__":
    for m,l in ((13,27),):
        A,B,n=build(m,l)
        print(f"m={m} l={l} n={n} |A|={len(A)} |B|={len(B)} A free: {free_def(A,m,l)} B free: {free_def(B,m,l)}",flush=True)
        print("A=",A); print("B=",B)
