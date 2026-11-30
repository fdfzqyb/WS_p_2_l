"""Finite model of the proof for m = 6 (stable regime l >= 36).

Structure used (to be proved): in [1, 2l+4] every free set has <= l+2 elements; a free (l+2)-set lies in
<= 3 residue classes mod 6.  So for n = 2l+3 or 2l+4 the larger colour A (|A| = l+2) is supported on a
3-subset R of Z/6 with small deficits e_r = c_r - a_r, and B = the rest (size l+1 or l+2).
Class-level criterion (m = 6):
  size l+2 : sigma != 2a+b (a != b present) and sigma != 3a (a with count >= 2)
  size l+1 : sigma != 2y for present y
"""
import sys
from itertools import combinations, product
m = 6

def counts(n):
    c = [0]*m
    for i in range(1, n+1): c[i % m] += 1
    return c

def free_l2(v, sg):
    pres = [r for r in range(m) if v[r] >= 1]
    for a in pres:
        for b in pres:
            if a != b and (2*a + b - sg) % m == 0: return False
        if v[a] >= 2 and (3*a - sg) % m == 0: return False
    return True

def free_l1(v, sg):
    return all((2*y - sg) % m != 0 for y in range(m) if v[y] >= 1)

def free(v, l, sg):
    N = sum(v)
    if N <= l: return True
    if N == l+1: return free_l1(v, sg)
    if N == l+2: return free_l2(v, sg)
    return False          # N >= l+3 : impossible in this regime (proved via PL)

def model_feasible(l, n, dmax=4):
    c = counts(n)
    for R in combinations(range(m), 3):
        # A supported on R with deficits e_r in [0, dmax]
        for e in product(range(dmax+1), repeat=3):
            a = [0]*m
            for r, er in zip(R, e): a[r] = c[r] - er
            if min(a) < 0: continue
            if sum(a) != l+2: continue
            b = [c[r]-a[r] for r in range(m)]
            sa = sum(r*a[r] for r in range(m)) % m
            sb = sum(r*b[r] for r in range(m)) % m
            if free(a, l, sa) and free(b, l, sb): return True
    return False

if __name__ == "__main__":
    tab = {}
    for line in open('/home/user/WS_p_2_l/data/WS_m_2_l_table_m2mod4.txt'):
        if line.startswith('#'): continue
        mm, l, n = map(int, line.split())
        if mm == 6: tab[l] = n
    bad = 0; tot = 0
    for l in range(36, 36+54):
        pred = 2*l + 2
        for k in (3, 4):
            if model_feasible(l, 2*l+k): pred = 2*l+k
        tot += 1
        if pred != tab[l]:
            bad += 1; print("MISMATCH l", l, "model", pred-2*l, "table", tab[l]-2*l)
    print("m=6 model vs CP-SAT table, l = 36..89:", tot, "checked,", bad, "mismatches")
