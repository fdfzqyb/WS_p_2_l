# Off-diagonal variant of ws_cls.py: WS_m(2; l1, l2) at class level, sizes up to l_i+2+jmax encoded (values are LOWER bounds when the cap binds). usage: python3 offdiag.py m "[(l1,l2),...]" [jmax]
"""(Adapted from ws_cls.py) Residue-class-level solver for WS_m(2, l) when n is about 2l.

Everything is decided from the class counts c_r = #{i in [1,n] : i = r mod m}.

A colour class A with count vector mu (|A| = N) is weakly l-sum-free iff
  N <= l      : always,
  N == l+1    : sigma != 2y (mod m) for every present class y            (Fact 3),
  N >= l+2    : every (l+2)-subset T is free, i.e. for every multiset R of j = N-l-2 removed
                elements, with nu = mu - R and s = sigma - sum(R):
                  s != 2a+b (mod m)  for present a != b in nu,   s != 3a for nu_a >= 2.
This is exact for every N >= l+2 (a set with >= l+2 elements is free iff all its (l+2)-subsets are).

usage: python3 ws_cls.py m "range(lo,hi)" [jmax]
prints  m l n  (n = WS_m(2,l)) for each l, provided no free set larger than l+2+jmax is needed.
"""
import sys
from itertools import combinations_with_replacement
from ortools.sat.python import cp_model


def class_counts(n, m):
    c = [0] * m
    for i in range(1, n + 1):
        c[i % m] += 1
    return c


def feasible(m, l1, l2, n, jmax=3, workers=4, timelimit=600):
    """Is {1..n} splittable into two weakly l-sum-free classes?  Returns (bool, split or None)."""
    c = class_counts(n, m)
    for NA in range(0, min(n, l1 + 2 + jmax) + 1):
        NB = n - NA
        if NB > l2 + 2 + jmax:
            continue
        res = solve_sizes(m, l1, l2, n, c, NA, NB, workers, timelimit)
        if res is not None:
            return True, res
    return False, None


def solve_sizes(m, l1, l2, n, c, NA, NB, workers, timelimit):
    M = cp_model.CpModel()
    a = [M.NewIntVar(0, c[r], f"a{r}") for r in range(m)]
    M.Add(sum(a) == NA)
    for colour, N, mu, l in (("A", NA, a, l1), ("B", NB, [c[r] - a[r] for r in range(m)], l2)):
        if N <= l:
            continue
        # sigma of this colour
        sg = M.NewIntVar(0, m - 1, f"sg{colour}")
        q = M.NewIntVar(0, N * m, f"q{colour}")
        M.Add(sum(r * mu[r] for r in range(m)) == sg + m * q)
        e = []
        for v in range(m):
            b = M.NewBoolVar(f"e{colour}{v}")
            M.Add(sg == v).OnlyEnforceIf(b)
            M.Add(sg != v).OnlyEnforceIf(b.Not())
            e.append(b)
        if N == l + 1:
            g1 = []
            for y in range(m):
                p = M.NewBoolVar(f"p{colour}{y}")
                M.Add(mu[y] >= 1).OnlyEnforceIf(p)
                M.Add(mu[y] <= 0).OnlyEnforceIf(p.Not())
                M.AddBoolOr([p.Not(), e[(2 * y) % m].Not()])
            continue
        j = N - l - 2
        T = j + 2
        g = [[None] * (T + 1) for _ in range(m)]
        for r in range(m):
            for t in range(1, T + 1):
                if t > c[r]:
                    break
                b = M.NewBoolVar(f"g{colour}{r}_{t}")
                M.Add(mu[r] >= t).OnlyEnforceIf(b)
                M.Add(mu[r] <= t - 1).OnlyEnforceIf(b.Not())
                g[r][t] = b
        seen = set()
        for R in combinations_with_replacement(range(m), j):
            Rc = {}
            for r in R:
                Rc[r] = Rc.get(r, 0) + 1
            sR = sum(R) % m
            for aa in range(m):
                for bb in range(aa, m):
                    for (ya, xb) in ((aa, bb), (bb, aa)) if aa != bb else ((aa, bb),):
                        need = dict(Rc)
                        need[ya] = need.get(ya, 0) + 1
                        need[xb] = need.get(xb, 0) + 1
                        if any(need[r] > c[r] for r in need):
                            continue
                        v = (2 * ya + xb + sR) % m
                        key = (tuple(sorted(need.items())), v)
                        if key in seen:
                            continue
                        seen.add(key)
                        M.AddBoolOr([g[r][need[r]].Not() for r in need] + [e[v].Not()])
    S = cp_model.CpSolver()
    S.parameters.max_time_in_seconds = timelimit
    S.parameters.num_workers = workers
    st = S.Solve(M)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return [S.Value(x) for x in a]
    if st == cp_model.UNKNOWN:
        raise RuntimeError(f"timeout m={m} l={l} n={n} NA={NA}")
    return None


def WS(m, l1, l2, jmax=3, **kw):
    n = l1 + l2
    while True:
        ok, _ = feasible(m, l1, l2, n + 1, jmax, **kw)
        if not ok:
            return n
        n += 1


if __name__ == "__main__":
    m = int(sys.argv[1])
    pairs = eval(sys.argv[2])
    jmax = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    for (l1, l2) in pairs:
        w = WS(m, l1, l2, jmax)
        print(m, l1, l2, w, "excess", w - l1 - l2, flush=True)
