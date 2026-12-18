"""Compare the exact criteria for m = 2 (mod 4) (C4: ws_fc4, C3: ws_def3) with the solver data.
usage: python3 criteria_vs_data.py DIR_WITH_BINARIES
prints, for m = 6, 10, 14, 18, the l where the criteria disagree with the stored values
(data/WS_m_2_l_table_m2mod4.txt); the criteria are proved exact for 4l >= m(m+6) only."""
import subprocess, collections, sys
E = sys.argv[1].rstrip('/') + '/'
d = collections.defaultdict(dict)
for line in open('data/WS_m_2_l_table_m2mod4.txt'):
    if line.startswith('#') or not line.strip():
        continue
    m, l, n = map(int, line.split()); d[m][l] = n
def run(prog, m, lo, hi):
    out = subprocess.run([E + prog, str(m), str(lo), str(hi)], capture_output=True, text=True).stdout.split('\n')
    return {int(t[0]): int(t[1]) for t in (ln.split() for ln in out) if len(t) == 2}
for m in (6, 10, 14, 18):
    hi = max(d[m]) + 1
    c4, c3 = run('ws_fc4', m, 2, hi), run('ws_def3', m, 2, hi)
    bad = [(l, 4 if c4[l] else (3 if c3[l] else 2), d[m][l] - 2 * l) for l in range(2, hi)
           if (4 if c4[l] else (3 if c3[l] else 2)) != d[m][l] - 2 * l]
    print(m, "proved range: 4l >=", m * (m + 6), "| disagreements (l, criteria, true):", bad)
