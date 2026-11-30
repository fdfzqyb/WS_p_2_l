// WS restricted to colourings that are unions of FULL residue classes mod m  (m even, m = 2 mod 4 intended).
// For a set S of classes (bitmask), N = number of elements of [1,n] in S, sigma = sum of them mod m.
//   N <= l      : free
//   N == l+1    : free iff sigma not in 2S                    (Fact 3)
//   N == l+2    : free iff sigma not in 2S+S  (a,b in S, a=b allowed because every class has >= 2 elements)
//   N >= l+3    : treated as NOT free (never needed in the regime studied; checked against CP-SAT)
// usage: ws_fc m lo hi      prints  m l n   with n = max feasible n of this restricted type
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
int m;
static inline u64 rot(u64 x, int t) {
  t %= m; if (!t) return x;
  u64 full = (m == 64) ? ~0ULL : ((1ULL << m) - 1);
  return ((x << t) | (x >> (m - t))) & full;
}
bool freeSet(u64 S, long long N, long long sigma, int l) {
  if (N <= l) return true;
  if (N >= l + 3) return false;
  int s = (int)(sigma % m);
  u64 twoS = 0;           // 2S
  for (int a = 0; a < m; a++) if (S >> a & 1) twoS |= 1ULL << ((2 * a) % m);
  if (N == l + 1) return !((twoS >> s) & 1);
  // N == l+2 : 2a+b, a,b in S
  u64 sum = 0;
  for (int a = 0; a < m; a++) if (S >> a & 1) sum |= rot(S, 2 * a);
  return !((sum >> s) & 1);
}
bool feas(int l, int n) {
  vector<long long> cnt(m, 0), sm(m, 0);
  for (int i = 1; i <= n; i++) { cnt[i % m]++; sm[i % m] += i; }
  long long tot = 0; for (int r = 0; r < m; r++) tot += sm[r];
  u64 full = (1ULL << m) - 1;
  for (u64 S = 0; S <= full; S++) {
    if (S & 1) continue;   // symmetry: class 0 always in the complement  (colour B)
    long long N = 0, sg = 0;
    for (int r = 0; r < m; r++) if (S >> r & 1) { N += cnt[r]; sg += sm[r]; }
    long long N2 = n - N, sg2 = tot - sg;
    if (N > l + 2 || N2 > l + 2) continue;
    if (!freeSet(S, N, sg, l)) continue;
    if (!freeSet(full ^ S, N2, sg2, l)) continue;
    return true;
  }
  return false;
}
int main(int argc, char** argv) {
  m = atoi(argv[1]); int lo = atoi(argv[2]), hi = atoi(argv[3]);
  for (int l = lo; l < hi; l++) {
    int n = 2 * l;
    while (feas(l, n + 1)) n++;
    printf("%d %d %d\n", m, l, n); fflush(stdout);
  }
}
