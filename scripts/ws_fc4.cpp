// Is {1..2l+4} a disjoint union of two FULL-class halves R, R^c (|R|=|R^c|=m/2 classes, each with exactly l+2 elements),
// both free?  free(S) <=> sigma_S not in 2S+S  (a,b in S, a=b allowed).   usage: ws_fc4 m lo hi  -> prints "l 0/1"
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
int m;
static inline u64 rot(u64 x,int t){t%=m;if(!t)return x;u64 full=((1ULL<<m)-1);return ((x<<t)|(x>>(m-t)))&full;}
bool freeSet(u64 S,long long sigma){
  u64 sum=0; for(int a=0;a<m;a++) if(S>>a&1) sum|=rot(S,2*a);
  return !((sum>>(int)(sigma%m))&1);
}
int main(int argc,char**argv){
  m=atoi(argv[1]); int lo=atoi(argv[2]),hi=atoi(argv[3]); int M=m/2;
  u64 full=((1ULL<<m)-1);
  // enumerate subsets of size M containing class 1 (class 1 vs complement symmetry) via Gosper's hack over m-1 bits
  for(int l=lo;l<hi;l++){
    int n=2*l+4; vector<long long> cnt(m,0),sm(m,0);
    for(int i=1;i<=n;i++){cnt[i%m]++;sm[i%m]+=i;}
    long long tot=0; for(int r=0;r<m;r++) tot+=sm[r];
    bool ok=false;
    // choose M classes among m, with class 0 NOT in R (symmetry)
    u64 S=(1ULL<<M)-1; // over bits 1..m-1 shifted by 1
    u64 lim=1ULL<<(m-1);
    while(S<lim){
      u64 R=S<<1; long long N=0,sg=0;
      for(int r=0;r<m;r++) if(R>>r&1){N+=cnt[r];sg+=sm[r];}
      if(N==l+2 && freeSet(R,sg) && freeSet(full^R,tot-sg)){ok=true;break;}
      u64 c=S&-S, r=S+c; S=(((r^S)>>2)/c)|r;
    }
    printf("%d %d\n",l,ok?1:0); fflush(stdout);
  }
}
