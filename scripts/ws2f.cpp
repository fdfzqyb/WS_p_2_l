// fast WS_m(2,l): free(a) uses min(l, left-out count) DP
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
int m,L;
unordered_map<u64,char> memo;
static inline u64 key(const int*a){u64 h=1469598103934665603ULL;for(int i=0;i<m;i++){h^=(u64)(a[i]+1);h*=1099511628211ULL;}return h;}
static inline uint64_t rotm(uint64_t x,int t){t%=m; if(!t) return x; uint64_t full=(1ULL<<m)-1; return ((x<<t)|(x>>(m-t)))&full;}
// can we choose exactly q items from b (counts) with sum ≡ target?  DP bitmask per j
static bool choose(const int*b,int q,int target){
  vector<uint64_t> reach(q+1,0),nw; reach[0]=1;
  for(int r=0;r<m;r++){
    int cap=min(b[r],q); if(!cap) continue;
    nw=reach;
    for(int j=0;j<=q;j++){ if(!reach[j]) continue;
      for(int t=1;t<=cap&&j+t<=q;t++) nw[j+t]|=rotm(reach[j],(int)((long long)t*r%m));
    }
    reach.swap(nw);
  }
  return (reach[q]>>target)&1;
}
bool freeq(const int*a){
  u64 k=key(a); auto it=memo.find(k); if(it!=memo.end()) return it->second;
  int s=0; long long sg=0; for(int i=0;i<m;i++){s+=a[i]; sg+=(long long)a[i]*i;}
  bool ok=true;
  if(s>L){
    int j=s-1-L; // left-out count when using L items for y
    int b[64];
    for(int y=0;y<m&&ok;y++){
      if(!a[y]) continue;
      memcpy(b,a,sizeof(int)*m); b[y]--;
      bool bad;
      if(L<=j) bad=choose(b,L,y);
      else bad=choose(b,j,(int)(((sg-2LL*y)%m+m)%m));
      if(bad) ok=false;
    }
  }
  memo[k]=ok; return ok;
}
int c[64],A[64],B[64];
bool rec(int r){
  if(r==m) return freeq(A)&&freeq(B);
  for(int x=0;x<=c[r];x++){
    A[r]=x; B[r]=c[r]-x;
    for(int q=r+1;q<m;q++){A[q]=0;B[q]=0;}
    if(!freeq(A)) break;
    if(!freeq(B)) continue;
    if(rec(r+1)) return true;
  }
  return false;
}
bool feas(int n){
  memset(c,0,sizeof c);
  for(int i=1;i<=n;i++) c[i%m]++;
  return rec(0);
}
int main(int argc,char**argv){
  m=atoi(argv[1]); L=atoi(argv[2]);
  int n=2*L;
  while(feas(n+1)) n++;
  printf("%d %d %d\n",m,L,n); fflush(stdout);
}
