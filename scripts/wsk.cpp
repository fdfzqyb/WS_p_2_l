// WS_m(k,l): largest n such that [1..n] splits into k weakly l-sum-free classes mod m
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
int m,L;
unordered_map<u64,char> memoFree;
static inline u64 key(const int*a){u64 h=1469598103934665603ULL;for(int i=0;i<m;i++){h^=(u64)(a[i]+1);h*=1099511628211ULL;}return h;}
static inline uint64_t rotm(uint64_t x,int t){t%=m; if(!t) return x; uint64_t full=(1ULL<<m)-1; return ((x<<t)|(x>>(m-t)))&full;}
static bool choose(const int*b,int q,int target){
  vector<uint64_t> reach(q+1,0),nw; reach[0]=1;
  for(int r=0;r<m;r++){ int cap=min(b[r],q); if(!cap) continue; nw=reach;
    for(int j=0;j<=q;j++){ if(!reach[j]) continue; for(int t=1;t<=cap&&j+t<=q;t++) nw[j+t]|=rotm(reach[j],(int)((long long)t*r%m)); }
    reach.swap(nw);} return (reach[q]>>target)&1; }
bool freeq(const int*a){
  u64 k=key(a); auto it=memoFree.find(k); if(it!=memoFree.end()) return it->second;
  int s=0; long long sg=0; for(int i=0;i<m;i++){s+=a[i]; sg+=(long long)a[i]*i;}
  bool ok=true;
  if(s>L){ int j=s-1-L; int b[64];
    for(int y=0;y<m&&ok;y++){ if(!a[y]) continue; memcpy(b,a,sizeof(int)*m); b[y]--;
      bool bad; if(L<=j) bad=choose(b,L,y); else bad=choose(b,j,(int)(((sg-2LL*y)%m+m)%m));
      if(bad) ok=false; } }
  memoFree[k]=ok; return ok;
}
unordered_map<u64,char> memoPart[16];
bool part(int k,const int*c);
// enumerate first-class vectors a<=c with a free; require rest partitionable into k-1
bool enumA(int k,const int*c,int*a,int r){
  if(r==m){ int rest[64]; for(int i=0;i<m;i++) rest[i]=c[i]-a[i]; return part(k-1,rest); }
  for(int x=c[r];x>=0;x--){   // try large first
    a[r]=x; for(int q=r+1;q<m;q++) a[q]=0;
    if(!freeq(a)) continue;
    if(enumA(k,c,a,r+1)) return true;
  }
  a[r]=0; return false;
}
bool part(int k,const int*c){
  int tot=0; for(int i=0;i<m;i++) tot+=c[i];
  if(tot==0) return true;
  if(k==0) return false;
  if(k==1) return freeq(c);
  u64 key2=key(c); auto it=memoPart[k].find(key2); if(it!=memoPart[k].end()) return it->second;
  int a[64]; memset(a,0,sizeof a);
  bool res=enumA(k,c,a,0);
  memoPart[k][key2]=res; return res;
}
int main(int argc,char**argv){
  m=atoi(argv[1]); L=atoi(argv[2]); int k=atoi(argv[3]);
  int n=k*L; int c[64];
  auto counts=[&](int n){ memset(c,0,sizeof c); for(int i=1;i<=n;i++) c[i%m]++; };
  // lower bound k*l is feasible
  while(true){ counts(n+1); if(part(k,c)) n++; else break; }
  printf("%d %d %d %d\n",m,L,k,n); fflush(stdout);
}
