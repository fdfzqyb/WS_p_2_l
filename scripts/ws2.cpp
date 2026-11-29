// WS_m(2,l): largest n s.t. [1..n] splits into 2 weakly l-sum-free sets mod m
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
int m,L;
unordered_map<u64,char> memo;
static inline u64 key(const int*a){u64 h=0;for(int i=0;i<m;i++)h=h*61+a[i];return h;} // a_i<61
static inline uint32_t rot(uint32_t x,int t){t%=m; if(!t) return x; uint32_t full=(m==32)?~0u:((1u<<m)-1); return ((x<<t)|(x>>(m-t)))&full;}
bool freeq(const int*a){
  u64 k=key(a); auto it=memo.find(k); if(it!=memo.end()) return it->second;
  bool ok=true;
  int b[32]; 
  for(int y=0;y<m&&ok;y++){
    if(!a[y]) continue;
    memcpy(b,a,sizeof(int)*m); b[y]--;
    vector<uint32_t> reach(L+1,0),nw; reach[0]=1;
    for(int r=0;r<m;r++){
      int cap=min(b[r],L); if(!cap) continue;
      nw=reach;
      for(int j=0;j<=L;j++){ if(!reach[j]) continue;
        for(int t=1;t<=cap&&j+t<=L;t++) nw[j+t]|=rot(reach[j],(int)((long long)t*r%m));
      }
      reach.swap(nw);
    }
    if((reach[L]>>y)&1) ok=false;
  }
  memo[k]=ok; return ok;
}
int c[32];
int A[32],B[32];
bool rec(int r){
  if(r==m) return freeq(A)&&freeq(B);
  // symmetry: nothing fancy
  for(int x=0;x<=c[r];x++){
    A[r]=x; B[r]=c[r]-x;
    // prune: partial vectors (later residues zero) must be free
    int sa=A[r],sb=B[r]; 
    // set later entries zero temporarily
    for(int q=r+1;q<m;q++){A[q]=0;B[q]=0;}
    if(!freeq(A)) break;           // monotone in x: larger x only worse
    if(!freeq(B)) continue;
    if(rec(r+1)) return true;
  }
  return false;
}
bool feas(int n){
  memset(c,0,sizeof c);
  for(int i=1;i<=n;i++) c[i%m]++;
  for(int i=0;i<m;i++) if(c[i]>=60){fprintf(stderr,"count overflow\n");exit(1);}
  return rec(0);
}
int main(int argc,char**argv){
  m=atoi(argv[1]); L=atoi(argv[2]);
  int n=2*L; // lower bound kl
  // monotone: find largest feasible
  while(feas(n+1)) n++;
  printf("%d %d %d\n",m,L,n); fflush(stdout);
}
