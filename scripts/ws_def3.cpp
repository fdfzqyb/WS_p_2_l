// Class-level criterion for "[1,2l+3] is splittable" for m = 2 (mod 4), l >= m^2 (see notes):
// exists S (|S| = M), d >= 0 on S with sum d = ND := sum_S c_r - (l+2), such that with tau = sigma_S - sum r d_r
//   tau not in D(S) = {2a+b : a,b in S}  and  (sigma_n - tau) not in 2*(S^c u supp d).
// usage: ws_def3 m lo hi  -> prints "l 0/1"  (1 = [2l+3] splittable)
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
int main(int argc,char**argv){
  int m=atoi(argv[1]),lo=atoi(argv[2]),hi=atoi(argv[3]); int M=m/2;
  for(int l=lo;l<hi;l++){
    long long n=2LL*l+3, q=n/m, s=n%m; vector<long long> c(m);
    for(int r=0;r<m;r++) c[r]=q+((r>=1&&r<=s)?1:0);
    long long sn=(n*(n+1)/2)%m;
    bool found=false;
    // enumerate S as bitmasks of size M
    for(u64 S=(1ULL<<M)-1; S < (1ULL<<m) && !found; ){
      long long NS=0, sS=0;
      for(int r=0;r<m;r++) if(S>>r&1){NS+=c[r]; sS+=c[r]*r;}
      long long ND=NS-(l+2); sS%=m;
      if(ND>=0 && ND<=2*M){
        // D(S)
        vector<char> inD(m,0), in2Sc(m,0);
        for(int a=0;a<m;a++) if(S>>a&1) for(int b=0;b<m;b++) if(S>>b&1) inD[(2*a+b)%m]=1;
        for(int y=0;y<m;y++) if(!(S>>y&1)) in2Sc[(2*y)%m]=1;
        for(int tau=0;tau<m && !found;tau++){
          if(inD[tau]) continue;
          int v=((sn-tau)%m+m)%m;
          if(in2Sc[v]) continue;
          // DP over r in S with 2r != v
          vector<vector<char>> reach(ND+1, vector<char>(m,0)); reach[0][0]=1;
          for(int r=0;r<m;r++) if((S>>r&1) && (2*r)%m!=v){
            for(int k=0;k<=ND;k++) for(int t=0;t<m;t++) if(reach[k][t]){
              for(int d=1;k+d<=ND;d++) reach[k+d][(t+d*r)%m]=1;   // adds (in-place ok since only increases k)
            }
          }
          int need=(int)(((sS-tau)%m+m)%m);
          if(reach[ND][need]) found=true;
        }
      }
      // next combination (Gosper)
      u64 cc=S&-S, rr=S+cc; S=(((rr^S)>>2)/cc)|rr;
    }
    printf("%d %d\n",l,found?1:0); fflush(stdout);
  }
}
