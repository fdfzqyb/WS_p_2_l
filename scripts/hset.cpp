// enumerate H subset Z/m, |H|>=m/2, with 2H+H != Z/m ; classify by profile (u0,u1,u2,u3) = counts per residue mod 4
#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
  int m=atoi(argv[1]); int minsz=atoi(argv[2]);
  uint32_t full=(m==32)?~0u:((1u<<m)-1);
  auto rot=[&](uint32_t x,int t){t%=m; if(!t) return x; return ((x<<t)|(x>>(m-t)))&full;};
  map<array<int,4>,long long> prof; long long tot=0;
  map<array<int,4>,uint32_t> example;
  for(uint32_t H=1;H<=full;H++){
    int sz=__builtin_popcount(H); if(sz<minsz) continue;
    uint32_t twoH=0; for(int r=0;r<m;r++) if((H>>r)&1) twoH|=1u<<((2*r)%m);
    uint32_t S=0;
    for(int r=0;r<m;r++) if((twoH>>r)&1) S|=rot(H,r);
    if(S!=full){ array<int,4> p={0,0,0,0}; for(int r=0;r<m;r++) if((H>>r)&1) p[r%4]++; prof[p]++; tot++; if(!example.count(p)) example[p]=H; }
  }
  printf("m=%d |H|>=%d : %lld sets with 2H+H != Z/m\n",m,minsz,tot);
  for(auto&kv:prof) printf("  profile(res mod4 = 0,1,2,3) = %d %d %d %d : %lld   e.g. H=%x\n",kv.first[0],kv.first[1],kv.first[2],kv.first[3],kv.second,example[kv.first]);
}
