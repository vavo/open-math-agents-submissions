#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
U bit(int i){return U(1)<<i;}
const U odd=0xaaaaaaaaaaaaaaaaULL;
U primes[129];
U reverseBits(U x){
 x=__builtin_bswap64(x);
 for(auto [d,m]:{pair<int,U>{1,0x5555555555555555ULL},{2,0x3333333333333333ULL},{4,0x0f0f0f0f0f0f0f0fULL}})x=((x>>d)&m)|((x&m)<<d);
 return x;
}
U match(U v,int n){
 U r=reverseBits(v);
 for(int p=2*n-1;p>=3;p-=2)if(primes[p]){
  U pairs=v&(p>63?r<<(p-63):r>>(63-p));
  v^=pairs;
  r^=p>63?pairs>>(p-63):pairs<<(63-p);
 }
 return v;
}
int main(){
 for(int i=3;i<=127;i+=2){
  primes[i]=1;for(int j=3;j*j<=i;j+=2)if(i%j==0)primes[i]=0;
 }
 for(int n=3;n<=59;n++){
  int h=(n+1)/2;
  U base=bit(n)|(bit(h+1)-2);
  U last=bit(n-h-1),first=last,cnt=0;
  #pragma omp parallel for schedule(static) num_threads(6) reduction(min:first) reduction(+:cnt)
  for(U a=0;a<last;a++){
   U v=base|(a<<(h+1));
   int delta=__builtin_popcountll(v&odd)-__builtin_popcountll(v&~odd);
   if(delta<0||delta>1)continue;
   cnt++;
   if(match(v,n)!=2*delta)first=min(first,a);
  }
  cout<<n<<" count "<<cnt<<endl;
  if(first<last){
   U v=base|(first<<(h+1));cout<<"FAIL "<<n<<" "<<v<<" "<<match(v,n)<<endl;
   return 0;
  }
 }
}
