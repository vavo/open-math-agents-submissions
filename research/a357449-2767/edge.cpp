#include<bits/stdc++.h>
using namespace std;
using W=uint64_t;
const int K=24, N=1<<K;
W used[N/64+3],seen[N/64+3];
int age[N],first[N];
int M=0,m=1,suffix=0;
void setbit(W *a,int x){a[x>>6]|=W(1)<<(x&63);}
bool has(W *a,int x){return (a[x>>6]>>(x&63))&1;}
int nextfree(int start){
 int o=M&63;
 for(int j=start>>6;j<(N-M)/64;j++){
   int u=j+(M>>6);
   W f=seen[u]>>o;
   if(o)f|=seen[u+1]<<(64-o);
   W a=~(used[j]|f);
   if(j==start/64)a&=~W(0)<<(start&63);
   if(a)return 64*j+__builtin_ctzll(a);
 }
 return -1;
}
void append(int x,int n){
 setbit(used,x);
 for(int b=x?31-__builtin_clz(x):0;b>=0;b--){
   suffix=(2*suffix+((x>>b)&1))&(N-1);
   for(int z=suffix;z;z^=1<<(31-__builtin_clz(z))){
    if(!has(seen,z))first[z]=n;
    setbit(seen,z);
   }
 }
}

const int B=8192;
int cov[B+1][26],lead[26],edge[26],firstgap[26];
int main(){
 append(0,0);
 int cursor=1,expo=1,prev=0;
 for(int n=1;n<=3000000;n++){
  int x=nextfree(cursor);assert(x>0);
  bool change=x>M;
  if(change){
    for(int h=1;h<=min(M,B);h++){
      int z=h+M;
      int w=__builtin_popcount(z);
      if(w==2){
       int s=__builtin_ctz(z),k=31-__builtin_clz(z);
       assert(has(seen,z)==(edge[k-s-1]>=s+1));
      }
      if(!has(seen,z)){
        assert(has(used,h));
        cov[h][w]++;
      }
    }
    M=x;assert(M<N/2);
    if(M>=expo){
      cout<<"power "<<expo<<" n "<<n<<" consecutive by weight ";
      for(int w=1;w<=12;w++){
        int h=1;
        while(h<=B&&accumulate(cov[h],cov[h]+w+1,0)>0)h++;
        cout<<h-1<<" ";
      }cout<<endl;expo*=2;
    }
  }
  if(prev){
   int r=__builtin_ctz(prev), l=31-__builtin_clz(x), d=x-(1<<l);
   edge[r]=max(edge[r],l-(d?31-__builtin_clz(d):-1));
  }
  prev=x;
  append(x,n);age[x]=n;
  while(has(used,m))m++;
  cursor=change?m:x+1;
 }
 for(int x=1;x<=32;x++)cout<<"offset "<<x<<" "<<cov[x][1]<<" "<<cov[x][2]<<" "<<cov[x][3]<<endl;
}
