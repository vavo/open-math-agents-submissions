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
int coverage[B+1],early[B+1],atRec[B+1],blocks[25];
int main(){
 append(0,0);
 int cursor=1,edge=1,record=0,expo=1,usedmax=0,late=1,covered=1;
 for(int n=1;n<=3000000;n++){
  int x=nextfree(cursor);assert(x>0);
  bool change=x>M;
  if(change){
    int g=x-M;
    for(int h=1;h<=min(M,B);h++){
      int z=h+M;
      if(!has(seen,z)){
        assert(has(used,h));assert(g<=2*h);coverage[h]++;
        if(age[h]<record)early[h]++;
        if(!has(seen,2*z)&&!has(seen,2*z+1))atRec[h]++;
      }
    }
    while(edge<=B&&coverage[edge])edge++;
    while(late<=B&&early[late])late++;
    M=x;record=n;assert(M<N/2);
    if(M>=expo){
      cout<<"power "<<expo<<" n "<<n<<" certified "<<edge-1<<" prior "<<late-1<<endl;expo*=2;
    }
  }
  append(x,n);age[x]=n;
  while(has(used,m))m++;
  cursor=change?m:x+1;
 }
 for(int x=1;x<=B;x++)if(x<=48||!coverage[x])cout<<"offset "<<x<<" "<<coverage[x]<<" "<<early[x]<<endl;
}
