#include <array>
#include <cstdio>
#include <cstdlib>
using namespace std;
using Bits=unsigned __int128;
using U=unsigned long long;
Bits comp[8][128],ge[8];
int pop[128];
int high(Bits v){return v>>64?127-__builtin_clzll(v>>64):63-__builtin_clzll(v);}
int first(Bits v){return U(v)?__builtin_ctzll(U(v)):64+__builtin_ctzll(v>>64);}
int highsize(Bits v){
 if(!v)return -100;
 int l=0,r=8;
 while(r-l>1){int t=(l+r)/2;if(v&ge[t])l=t;else r=t;}
 return l;
}
constexpr int order[]={3,2,4,1,5,0,6};
struct Scan{
 long long nodes=0,counts[50]={};
 int cutoff;
 using State=array<Bits,7>;
 void go(int d,int cur,const State &s){
  nodes++;
  int t=cur;
  for(int k=d+1;k<7;k++)t+=highsize(s[k]);
  if(t+7<cutoff)return;
  Bits poss=s[d]&ge[max(0,cutoff-t)];
  if(d==6){
   for(int j=max(0,cutoff-t);j<=7;j++){
    Bits b=poss&ge[j];
    if(!b)break;
    if(j<7)b&=~ge[j+1];
    counts[cur+j]+=__builtin_popcountll(b)+__builtin_popcountll(b>>64);
   }
   return;
  }
  while(poss){
   int m=first(poss);poss&=poss-1;
   State n;
   for(int j=d+1;j<7;j++)n[j]=s[j]&comp[abs(order[j]-order[d])][m];
   go(d+1,cur+pop[m],n);
  }
 }
};
int main(int argc,char**argv){
 for(int m=0;m<128;m++){
  pop[m]=__builtin_popcount(m);
  for(int j=0;j<=pop[m];j++)ge[j]|=Bits(1)<<m;
  for(int d=1;d<=6;d++)for(int n=0;n<128;n++){
   int u=m&n;
   if(!(u&(u>>d)))comp[d][m]|=Bits(1)<<n;
  }
 }
 Scan a;a.cutoff=atoi(argv[1]);
 Scan::State s;s.fill(~Bits(0));a.go(0,0,s);
 for(int t=a.cutoff;t<=49;t++)if(a.counts[t])printf("%d %lld\n",t,a.counts[t]);
 printf("nodes %lld\n",a.nodes);
}
