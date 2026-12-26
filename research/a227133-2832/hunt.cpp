// Seed by Peter Karpov (OEIS A227133), transcribed by rpinho/solved-one.
// https://github.com/rpinho/solved-one/blob/main/problems/oeis-a227133-n14/best/certificate.json
// Pattern data CC BY-SA 4.0, row major.
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cstdio>
#include <random>
#include <string>
#include <vector>
#include <omp.h>
using namespace std;
const string seed="0101011011111010111101101001010001110011011100100100011101010011110001111001010100111010100011111001111100010101110010101000111000111100111011100010011011101100110101101001011011110101111101101010";
constexpr int N=196,Q=819;
array<int,4> corner[Q];
vector<int> adj[N];
atomic<bool> found{false};
struct Walk {
 mt19937 rnd;
 int have[N]={},cost[N]={},ban[N]={},miss[Q]={},ix[Q]={},where[Q],bad[Q],weight[Q],n=0;
 void add(int e){where[e]=n;bad[n++]=e;}
 void del(int e){int v=bad[--n];bad[where[e]]=v;where[v]=where[e];}
 void flip(int p){
  have[p]^=1;
  for(int e:adj[p]){
   int &a=miss[e],&m=ix[e];
   if(!a)del(e);
   if(a==1)cost[m]-=weight[e];
   a+=have[p]?-1:1;m^=p;
   if(a==1)cost[m]+=weight[e];
   if(!a)add(e);
  }
 }
 string str(){string s;for(int u:have)s+=char(48+u);return s;}
 void solve(int lane,double end){
  rnd.seed(8967721+lane);
  fill(miss,miss+Q,4);fill(weight,weight+Q,1);
  for(int e=0;e<Q;e++)for(int p:corner[e])ix[e]^=p;
  for(int p=0;p<N;p++)if(seed[p]=='1')flip(p);
  assert(!n && count(have,have+N,1)==112);
  int a=0;while(have[a])++a;flip(a);
  int best=999,last=0,near=0;
  string keep=str();
  for(int i=1;;++i){
   if(!(i%32768) && (found||omp_get_wtime()>=end)){
    printf("END %d %d %d %d\n",lane,i,best,near);fflush(stdout);break;
   }
   if(n<best || (n==best && rnd()%256==0)){
    best=n;keep=str();last=i;
    if(best<=1 && near<32){
      printf("S %d %d %d %s\n",lane,i,n,keep.c_str());fflush(stdout);
    }
    if(!n){found=true;break;}
   }
   near+=n==1;
   if(i-last>300000 || (i==1 && lane>0)){
    last=i;
    if(lane%3==0) for(int j=0;j<N;j++)if(have[j]!=keep[j]-48)flip(j);
    int k=lane%3==1?48:5+rnd()%23;
    for(int j=0;j<k;j++){
     int p=rnd()%N,q=rnd()%N;
     while(!have[p])p=rnd()%N;
     while(have[q])q=rnd()%N;
     flip(p);flip(q);
    }
    if(!n)continue;
   }
   int e=bad[rnd()%n];
   int p=corner[e][rnd()%4];
   if(lane%3 && rnd()%4){
    int mx=-1;
    for(int u:corner[e]){
     int v=rnd()%16;
     for(int f:adj[u])if(!miss[f])v+=weight[f]*16;
     if(v>mx){mx=v;p=u;}
    }
   }
   if(lane%2==0 && rnd()%4==0)++weight[e];
   flip(p);ban[p]=i+1+rnd()%(4+lane*2);
   int q=-1,low=1000000000,ties=0;
   for(int u=0;u<N;u++)if(!have[u] && i>=ban[u]){
     int v=cost[u];
     if(v<low){low=v;ties=0;}
     if(v==low && rnd()%++ties==0)q=u;
   }
   if(rnd()%1000<8 || q<0){do q=rnd()%N;while(have[q]);}
   flip(q);
  }
 }
};
int main(){
 int m=0;
 for(int d=1;d<14;d++)for(int i=0;i<14-d;i++)for(int j=0;j<14-d;j++){
   int t=i*14+j;corner[m]={t,t+d,t+14*d,t+15*d};
   for(int p:corner[m])adj[p].push_back(m);
   m++;
 }
 assert(m==Q && seed.size()==N);
 double end=omp_get_wtime()+175;
 #pragma omp parallel for num_threads(6)
 for(int i=0;i<6;i++){Walk w;w.solve(i,end);}
}
