#include <algorithm>
#include <array>
#include <random>
#include <iostream>
#include <sstream>
#include <omp.h>
using namespace std;
using U=__uint128_t;
struct G{int a,b,f;};
using C=array<G,23>;
U applyG(U a,U b,int f){
 if(f==4)return a^b;
 return ((f&1)?~a:a)&((f&2)?~b:b);
}
int dist(U a){return __builtin_popcountll(a)+__builtin_popcountll(a>>64);}
struct S{
 mt19937 rand;
 int top,r,best=130;
 U x[23]{},t=0;
 C init{},sol{};
 long long tried=0;
 int pick(int m){return rand()%m;}
 string dump(){
  ostringstream o;
  for(int j=7;j<=top;j++)o<<sol[j].a<<","<<sol[j].b<<","<<sol[j].f<<" ";
  return o.str();
 }
 U eval(const C& c,int start=7){
  for(int j=start;j<=top;j++){
   auto [a,b,f]=c[j];x[j]=applyG(x[a],x[b],f);
  }
  return x[top];
 }
 int score(const C& c){
  int d=dist(eval(c)^t);return min(d,128-d);
 }
 C shorten(){
  C c=init;
  int drop=7+pick(top-6);
  int sub=pick(2)?c[drop].a:c[drop].b;
  auto map=[&](int u){return u<drop?u:u==drop?sub:u-1;};
  for(int j=drop;j<=top;j++){
   auto [a,b,f]=init[j+1];c[j]={map(a),map(b),f};
  }
  return c;
 }
 // Downstream cofactors permit exact one-gate resynthesis.
 int improve(C& c,int i,int cap){
  eval(c);
  x[i]=0;U u=eval(c,i+1)^t;
  x[i]=~U(0);U v=eval(c,i+1)^t;
  int d=cap,num=1;
  for(int b=1;b<i;b++)for(int a=0;a<b;a++)for(int f=0;f<=4;f++){
   U z=applyG(x[a],x[b],f);int h=dist(u^((u^v)&z));h=min(h,128-h);
   tried++;
   if(h<d){num=1;d=h;c[i]={a,b,f};}
   else if(h==d&&pick(++num)==0)c[i]={a,b,f};
  }
  return d;
 }
 void run(int id){
  rand.seed(73857+id);r=id%3;top=r==2?21:22;
  for(int j=0;j<128;j++){
   for(int b=0;b<7;b++)if((j>>b)&1)x[b]|=U(1)<<j;
   if(__builtin_popcount(j)%3==r)t|=U(1)<<j;
  }
  G pre[]={{0,1,4},{0,2,4},{2,7,4},{7,8,3},{3,4,4},{3,5,4},{4,6,4},{11,12,3},{12,13,4},{6,14,4},{14,15,3}};
  G last[]={{9,10,2+r},{10,16,4},{17,18,4},{17,19,1+2*r},{20,21,3}};
  G other[]={{9,16,4},{10,17,4},{10,18,3},{19,20,3}};
  copy(pre,pre+11,init.begin()+7);
  if(r==2)copy(other,other+4,init.begin()+18);
  else copy(last,last+5,init.begin()+18);
  if(score(init)!=0)abort();
  top--;
  double start=omp_get_wtime();
  while(omp_get_wtime()-start<165){
   C c=best<130&&pick(3)==0?sol:shorten();
   int d=score(c);
   for(int k=0;k<6000;k++){
    int j=7+pick(top-6);
    G old=c[j];int h;
    if(pick(id<3?15:70)==0)h=improve(c,j,d);
    else{
     if(pick(3)==0)c[j].f=pick(5);
     else if(pick(2))c[j].a=pick(j);
     else c[j].b=pick(j);
     h=score(c);tried++;
    }
    if(h<best){
     best=h;sol=c;
     if(best<=1){
      if(score(sol)!=best)abort();
      #pragma omp critical
      cout<<"near "<<r<<" "<<best<<" "<<tried<<" "<<dump()<<endl;
      if(best==0)return;
     }
    }
    if(h<=d||pick(65536)<65536*exp((d-h)/(0.19+(2.8-2.8*k/6000))))d=h;
    else c[j]=old;
   }
  }
  if(score(sol)!=best)abort();
  #pragma omp critical
  cout<<"end "<<r<<" "<<best<<" "<<tried<<" "<<dump()<<endl;
 }
};
int main(){
 #pragma omp parallel for num_threads(6)
 for(int j=0;j<6;j++){S s{};s.run(j);}
}
