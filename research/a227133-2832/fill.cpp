#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=unsigned __int128;
constexpr U all=(U(1)<<98)-1;
int low(U x){return (uint64_t)x?__builtin_ctzll(x):64+__builtin_ctzll(x>>64);}
int pop(U x){return __builtin_popcountll(x)+__builtin_popcountll(x>>64);}
U bit(int p){return U(1)<<(p/2);}
struct Solver{
 vector<U> C;
 U solution;
 long long calls=0,cap;
 bool hit=false;
 bool search(U live,U undecided,int left){
  if(++calls>cap){hit=true;return false;}
  if(left<0)return false;
  U need=0,packed=0;
  int score[98]={},lb=0;
  U active[819];int k=0;
  for(U g:C)if(!(g&~live)){
   U b=g&undecided;
   if(!b)return false;
   if(!(b&(b-1)))need|=b;
   active[k++]=b;
  }
  if(!k){solution=live;return true;}
  if(need)return search(live^need,undecided^need,left-pop(need));
  int top=-1,choice=-1;
  for(int i=0;i<k;i++){
   U v=active[i];int n=pop(v);
   if(!(v&packed)){
    packed|=v;
    if(++lb>left)return false;
   }
   int delta=n==2?60:n==3?8:2;
   for(;v;v&=v-1){
    int p=low(v);
    if((score[p]+=delta)>top)top=score[p],choice=p;
   }
  }
  U a=U(1)<<choice;
  U eject=0;
  for(int i=0;i<k;i++)if(active[i]&a){
    U b=active[i]^a;
    if(!(b&(b-1)))eject|=b;
  }
  if(search(live^a,undecided^a,left-1))return true;
  return !hit&&search(live^eject,undecided^a^eject,left-pop(eject));
 }
 void make(const string &s){
  for(int odd:{1,0})for(int d=1;d<14;d++)if(d%2==odd)
  for(int y=0;y+d<14;y++)for(int x=0;x+d<14;x++){
    U b=0;bool ok=true;int p=14*y+x;
    for(int j:{p,p+d,p+14*d,p+15*d}){
     if((j/14+j%14)%2)b|=bit(j);
     else if(s[j]=='0')ok=false;
    }
    if(ok){assert(b);C.push_back(b);}
  }
 }
};
int main(int argc,char**argv){
 string s;int id=0;
 while(cin>>s){
  Solver a;a.cap=atoll(argv[1]);a.make(s);
  int target=atoi(argv[2]),c=count(s.begin(),s.end(),'1');
  bool yes=a.search(all,all,c+98-target);
  printf("%d %d %d %lld ",id++,c,yes?1:a.hit?-1:0,a.calls);
  if(yes){
    for(int j=0;j<196;j++)if((j/14+j%14)%2&&(bit(j)&a.solution))s[j]='1';
    printf("%s",s.c_str());
  }
  puts("");fflush(stdout);
 }
}
