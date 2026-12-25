#include<bits/stdc++.h>
using namespace std;
using M=uint64_t;
struct Part {M inside;int a,b,c,rest;};
struct Job{
 int n,q,ord[3][15],v[3][15],mode;
 M links[12][12]={},pairmask[4096]={},nb[12][4096]={},hit=0;
 vector<Part> parts;
 long long nodes=0,lim;bool over=false;
 bool accept(int a,int b,int c){
  int set[]={a,b,c};
  for(int i=0;i<3;i++){
   int s[3]={},r[3]={};
   for(int k=0;k<n;k++){
    int x=ord[i][k];
    for(int j=0;j<3;j++)if(set[j]>>x&1){s[j]+=v[i][x];r[j]=max(r[j],v[i][x]);}
    if(mode||k==n-1)for(int j=0;j<3;j++)if(s[i]<s[j]-r[j])return false;
   }
  }
  return true;
 }
 void build(int i,int a,int b,int c){
  if(i==n){
   if(accept(a,b,c)||accept(b,c,a)||accept(c,a,b)||accept(c,b,a)||accept(b,a,c)||accept(a,c,b))
    parts.push_back({pairmask[a]|pairmask[b]|pairmask[c],a,b,c,(q-1)^(a|b|c)});
   return;
  }
  int t=1<<i;
  build(i+1,a|t,b,c);
  if(a)build(i+1,a,b|t,c);
  if(b)build(i+1,a,b,c|t);
  build(i+1,a,b,c);
 }
 bool solve(M e,M ban){
  if(++nodes>lim){over=true;return false;}
  M best=0; int bs=999;
  for(auto [inside,a,b,c,rest]:parts){
   if((inside&e)||__builtin_popcountll(inside&~ban)>=bs)continue;
   while(rest){
    int x=__builtin_ctz(rest);
    if(!(e&nb[x][a])||!(e&nb[x][b])||!(e&nb[x][c]))break;
    rest&=rest-1;
   }
   if(rest)continue;
   best=inside&~ban;
   if(!best)return false;
   bs=__builtin_popcountll(best);
   if(bs<=1)break;
  }
  if(!best){hit=e;return true;}
  while(best){
   M t=best&-best;
   if(solve(e|t,ban))return true;
   if(over)return false;
   ban|=t;best^=t;
  }
  return false;
 }
 void run(int N,int which,int prof){
  n=N;q=1<<n;mode=which;
  lim=2000000;
  mt19937 g(256789+prof);
  for(int i=0;i<3;i++){
    iota(ord[i],ord[i]+n,0);
    if(i&&prof)shuffle(ord[i],ord[i]+n,g);
    for(int x=0;x<n;x++)v[i][ord[i][x]]=mode?1:(prof%3==0?(1<<(n-1-x)):prof%3==1?(n-x):((n-x)*(n-x)));
  }
  int k=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++)links[i][j]=links[j][i]=M(1)<<k++;
  for(int a=1;a<q;a++){
   int b=a&(a-1),p=__builtin_ctz(a);
   for(int x=0;x<n;x++)nb[x][a]=nb[x][b]|links[x][p];
   pairmask[a]=pairmask[b]|nb[p][b];
  }
  build(0,0,0,0);
  sort(parts.begin(),parts.end(),[](auto &a,auto &b){return __builtin_popcountll(a.inside)<__builtin_popcountll(b.inside);});
  bool f=solve(0,0);
  stringstream s;s<<n<<" "<<mode<<" "<<prof<<" parts "<<parts.size()<<" nodes "<<nodes<<" "<<(f?"HIT":over?"LIMIT":"ALL")<<" "<<hit;
  if(f)for(int i=0;i<3;i++){s<<" /";for(int x=0;x<n;x++)s<<" "<<ord[i][x];}
#pragma omp critical
  cout<<s.str()<<endl;
 }
};
int main(){
 vector<tuple<int,int,int>> jobs;
 for(int n=4;n<=9;n++)for(int m:{1,0})for(int p=0;p<=(n<8?6:2);p++)jobs.emplace_back(n,m,p);
#pragma omp parallel for num_threads(6) schedule(dynamic)
 for(int i=0;i<jobs.size();i++){
  auto [n,m,p]=jobs[i];make_unique<Job>()->run(n,m,p);
 }
}
