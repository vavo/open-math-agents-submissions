#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using V=vector<int>;
constexpr int B=2048;
int n,N,refg[170],g[170],target,tot[90],acc[90],best[90];
int point(int i){return (2*(i/n)-n+1)*B+2*(i%n)-n+1;}
int norm2(int h){int x=(h+1024*B+1024)/B-1024,y=h-B*x;return x*x+y*y;}
int score(int *a){
 int s=0;
 for(int i=0;i<N;i++)for(int j=0;j<i;j++)s+=gcd(a[i],a[j])*norm2(point(i)-point(j))/4;
 return s;
}
struct Term{int d,shift;V delta;V skip;V bound;Term *prev=nullptr;};
bool used[170];
struct Group{int label=0;V cells;vector<V> modes;vector<Term> terms;};
vector<Group> groups;
long long depths[175];long long nodes,limit;
int radius=0,mode=0;
void search(int k,int slack){
 if(slack<=0||++nodes>limit)return;
 if(k==groups.size()){
   int val=score(g);assert(val>target);
   cout<<"FOUND "<<n<<" "<<val;
   for(int i=0;i<N;i++)cout<<" "<<g[i];
   cout<<endl;exit(0);
 }
 depths[k]++; auto &G=groups[k];
 for(int i=0;i<G.modes.size();i++){

   int cell=G.label?G.modes[i][0]:0;
   if(G.label && used[cell])continue;
   int rem=slack;
   for(auto &t:G.terms){
     int z=acc[t.d],y=z+t.delta[i];
     rem-=t.bound[t.shift+y]-(t.prev?t.prev->bound[t.prev->shift+z]:0);
     if(rem<=0){i=t.skip[i]-1;break;}
   }
   if(rem<=0)continue;
   for(auto &t:G.terms)acc[t.d]+=t.delta[i];
   if(G.label){g[cell]=G.label;used[cell]=true;}else{int j=0;for(int u:G.cells)g[u]=G.modes[i][j++];}
   search(k+1,rem);if(G.label)used[cell]=false;
   for(auto &t:G.terms)acc[t.d]-=t.delta[i];
   if(nodes>limit)return;
 }
}
int main(int argc,char **argv){
 limit=atoll(argv[1]);mode=atoi(argv[2]);
 while(cin>>n){
 N=n*n;groups.clear();nodes=0;
 for(int i=0;i<N;i++)cin>>refg[i];
 target=score(refg);int slack=0;
 for(int d=2;d<=N/2;d++){
   int v=0;tot[d]=best[d]=acc[d]=0;
   for(int i=1;i<d;i++)tot[d]+=gcd(i,d)==1;
   for(int i=0;i<N;i++)if(refg[i]%d==0)v+=point(i);
   slack+=tot[d]*norm2(v);
 }
 for(int i=0;i<=(n-1)/2;i++)for(int j=i;j<=(n-1)/2;j++){
   set<int> S;
   for(int x:{i,n-1-i})for(int y:{j,n-1-j}){S.insert(x*n+y);S.insert(y*n+x);}
   V ring;
   for(int v=0;v<N;v++)if(norm2(point(v))==norm2(point(*S.begin())))ring.push_back(v);
   if(ring.size()>S.size()){
     for(int v:S){
       Group P;P.label=refg[v];P.cells={v};for(int h:ring)P.modes.push_back({h});
       for(int d=N/2;d>=2;d--)if(P.label%d==0){
         Term t;t.d=d;for(int h:ring)t.delta.push_back(point(h));P.terms.push_back(std::move(t));
       }
       groups.push_back(std::move(P));
     }
     continue;
   }
   Group G;G.cells=V(S.begin(),S.end());set<V> choices;
   for(int t=0;t<8;t++){
     V v;
     for(int p:G.cells){
       int x=p/n,y=p%n;if(t&1)swap(x,y);if(t&2)x=n-1-x;if(t&4)y=n-1-y;
       v.push_back(refg[x*n+y]);
     }
     choices.insert(v);
   }
   if(mode==1 || (mode==2 && G.cells.size()<=4)){
     V v=*choices.begin();sort(v.begin(),v.end());
     do{choices.insert(v);}while(next_permutation(v.begin(),v.end()));
   }
   for(auto &v:choices)G.modes.push_back(v);
   for(int d=N/2;d>=2;d--){
     Term t;t.d=d;
     for(auto &v:G.modes){
       int m=0;for(int h=0;h<v.size();h++)if(v[h]%d==0)m+=point(G.cells[h]);
       t.delta.push_back(m);
     }
     if(*max_element(t.delta.begin(),t.delta.end()))G.terms.push_back(std::move(t));
   }
   groups.push_back(std::move(G));
 }
 for(int i=0;i<groups.size();i++){
   int cnt[90]={};double hi=-1;int idx=i;
   for(int j=i;j<groups.size();j++)for(auto &t:groups[j].terms)cnt[t.d]++;
   for(int j=i;j<groups.size();j++){
     double s=0;for(auto &t:groups[j].terms){double c=cnt[t.d];s+=tot[t.d]*norm2(t.delta[0])/(c*c*c*c);}
     if(groups[j].label)s*=8;else if(groups[j].cells.size()<=4)s*=64; if(s>hi){idx=j;hi=s;}
   }
   if(argc>=4){
      static V pick; if(i==0)for(int j=3;j<argc;j++)pick.push_back(atoi(argv[j]));
      if(i<int(pick.size())){
        idx=i;while(idx<groups.size() && groups[idx].cells[0]!=pick[i])idx++;
        assert(idx<groups.size());
      }
   }
   swap(groups[idx],groups[i]);
 }
 radius=(n-1)*(N/2)*(B+1);
 for(int d=2;d<=N/2;d++){
   vector<Term*> chain;vector<set<int>> sums(1,set<int>{0});
   for(auto &G:groups)for(auto &t:G.terms)if(t.d==d){
     if(!chain.empty())t.prev=chain.back();
     chain.push_back(&t);
     set<int> R(t.delta.begin(),t.delta.end()),a;
     for(int x:sums.back())for(int y:R)a.insert(x+y);
     sums.push_back(std::move(a));
   }
   int root=1<<30;for(int x:sums.back())root=min(root,norm2(x)*tot[d]);
   slack-=root;
   for(int j=int(chain.size())-1;j>=0;j--){
     auto &t=*chain[j];t.shift=*sums[j+1].rbegin();t.bound.resize(2*t.shift+1);
     if(j+1==chain.size()){
       for(int x:sums[j+1])t.bound[t.shift+x]=norm2(x)*tot[d]-root;
     }else{
       auto &r=*chain[j+1];set<int> R(r.delta.begin(),r.delta.end());
       for(int x:sums[j+1]){
         int b=1<<30;for(int y:R)b=min(b,r.bound[r.shift+x+y]);
         t.bound[t.shift+x]=b;
       }
     }
   }
 }
 for(auto &G:groups){
   V idx;
   for(int i=0;i<G.modes.size();i++)if(G.label || &G!=&groups[0] || G.modes[i][0]==G.modes[0][0])idx.push_back(i);
   auto strength=[](const Term &e){return tot[e.d]*(e.prev?4:1);};
   stable_sort(G.terms.begin(),G.terms.end(),[&](auto &a,auto &b){return strength(a)>strength(b);});
   sort(idx.begin(),idx.end(),[&](int a,int b){
     for(auto &t:G.terms)if(t.delta[a]!=t.delta[b])return t.delta[a]<t.delta[b];
     return false;
   });
   if(!G.label)idx.erase(unique(idx.begin(),idx.end(),[&](int a,int b){
     for(auto &t:G.terms)if(t.delta[a]!=t.delta[b])return false;
     return true;
   }),idx.end());
   vector<V> keep;for(int i:idx)keep.push_back(G.modes[i]);G.modes.swap(keep);
   V jump(idx.size(),int(idx.size()));
   for(auto &e:G.terms){
     V vals;for(int i:idx)vals.push_back(e.delta[i]);e.delta.swap(vals);
     for(int i=int(idx.size())-2;i>=0;i--)jump[i]=min(jump[i],e.delta[i]==e.delta[i+1]?jump[i+1]:i+1);
     e.skip=jump;
   }
 }
 Term *last[90]={};
 for(auto &G:groups)for(auto &t:G.terms){t.prev=last[t.d];last[t.d]=&t;}
 fill_n(depths,175,0);search(0,slack);for(int t=0;t<groups.size();t++){auto &q=groups[t];cout<<q.cells[0]<<"-"<<q.modes.size()<<":"<<depths[t]<<" ";}cout<<endl;
 cout<<n<<" "<<slack<<" "<<nodes<<" "<<(nodes>limit?"open":"exact")<<endl;
 }
}
