#include <bits/stdc++.h>
using namespace std;
using I=uint64_t;
int main(){
 constexpr int N=12000000,M=5500000;
 vector<int> rad(M+1,1),pr;
 for(int i=2;i<=M;i++)if(rad[i]==1){
   pr.push_back(i);
   for(int j=i;j<=M;j+=i)rad[j]*=i;
 }
 unordered_set<I> used; used.reserve(N);
 map<I,int> low;
 unordered_map<I,int> start;
 vector<I> s(N+4,1),a(N+4,1);
 int head=0,debut[6]={},fresh=0;
 int prev=0,prevC=0,run=0,C=0,longest=0;
 int groups[4]={},window[4]={};
 map<int,int> gap;
 map<int,int> least;
 int lastsingle=0,maxdist=0,lastmix=0,examples=0;
 for(int i=3;i<3+N;i++){
   I u=s[i-1]*s[i-2],f=s[i-3],q=pr.at(head);
   assert(u<=q*q && q<=M && u<=UINT64_MAX/q);
   int &v=low[u]; if(!v)v=1;
   while(used.count(u*v))v++;
   int k=v;
   if(f>1 && u<1000000000){
     int &w=start[(u<<24)|f];k=max(w,k);
     while(used.count(u*k)||gcd(I(k),f)!=1)k++;
     w=k+1;
   }else while(used.count(u*k)||gcd(I(k),f)!=1)k++;
   assert(k<=q);
   a[i]=u*k;s[i]=rad[k]/gcd(I(rad[k]),u);
   assert(used.insert(a[i]).second);

   if(k==q){
     int type=(s[i-2]==2 && s[i-1]==1);
     if(type && prevC){
       int d=i-prev;gap[d]++;
       if(d==6){
         I F=s[i-3],t=a[i-3]/3;
         assert(a[prev]==2*s[prev] && a[prev+1]==s[prev] && a[prev+2]==3*s[prev]);
         assert(u==2 && a[i]==2*q && a[i-3]%3==0 && F%2 && F%3 && F==rad[t]/gcd(I(3),I(rad[t])));
         I h=F;int omega=0,small=0;
         for(int p:pr){
           if(I(p)*p>h)break;
           if(h%p==0){if(!small)small=p;h/=p;omega++;}
         }
         if(h>1){if(!small)small=h;omega++;}
         omega=min(omega,3);
         groups[omega]++;window[omega]++;
         if(omega==1){maxdist=max(maxdist,i-lastsingle);lastsingle=i;}
         if(omega>=2){
           least[small]++;lastmix=i;
           if(examples<6 && i>9000000){
             cout<<"mixed "<<i-2<<" F="<<F<<" small="<<small;
             for(int j=i-6;j<=i;j++)cout<<" "<<a[j];
             cout<<endl;examples++;
           }
         }
         run++; longest=max(longest,run);
       }else run=0;
     }else run=0;
     C+=type;prev=i;prevC=type;head++;
   }
   if((i-2)%1000000==0){
     cout<<i-2<<" Q="<<q<<" C="<<C<<" six";
     for(auto &v:window){cout<<" "<<v;v=0;}
     cout<<" maxchain="<<longest<<" maxgap="<<maxdist<<" last="<<lastsingle-2<<" mixed="<<lastmix-2<<endl;
   }
 }
 cout<<"C-C";for(auto [g,n]:gap)if(g<45)cout<<" "<<g<<":"<<n;
 cout<<endl<<"omega";for(auto n:groups)cout<<" "<<n;
 cout<<endl<<"min";for(auto [p,n]:least)if(p<=50)cout<<" "<<p<<":"<<n;cout<<endl;
}
