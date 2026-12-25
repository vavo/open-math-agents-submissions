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
 vector<int> power;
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
   if(i<=16)cout<<a[i]<<' ';
   if(i==16)cout<<endl;
   if(k==q){
     head++;debut[u==1?0:u==2?(s[i-1]==2?5:1):s[i-1]==1?2:s[i-2]==1?3:4]++;
   }
   if(u==1)fresh++;
   I r=u*s[i];
   if(r>1 && r<=M && rad[r]==r && binary_search(pr.begin(),pr.end(),r) && k>1 && k!=q){
     power.push_back(i);
     if(r<=13 || r==17)cout<<"pow "<<i-2<<" "<<q<<" "<<a[i]<<" "<<r<<" "<<u<<" "<<f<<" "<<s[i]<<endl;
   }
   if((i-2)%1000000==0 || (i-2)==100000 || (i-2)==10000){
     int c[3]={};
     for(auto j:power)c[s[j]>1?0:s[j-1]>1?1:2]++;
     cout<<"tot "<<i-2<<" "<<q<<" free "<<fresh<<" debuts ";
     for(auto e:debut)cout<<e<<" ";
     cout<<"powers ";for(int e:c)cout<<e<<" ";
     cout<<"low "<<low[1]<<" "<<low[2]<<" "<<low[3]<<" "<<low[6]<<endl;
   }
 }
 int cnt=0;
 for(int j=N-2;j>=8 && cnt<30;j--) if(s[j]>1 && binary_search(pr.begin(),pr.end(),s[j]) && s[j]>=3900000 && s[j-2]==2 && s[j-1]==1){
    cout<<"C "<<j-2;
    for(int t=j-6;t<=j+4&&t<=N+2;t++)cout<<" "<<a[t]<<"/"<<s[t];
    cout<<endl;
    cnt++;
 }
 for(auto j:power)if(j+3<N+3 && (s[j-2]>1 || (s[j]==1 && s[j-1]<=5))){
   cout<<"end "<<j-2;
   for(int t=j-3;t<=j+3;t++)cout<<" "<<a[t]<<"/"<<s[t];
   cout<<"\n";
 }
}
