struct Result{long long reps=0,loops=0,open=0,growing=0,still=0;};
constexpr int scale=1024;
void run(V x,const vector<V>& z,int phase,int B,Result& r){
 int n=z[0][0],p=z.size();
 V base=z[phase];
 bool norm=false;
 for(int i=1;i<=9;i++)if(x[i]<base[i])norm=true;
 if(!norm)return;
 ++r.reps;
 x[0]=B;
 for(int i=0;i<=9;i++) x[i]+=scale*base[i];
 V y=x,ref=x;
 int pos=phase, checkpoint=phase,gain=0;
 for(int t=1;t<=512;t++){
  y=step(y);pos=(pos+1)%p;
  auto& next=z[pos];
  int mult=100000;
  for(int j=1;j<=9;j++)if(next[j])mult=min(mult,y[j]/next[j]);
  if(y[0]-mult*n>B)return;
  gain+=mult-scale;
  for(int j=0;j<=9;j++)y[j]+=(scale-mult)*next[j];
  if(pos==phase&&x==y){
   r.loops++;r.still+=gain==0;
   if(gain>0&& ++r.growing<=3){
    #pragma omp critical
    {printf("WIN %d %d %d ",n,t,gain);for(int a:x)printf("%d,",a);puts("");fflush(stdout);}
   }
   return;
  }
  if(pos==checkpoint&&y==ref)return;
  if((t&(t-1))==0){ref=y;checkpoint=pos;}
 }
 r.open++;
}
void rec(V& x,int j,int m,const vector<V>& z,int phase,int B,Result& r){
 if(j==9){x[j]=m;run(x,z,phase,B,r);return;}
 for(int k=0;k<=m;k++){x[j]=k;rec(x,j+1,m-k,z,phase,B,r);}
}
int main(){
 double start=omp_get_wtime();
 for(int n=3;n<=17;n+=2){
  vector<pair<int,int>> phases;
  for(int i=0;i<(int)cycles.size();i++)if(cycles[i][0][0]==n)
   for(int j=0;j<(int)cycles[i].size();j++)phases.push_back({i,j});
  int bound=n==3?19:n==5?16:n==7?14:n==9?13:n<=15?11:9;
  Result total;
  #pragma omp parallel num_threads(8)
  {
   Result r;
   #pragma omp for schedule(dynamic,1)
   for(int k=0;k<(int)phases.size();k++){
    auto [i,j]=phases[k]; V x={};
    for(int m=0;m<=bound;m++)rec(x,1,m,cycles[i],j,m,r);
   }
   #pragma omp critical
   {total.reps+=r.reps;total.loops+=r.loops;total.open+=r.open;total.growing+=r.growing;total.still+=r.still;}
  }
  printf("%d %d %zu %lld %lld %lld %lld %lld %.3f\n",n,bound,phases.size(),total.reps,total.loops,total.open,total.growing,total.still,omp_get_wtime()-start);fflush(stdout);
 }
}
