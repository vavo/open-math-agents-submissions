from pathlib import Path
rd=lambda s:Path(s).read_text()
q=rd('quotient.cpp').split('#ifndef LIB')[0].replace('#include "rows.txt"',rd('rows.txt'))
s=rd('extensions.cpp').split('#include "quotient.cpp"')[1]
t=rd('extend5.cc')
extra=rd('search6.cc').replace('#include "checks"',t[t.index('bool pairpass'):t.index('void work')])
s=s.replace('int main()',extra+'\nint main()').replace('for(id=1;id<=3;id++)','for(id=0;id<=3;id++)').replace('dista[x]>=10','dista[x]>=9').replace('map<int,int> index;','vector<int> index(N,-1);')
s=s[:s.index('  for(int j=0;j<v.size()')]+s[s.index('  UF one'):]
s=s.replace('one.join(f.size(),img);','assert(img>=0);one.join(f.size(),img);')
s=s[:s.index('  fprintf(stderr')]+'''  vector<int> holes,seeds;
  for(int i=0;i<v.size();i++){
   int x=v[i],y=v[one.root(i)];
   rootIndex[x]=rootIndex[inv[x]]=y;
   holes.push_back(x);holes.push_back(inv[x]);
   if(x==y)seeds.push_back(x);
  }
  search(holes,seeds);
 }
}
'''
Path('wide6.cpp').write_text(q+s)
