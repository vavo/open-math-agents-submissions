from pathlib import Path
s=Path('parity.cpp').read_text().replace('long long nodes','U board=0;long long nodes')
s=s.replace('counts[cur+j]+=','while(b){printf("%d %llu\\n",cur+j,board | (U(first(b))<<(order[d]*7)));b&=b-1;}\n    counts[cur+j]+=').replace('go(d+1,cur+pop[m],n);','board |= U(m)<<(order[d]*7);go(d+1,cur+pop[m],n);board ^= U(m)<<(order[d]*7);')
Path('top.cpp').write_text(s[:s.index(' for(int t=a.cutoff')]+'}\n')
s=Path('fill.cpp').read_text().replace(' U solution;', ' U solution;vector<U> answers;').replace('if(!k){solution=live;return true;}','if(!k){answers.push_back(live);return false;}')
s=s[:s.index('  printf("%d %d %d')]+'''  assert(!a.hit);
  for(auto mask:a.answers){
    string t=s;
    for(int j=0;j<196;j++)if((j/14+j%14)%2&&(bit(j)&mask))t[j]='1';
    printf("%s\\n",t.c_str());
  }
 }
}
'''
Path('allfill.cpp').write_text(s)
exec(Path('join.py').read_text())
s=Path('heavy.cpp').read_text().replace('#include <omp.h>\n','').replace('&B=dense::pool[31]','&B=dense::pool[32]').replace('14216','64').replace('search(all,all,48)','search(all,all,49)')
Path('maximal.cpp').write_text(s)
