from pathlib import Path
t=Path('top.cpp').read_text().replace('using U=unsigned long long;', 'using U=unsigned long long;\nvector<U> pool[50];')
t=t.replace('int main(int argc,char**argv)','void build()').replace('atoi(argv[1])','31')
t=t.replace('printf("%d %llu\\n",cur+j,board', 'pool[cur+j].push_back(board')
t=t[:t.index('    counts[cur+j]')]+t[t.index('   }\n   return;'):]
f=Path('fill.cpp').read_text().split('int main(')[0].replace('U bit(int p){return U(1)<<(p/2);}','').replace(' void make(const string &s){',' void make(const string &s,int where){').replace('if((j/14+j%14)%2)b|=bit(j);','int k=j%2+2*(j/14%2);\n     if(k && k!=where)b|=U(1)<<(j/28*7+(j%14)/2+(k==1?0:49));')
Path('heavy.cpp').write_text(f+'\nnamespace dense{\n'+t+'}\n'+Path('heavy.inc').read_text())
