from pathlib import Path
import sys
p=int(sys.argv[1])
s=Path('rays.cpp').read_text().replace('P=65521','P='+str(p)).replace('s<=5','s<=1').replace('a<=14','a<=1')
for i,k in [('b',22),('p',28),('q',28),('c',40)]:s=s.replace(i+'=-'+str(k)+';'+i+'<='+str(k),i+'=0;'+i+'<P')
Path('finite.cpp').write_text(s)
