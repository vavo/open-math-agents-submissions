from pathlib import Path
import sys
k=sys.argv[1]
s=Path('quotient.cpp').read_text().split('#ifndef LIB')[0].replace('#include "rows.txt"',Path('rows.txt').read_text())
tasks=[line.split() for line in open('representatives') if (line.split()[2]=='0')==(k=='5')]
s+=Path('extend'+k+'.cc').read_text().replace('TASKS',','.join('{'+','.join(t)+'}' for t in tasks))
Path('wide'+k+'.cpp').write_text(s)
