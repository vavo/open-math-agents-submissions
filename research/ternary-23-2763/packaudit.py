from pathlib import Path
q=Path('audit.cc').read_text()
for a,b in [('ROWS','rows.txt'),('MAPS','maps.inc')]:q=q.replace(a,Path(b).read_text())
q=q.replace('REPS',','.join('{'+','.join(x.split())+'}' for x in open('representatives')))
Path('audit.cpp').write_text(q)
