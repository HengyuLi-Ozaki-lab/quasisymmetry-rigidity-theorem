from pathlib import Path
import sys
sys.path.insert(0,str(Path('../W2s').resolve()))
s0=Path('../W2s/Check.py').read_text().split('def main():')[0]
s0=s0.replace("q=-P*u+E*x","q=-P*u+x").replace("+E*dx","+dx").replace("2+E*y","2+y").replace("E*dy","dy").replace("E*ddy","ddy").replace("+sum(v.get(j,0) for j in ('X','Y','DX','DY','D2Y'))","")
exec(s0)
import json
import os
os.chdir('../W2s')
r,d,h,f=sources()
factors=json.loads(readfile('factors.json'))
out=report('rhs/72',evaluated(f,9)/72)
for label,raw,n in [('R',r,4),('D',d,5),('H',h,5)]:
 row=report('row '+label,evaluated(raw,n))
 mul=report('mult '+label,multiplier(factors[label]))
 out-=report('product '+label,row*mul)
report('residue',out)
os.chdir('../W2ai')
with open('residual.json','w') as fd:json.dump([names,[[m,str(c)] for m,c in out.items()]],fd)
