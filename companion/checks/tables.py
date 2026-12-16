"""Export the reflected rows in a plain format for independent readers."""
import ast,csv,sys
from pathlib import Path
paper=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(paper.parent/'formal'))
import check_sparse as cert
cert.SOURCE=paper.parent/'formal/clean/src'
if not __debug__: raise RuntimeError('Run without -O')
out=paper/'tmp/export'
out.mkdir(exist_ok=True,parents=True)
rows=cert.read('TerminalUa.lean')
for i in '01':
    t=cert.read('Check'+i+'Ua.lean')
    data=[]
    for j in 'ABCD':
        key=i+j
        src=cert.prefix(cert.definition(t,'src'+key+' : Term55'))
        multiplier=cert.prefix(cert.definition(t,'mult'+key+' : Term55'))
        eq=cert.definition(rows,'row'+key+' (H Y J : F) : F')
        assert cert.infix(ast.parse(eq.replace('^','**'),mode='eval').body)==src
        for label,pol in [(j,src),('M'+j,multiplier)]:
            for powers,value in sorted(pol.items()): data.append((label,*powers,value))
    data.append(('n',0,0,0,int(cert.definition(t,'rhs'+i+' : ℕ'))))
    with (out/f'label{i}.csv').open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(('polynomial','H','Y','J','coefficient'))
        w.writerows(data)
    print('PASS label',i,len(data),'terms including the integer')
    with (out/f'rows{i}.csv').open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(('polynomial','H','Y','J','coefficient'))
        small=[row for row in data if row[0] in ('A','B','C','D')]
        assert len(small)==208
        w.writerows(small)
    print('PASS compact input',i,len(small),'terms')

for f in out.glob('*.csv'):
    assert f.read_bytes()==(paper/'tables'/f.name).read_bytes(),f.name
    print('PASS',f.name)
