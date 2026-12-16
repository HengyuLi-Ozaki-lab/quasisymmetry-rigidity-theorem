"""A candidate for PackT.matchesU. The actual comparison is a Lean proof."""
from Check import sources
from pathlib import Path
from fractions import Fraction
import sys,hashlib
def pack(poly,b,d,s):
    records=[]
    for m,c in poly.items():
        inds=[e+(d if i in (0,2) else 0) for i,e in enumerate(m)]
        assert len(inds)==62 and all(0<=i<=b for i in inds)
        key=sum(n<<(16*i) for i,n in enumerate(inds))
        u=c*s
        assert int(u)==u and -(2**95)<u<2**95
        records.append((key,int(u)))
    records.sort()
    text='.nil'
    for i in reversed(range(0,len(records),12)):
        batch=records[i:i+12]
        n=sum((v+((c+2**95)<<992))<<(1088*j) for j,(v,c) in enumerate(batch))
        text=f'(unpackU {len(batch)} {hex(n)} '+text+')'
    return f'⟨true,{b},{d},{s},'+text+'⟩'
r,d,h,f=sources()
def emit(path,src):
    p=Path(path)
    if '--write' in sys.argv:p.write_text(src)
    assert src==p.read_text()
    print(hashlib.sha256(p.read_bytes()).hexdigest(),p)
emit('Tables2s.lean','''import Final2r
import RowsZ

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 200000000
set_option maxRecDepth 200000

noncomputable def h2s : Data := '''+pack(h,108,34,18432)+'''
noncomputable def f2s : Data := '''+pack(f,19,3,1)+'''

end QSR.Integration.Ord.AxisField.Lower.PackT
''')
