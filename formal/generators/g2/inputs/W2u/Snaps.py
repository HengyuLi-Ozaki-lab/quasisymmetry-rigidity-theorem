"""Untrusted normalized table proposals. Acceptance is by matchesU in Lean."""
from pathlib import Path
import sys,os,math,json,hashlib
from fractions import Fraction as Q
argv=sys.argv;sys.argv=argv[:1]
from GenJet import formula
sys.argv=argv
sys.path.insert(0,str(Path('../W2s').resolve()))
from CheckNormalized import normalized,readfile,packed,re,multiplier,z
from Check import names,report
assert __debug__
def out(file,s):
    f=Path(file)
    if '--write' in sys.argv and not f.exists():f.write_text(s)
    assert f.read_text()==s,file
    print(file,len(s),hashlib.sha256(f.read_bytes()).hexdigest())
class D:
 def __init__(self,b,d,s):self.b,self.d,self.s=b,d,s
 def __mul__(self,o):
    if isinstance(o,int):return self
    return D(self.b+o.b,self.d+o.d,self.s*o.s)
 __rmul__=__mul__
 def __pow__(self,n):return D(self.b*n,self.d*n,self.s**n)
 def __add__(self,o):
    if isinstance(o,int):return self
    d=max(self.d,o.d)
    return D(max(self.b+2*(d-self.d),o.b+2*(d-o.d)),d,math.lcm(self.s,o.s))
 __radd__=__sub__=__rsub__=__add__
 def __neg__(self):return self
 def __truediv__(self,o):return self*D(2,1,1)
def jet():
 v={f'v{j}':D(1,0,1) for j in range(20)}
 exec(formula,v)
 v['r']=D(3,1,2)
 exec('f=q+2*p**2'+formula.split('f=q+2*p**2')[1],v)
 r={k:D(1,0,1) for k in list(range(3,17))+[41]}
 r.update({i:D(0,0,1)for i in [0,2,42]})
 r.update({j:v[n] for j,n in zip([43,44,45,52,53,54,55],['p','f','h','u','v','j4','j5'])})
 return r
jets=jet()
def shape(raw,depth):
 c=D(0,0,1)
 for m in raw:
    l=(m[0]+10)//2;q=m[2]+3
    w=sum((k-41 if k<52 else k-51)*n for k,n in enumerate(m)if k>=42)
    v=D(depth+5-w+2*q,0,1)
    for k,n in enumerate(m):
        if n and k not in (0,2):v*=jets[k]**n
    c+=v
 return c
def literal(pol,shape):
 pairs=[]
 for m,c in pol.items():
    idx=[3,11,0,2,4,5,6,7,8,9,10,*range(12,26),1]
    assert len(m)==len(idx)
    d=shape.d
    ex={i:n for i,n in zip(idx,m)}
    ex[0]+=d;ex[2]+=d
    u=Q(c)*Q(2)**m[3]*shape.s
    assert u.denominator==1 and abs(u)<2**95,(u,shape.s)
    assert min(ex.values())>=0 and max(ex.values())<=shape.b
    pairs.append((sum(n<<(16*j) for j,n in ex.items()),int(u)))
 pairs.sort()
 out='.nil'
 for i in reversed(range(0,len(pairs),12)):
    block=pairs[i:i+12]
    z=sum((n+((v+2**95)<<992))<<(j*1088) for j,(n,v) in enumerate(block))
    out=f'(unpackU {len(block)} {hex(z)} '+out+')'
 print('snapshot',len(pairs),shape.b,d,shape.s)
 return f'⟨true,{shape.b},{d},{shape.s},'+out+'⟩'
hdr="""noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT.U2
set_option maxHeartbeats 1800000000
set_option maxRecDepth 260000
"""
end='\nend QSR.Integration.Ord.AxisField.Lower.PackT.U2\n'
if __name__=='__main__':
 src=readfile('../W1u/Rows0U.lean')
 code=readfile('../W2s/Tables2s.lean')
 body=''
 for i,(lab,tag,depth) in enumerate(zip(['dU0','dU1','h2s','f2s'],'RDHF',[4,5,5,9])):
    f=src if i<2 else code
    raw=packed(f,lab)
    dim=shape(raw,depth)
    _,d,den=map(int,re.search('def '+lab+r' : Data := ⟨true,(\d+),(\d+),(\d+),',f).groups())
    p=normalized(raw,depth,d,den)
    body+=f'noncomputable def row{tag} : Data := '+literal(p,dim)+'\n'
    out(f'Test{tag}2u.lean','import Guess2u\n'+hdr+f"""
theorem test{tag} : matchesU (squash (concrete {depth} {lab})) row{tag} = true := by
  decide +kernel
"""+end)
 out('Guess2u.lean','import Jets2u\nimport Flat2u\n'+hdr+body+end)

