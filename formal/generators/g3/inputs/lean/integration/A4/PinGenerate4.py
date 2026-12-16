"""Emit, or compare, the real-input tables and five compact kernel checks."""
import json,sys,re,hashlib
from pathlib import Path
from math import comb
from itertools import product
from collections import defaultdict
p=json.load(open('../A3/PinInputs.json'))
raw=re.findall(r"raw(?:First|Second) : List ℤ := (.*)",open('../A3/PinRaw.lean').read())
assert __debug__ and sys.argv[1:] in [['--check'],['--write']]
def dense(rows):
 z=[]
 for a,b,c,n in rows:
    while len(z)<=c:z.append([])
    while len(z[c])<=b:z[c].append([])
    while len(z[c][b])<=a:z[c][b].append(0)
    assert z[c][b][a]==0
    z[c][b][a]=n
 return z
def emit(file,text):
 if sys.argv[1]=='--write': Path(file).write_text(text)
 else: assert Path(file).read_text()==text
 print(file,hashlib.sha256(text.encode()).hexdigest(),flush=True)
def dims(r):return [max(row[i] for row in r) for i in range(3)]
def write(v,r):return f"def {v} : P := "+str(dense(r))+"\n\n"
def lift(k,n):return [[k+i,0,0,(-1)**(n-i)*comb(n,i)] for i in range(n+1)]
def mul(s,t):
 d=defaultdict(int)
 for u,v in product(s,t):
   d[tuple(i+j for i,j in zip(u[:3],v[:3]))]+=u[3]*v[3]
 return [[*k,v] for k,v in d.items() if v]
def gen(k,final):
 left='A' if k in 'BCE' else 'R'
 u,v,d,m=json.load(open('PinBez'+k+'.json'))
 A,B=p[left],p[k]
 if final in 'RST':
    out=p[final]; name=final.lower()+'0'
 else:
    out=[[a,0,0,c] for a,c in enumerate(json.loads(raw[int(final)])) if c]
    name='[[QSR.Pin.raw'+['First','Second'][int(final)]+']]'
 q=lift(0,0)
 F={'B':q,'C':q,'E':q,'S':lift(33,10),'T':lift(45,14)}[k]
 G={'B':[[0,2,0,128]],'C':mul([[0,3,0,5120]],mul(lift(0,1),[[2,0,0,1],[1,1,0,6],[0,2,0,9]])),
    'E':[[0,2,0,-512]],'S':[[0,0,0,2592]],'T':[[0,0,0,-12960]]}[k]
 def norm(r):return sum(abs(t[-1]) for t in r)
 n=(norm(F)*(norm(A)*norm(u)+norm(B)*norm(v))+norm(G)*norm(out)).bit_length()
 W,V,_=[max(z+max(i+j,g+h),l+r)+4 for i,j,g,h,z,l,r in zip(*map(dims,[A,u,B,v,F,G,out]))]
 print(k,n,W,V,flush=True)
 s="import PinFixed\nnamespace QSR.PinCert\nset_option maxRecDepth 100000\nset_option maxHeartbeats 50000000\n\n"
 for a,r in zip('udfg',[u,v,F,G]):s+=write(a+k,r)
 s+=f'theorem check{k} : Checked {n} {W} {V} {left.lower()}0 {k.lower()}0 u{k} d{k} f{k} g{k} {name} := by\n  unfold Checked\n  decide +kernel\n\nend QSR.PinCert\n'
 emit('PinIdentity'+k+'.lean',s)
if __name__=='__main__':
 s='import PinPoly\nnamespace QSR.PinCert\n\n'
 for k in 'ABCERST':
    s+=write(k.lower()+'0',p[k])
 emit('PinFixed.lean',s+'end QSR.PinCert\n')
 for k,o in zip('BCEST','RST01'):gen(k,o)
