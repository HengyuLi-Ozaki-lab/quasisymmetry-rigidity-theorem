"""Generate a balanced kernel term from the proposed rational multipliers."""
from pathlib import Path
from fractions import Fraction
import json,sys
from collections import defaultdict
here=Path(__file__).resolve().parent
d=json.loads((here.parents[2]/'experiments/review13/lean_review/fused.json').read_text())
names=d['variables']
slots=dict(k=0,w=41,a=2,b=3,lam=4,K=5,C2=29,n2=16)
for i in range(10):slots['L'+str(i)]=42+i;slots['T'+str(i)]=52+i
for j,s,n in [(6,'p2',3),(9,'m2',3),(12,'f3',4),(30,'m3',4),(36,'f4',5)]:
    for i in range(n):slots[s+'_'+str(i)]=j+i
def wt(t):
    return sum(m*(1 if s=='k' else int(s[1:])+1 if s.startswith('L') else max(int(s[1:])-2,0) if s.startswith('T') else 0) for s,m in ((names[i],m) for i,m in t[1:]))
def balanced(op,terms):
    n=len(terms)
    if n==1:return terms[0]
    return '('+op+' '+balanced(op,terms[:n//2])+' '+balanced(op,terms[n//2:])+')'
def term(t):
    u=288*Fraction(t[0])
    assert u.denominator==1 and u
    items=['(.lit '+str(abs(u))+')']
    for i,j in t[1:]:
        v='(.atom '+str(slots[names[i]])+')'
        if abs(j)!=1:v='(.pow '+v+' '+str(abs(j))+')'
        if j<0:v='(.inv '+v+')'
        items.append(v)
    a=balanced('.mul',items)
    return a if u>0 else '(.neg '+a+')'
def poly(ts):return balanced('.add',[term(t) for t in ts])
hdr="""noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
"""
foot='end QSR.Integration.Ord.AxisField.Lower.PackT\n'
def write(name,source):
    path=(here/'pending/KernelT1.lean.in') if name=='KernelT1' else (here/(name+'.lean'))
    if '--write' in sys.argv:path.write_text(source)
    assert path.read_text()==source
def main():
    out='import CutT1\nimport NodesW0q\n'+hdr
    codes=[];plans=[]
    for j,(name,rows) in enumerate(d['multipliers'].items()):
        code=name.replace('X3_','X').replace('Y3_','Y').replace('_','')
        codes.append('out'+code+'W0q')
        groups=defaultdict(list)
        for t in rows:groups[wt(t)].append(t)
        leaves=[]
        for k,(price,ts) in enumerate(sorted(groups.items())):
            v=f'mulT1_{j}_{k}'
            out+='noncomputable def '+v+' : Term55 := '+poly(ts)+'\n'
            leaves.append('(.leaf '+str(j)+' '+v+')')
        out+=f'noncomputable def planT1_{j} : Plan := '+balanced('.join',leaves)+'\n'
        plans.append('planT1_'+str(j))
    out+='noncomputable def equationsT1 (i : ℕ) : Term55 :=\n  '+''.join('if i='+str(j)+' then '+t+' else\n  ' for j,t in enumerate(codes))+'.lit 0\n'
    out+='noncomputable def totalT1 : Plan := '+balanced('.join',plans)+'\n'
    out+='noncomputable def rhsT1 : Term55 := '+poly(d['head'])+'\n'
    write('PlanT1',out+foot)
    write('KernelT1','import PlanT1\n'+hdr+"""
theorem cut_checkedT1 : inspectPlan equationsT1 totalT1 rhsT1 = true := by
  decide +kernel

"""+foot)
if __name__=='__main__':main()
