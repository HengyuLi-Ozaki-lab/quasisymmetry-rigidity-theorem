"""Create the unshifted fourth derivative tensor and its Lean equality checks.

A=degree-three derivative numerator, D=a²k¹².  RewriteW0q.rate takes the
derivative of A/D in Lean.  Its rational representation before cancellation
uses D twice, hence denominator (ka)^24.  Every literal is accepted only by
a kernel computation of matchesU against the derived code.
"""
from raw import *
from lift import pre,end,emit
from functools import lru_cache
import sys
sys.setrecursionlimit(500000)
pre=pre.replace('ShearGd','ShearGm').replace(' ShearGc','')
end=end.replace('ShearGd','ShearGm')
@lru_cache(None)
def rawjets():
 t3=full(R3)
 t4=Du(t3)
 return t3,t4
def R4():return rawjets()[1]
def asdict(expr,cn,ca):
 D={}
 for t0 in expr.as_ordered_terms():
  m=t0.as_powers_dict()
  v=tuple(int(m.get(z,0))+cn*(i==0)+ca*(i==2) for i,z in enumerate(names))
  c0=t0.as_coeff_Mul()[0]
  assert min(v)>=0 and int(c0)==c0 and c0!=0 and v not in D
  D[v]=int(c0)
 return D
def fold(xs):
 if len(xs)==1:return xs[0]
 m=len(xs)//2
 return f'(.add {fold(xs[:m])} {fold(xs[m:])})'
def build(items):
 occupied=[j for j in range(62) if any(k[j] for k,c in items)]
 if not occupied:
  assert len(items)==1
  v0=items[0][1]
  return f'(.lit {v0})' if v0>0 else f'(.neg (.lit {-v0}))'
 j=max(occupied)
 pairs={}
 for k0,v0 in items:
  pairs.setdefault(k0[j],[]).append((k0[:j]+(0,)+k0[j+1:],v0))
 out=[]
 for p0,part in sorted(pairs.items()):
  body=build(part)
  if p0:
   factor=f'(.atom {j})' if p0==1 else f'(.pow (.atom {j}) {p0})'
   body=factor if body=='(.lit 1)' else f'(.mul {factor} {body})'
  out.append(body)
 return fold(out)
def literal(d0,b0):
 pairs=sorted((sum(n<<(16*j) for j,n in enumerate(k0)),v) for k0,v in d0.items())
 t0='.nil'
 for h0 in reversed(range(0,len(pairs),12)):
  b1=pairs[h0:h0+12]
  z0=0
  for j,c0 in reversed(b1):
   assert 0<=j<2**992 and -2**95<=c0<2**95
   z0=(z0<<1088)+j+((c0+2**95)<<992)
  t0=f'(unpackU {len(b1)} {hex(z0)} '+t0+')'
 return f'⟨true,{b0},24,1,'+t0+'⟩'
def write():
 t3,t4=rawjets()
 d3=asdict(t3,12,2);d4=asdict(t4,24,24)
 b3=max(map(sum,d3))
 b4=b3+63
 print('R3 terms,deg',len(d3),b3,'R4 terms,bound',len(d4),b4,flush=True)
 header='import RowsZ\nimport CorrectW0q\n'
 expr=build(list(d3.items()))
 a3=header+pre+f'''
noncomputable def R3Gm : Term55 :=
  .div {expr} (.mul (.pow (.atom 2) 2) (.pow (.atom 0) 12))

theorem R3Gm_test : zeroCheck ((runCode R3Gm).plus (cacheV 1).neg)=true := by decide +kernel

theorem R3Gm_zero (r : Remaining) (rows : FieldRows h r) :
    readW0q h r R3Gm=0 := by
  have w := (runCode_spec h r R3Gm).plus (cached r rows 1).neg
  rw [neg_zero,add_zero] at w
  exact zero_spec w (basis_ne h r) R3Gm_test

def nextGm := runCode (RewriteW0q.rate R3Gm)
theorem degreeGm : nextGm.ok && nextGm.d==24 && nextGm.s==1 && nextGm.b=={b4} := by decide +kernel
'''
 emit('R3Gm',a3+end)
 a4=header+pre+f'''
def R4Gm : PackT.Data := {literal(d4,b4)}
'''
 emit('TableGm',a4+end)
 result='import TableGm\nimport R3Gm\n'+pre+'''
theorem R4Gm_test : matchesU nextGm R4Gm=true := by decide +kernel

theorem R4Gm_correct (r : Remaining) (rows : FieldRows h r) :
    Correct (symbolW0q h r) 0 R4Gm := by
  have v := runCode_spec h r (RewriteW0q.rate R3Gm)
  rw [RewriteW0q.rate_spec,R3Gm_zero r rows,map_zero] at v
  rw [←matchesU_spec _ _ R4Gm_test]
  exact v
'''
 emit('R4Gm',result+end)
if __name__=='__main__':write()
