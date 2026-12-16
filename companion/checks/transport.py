"""Compare the two scaled sets of profile equations with the published definitions.
This optional check needs the original project tree. No files there are changed.
"""
from pathlib import Path
import csv,re
import sympy as sp

if not __debug__:raise RuntimeError('enable assertions')
root=Path(__file__).resolve().parents[1]
definitions=(root.parent/'formal/clean/src/DefsTP.lean').read_text()
a,b,l,K0,r,m0,m2,f2,t,n=sp.symbols('a b l K0 r m0 m2 f2 t n')
def original(kind,i):
    line=re.search(r'def poly'+kind+str(i)+r' .*?:=\s*([^\n]+)',definitions)[1]
    assert re.fullmatch('[0-9+ *^a-zK-]+',line)
    return sp.sympify(line.replace('^','**'),locals={str(v):v for v in (a,b,l,K0,r,m0,m2,f2,t,n)})
H,M,L,J,R,D,N,S=b*K0,a*b**3,l*b,t*b,b*r/a,b*(f2-4*m2)/a,b**2*n,m0+b*m2/a
for label,row in enumerate(list(csv.reader((root/'tables/transport.csv').open()))[1:]):
    i,h0,h1,h2,h3,e0,e1,e2,e3,*g=map(int,row)
    assert i==label
    eqs=[
        h0*(-2*H+(L-2*R)**2+16*D)+h1*J+h2*L+h3*R,
        M*(e0+e1*(2*R-L))+e2*J**2+e3*J*L,
        sum(c*x for c,x in zip(g,[M*(H-2*S),M*(L-2*R)**2,M*L,M,M*R,H*J,H*L,J**2,J*L,L**2,N]))]
    for poly,kind,scale in zip(eqs,'HFG',[b/a**2,b**2,b**2/a]):
        assert sp.cancel(poly-scale*original(kind,i))==0
    print('PASS scaled common constraints H,F,G versus CommonTP label',i)
