"""Optional comparison to SeriesW4o of the original project. Read only."""
from null_rows import *
from pathlib import Path
import re
src=(Path(__file__).resolve().parents[2]/'formal/clean/src/SeriesW4o.lean').read_text()
defs=dict(re.findall(r'noncomputable def (\w+) : Form65 :=\s*([^\n]+)',src))
@lru_cache(None)
def read(name):
    terms=re.findall(r'[\w.]+|-\d+',defs[name])
    def go(it):
        t=next(it)
        if t=='.lit':return one*int(next(it))
        if t=='.atom':return [I,*R.gens][int(next(it))]
        if t=='.add':return go(it)+go(it)
        if t=='.mul':return go(it)*go(it)
        return read(t)
    it=iter(terms)
    v=go(it)
    assert next(it,None)==None
    return v

def historical(D,F):
    C=E*(H+A*(4*a*d*w*H-E*(a*d)**2*(1+E)))
    def act(q,n=1,level=1):
        return trim(chart.deriv(q,D)+n*(C-H)*q,level,5)
    f0=trim(F,1,5)
    g0=act(f0)
    h0=act(g0)
    b0=-(1+4*E)
    b1=3*E*H**2*(48*E**2+12*E-1)
    b2=-6*E*H*(10*E+3)
    q0=divT(trim(b0*h0-b1*f0-b2*g0,1,5))
    j0=act(q0,2,0)
    def linear(q):
        p=trim(q,0,5)
        assert all(m[12] for m in p)
        return p*chart.power(E,-1)
    rows=[linear(f0),linear(g0),trim(q0),trim(j0)]
    assert all(not any(m[15:]) for p in rows for m in p)
    print('PASS T cancellation, E factors. Four unexpanded row sizes',*[len(p) for p in rows])
    assert [len(p) for p in rows]==[72,60,376,376]
    return rows

if __name__=='__main__':
    D,F=speeds(chart.chart(chart.position()))
    original=historical(D,F)
    for q,k in zip(original,'FGQJ'):
        target=sum(read('series'+k+str(j))*E**j for j in range(5))
        assert q==target
        print('PASS exact coefficients vs SeriesW4o',k,len(target))
    q,r=eliminate(canonical(D,F))
    oldq,oldr=eliminate(original)
    unit=(1-E)*(1+E)**9
    assert q==trim(unit*oldq) and r==trim(unit**2*oldr)
    assert part(unit,0)==one
    print('PASS the new reduced pair is the earlier pair times (1-E)(1+E)^9 and its square')
