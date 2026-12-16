"""The part of the second unit observation needed at the three curves."""
from pathlib import Path
import csv
from null_unit import R,sp
if not __debug__:raise RuntimeError('enable assertions')
path=Path(__file__).resolve().parents[1]/'tables/null_fourth.csv'
ids=(0,1,3,4,8,9,10,11,12,13,14,15,16,25)
header=[str(R.gens[i])for i in ids]+['real','imag']

def read():
    r={}
    with path.open()as f:
        rows=csv.reader(f)
        assert next(rows)==header
        for row in rows:
            assert len(row)==len(header)
            m=[0]*R.ngens
            for i,c in zip(ids,row):m[i]=int(c)
            u,v=[sp.QQ.convert(sp.Rational(q))for q in row[-2:]]
            assert (u or v) and tuple(m)not in r
            assert min(m[0],m[-1])<=2
            r[tuple(m)]=sp.QQ_I(u,v)
    assert len(r)==834
    return R.from_dict(r)
