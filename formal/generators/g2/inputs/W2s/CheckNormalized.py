"""Compare the normalized integral tables to Check.py. This reuses its arithmetic."""
import sys,json
from Check import sources,readfile,slot,powers,evaluated,multiplier,L,E,t,s,z,a,u,report
from Rows import packed
from pathlib import Path
import re,hashlib
assert __debug__

def normalized(table,depth,d,den):
    out=L()
    for m,c in table.items():
        i=m[0]+d
        j=m[2]+d
        w=sum((k-41 if k<52 else k-51)*n for k,n in enumerate(m) if k>=42)
        l,r=divmod(i+10-d,2)
        q=j+3-d
        assert not r and min(l,q,depth+5-l-w)>=0
        assert int(den*c)==den*c
        term=int(den*c)*E**(depth+5-l-w)*t**l*a**q
        for k,n in enumerate(m):
            if n and k not in (0,2):
                assert k in slot and n>0
                term*=powers(k,n)
        out+=term
    return out

def main():
    print(sys.version)
    old=sources()
    factors=json.loads(readfile('factors.json'))
    code=readfile('Tables2s.lean')
    data=[readfile('../W1u/Rows0U.lean')]*2+[code,code]
    rows=[]
    scale=t**5*a**3
    for src,label,depth,initial in zip(data,('dU0','dU1','h2s','f2s'),(4,5,5,9),old):
        p=packed(src,label)
        assert p==initial
        b,d,den=map(int,re.search('def '+label+r' : Data := ⟨true,(\d+),(\d+),(\d+),',src).groups())
        actual=report('normalized '+label,normalized(p,depth,d,den))
        assert actual==den*scale*evaluated(p,depth)
        rows.append(actual/den)
    raw=rows[3]/72
    for name,row in zip(('R','D','H'),rows):
        raw-=row*multiplier(factors[name])
    report('cleared coefficient count',144*u**2*s**2*t**3*(s*t/z)**3*raw)
    assert len(raw)==311
    print('PASS literal tables and Scale2s.block give the four rows with common factor t^5 a^3.')
if __name__=='__main__':main()
