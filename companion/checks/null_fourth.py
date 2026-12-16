"""Recover the fourth unit observation through two intersecting strips.

The ordinary route computes all four raw rows from the position recurrence.
The alternative --logarithmic reads the original logarithmic Laurent table
and uses logarithmic arclength jets. Both routes use the same chart and
exact Gaussian rationals. Neither needs to sample an equilibrium.
"""
from functools import lru_cache
from pathlib import Path
import sys
import null_unit as u
from null_unit import R,sp,g,h,j,a,b,d,w,A,L,K,I,zero,one,base,p0,p1,p2,extra
from null_data import read
if not __debug__:raise RuntimeError('enable assertions')
power=base.power
barA=g*j*power(a*d,-2)
def replace_A(q):
    r={}
    for m,c in q.items():
        e=list(m)
        z=e[7]
        e[0]+=z;e[-1]+=z;e[8]-=2*z;e[10]-=2*z;e[7]=0
        e=tuple(e)
        r[e]=r.get(e,0)+c
    return R.from_dict(r)

def physical(q):
    """A^10 (2ad)^8 F2. A factor A is removed from each S jet."""
    data=[]
    for m,c in q.items():
        p=m[0]+sum(m[17:23])+sum(m[39:41])
        assert p%2==0
        k=m[17:23]+m[39:41]
        s=m[23:29]+m[41:43]
        order=sum((i+1)*x for z in (k,s)for i,x in enumerate(z))
        height=p//2+order-sum(s)
        assert order<=8 and height<=10
        if height<4:continue
        assert not any(m[29:39])
        data.append((m[1:17],c,10-height,8-order,k+s))
    return [w*power(a,-1),a,b,L,K,p0,p1,p2,*extra[:-1]],data

def logarithmic():
    p=Path(__file__).resolve().parents[1]/'tables/common_rows.txt'
    chunk=p.read_text().split('\n\n')[3]
    fl=[w,None,K,a,b,*extra[3:7],None,None,None,None,None,L,*extra[:3],
        None,None,None,None,extra[7],p0,p1,p2]
    data=[]
    for line in chunk.splitlines():
        s0,c=line.split()
        m=tuple(map(int,s0.split(',')))
        assert not m[0]%2
        order=sum((i%11+1)*v for i,v in enumerate(m[2:24]))
        height=m[0]//2+order
        assert order<=8 and height<=10
        if height<4:continue
        data.append(((m[1],*m[24:]),sp.QQ.convert(sp.Rational(c)),10-height,8-order,m[2:24]))
    assert len(chunk.splitlines())==3482
    return fl,data

def strip(inputs,vel,index,n,log=False):
    fl,data=inputs
    def cut(p,k=n):
        return R.from_dict({m:c for m,c in p.items()if m[index]<=k})
    def product(y,z,k=n):
        if not y or not z:return zero
        if len(y)*len(z)<2500:return cut(y*z,k)
        def sep(f):
            bins=[{}for _ in range(k+1)]
            for m,c in f.items():
                if m[index]<=k:bins[m[index]][m]=c
            return [R.from_dict(q)for q in bins]
        l,r=sep(y),sep(z)
        return sum((x*t for i,x in enumerate(l)for t in r[:k+1-i] if x and t),zero)
    sd={k:cut(replace_A(rate))for k,rate in vel.items()if k!=A}
    def dx(z):return sum((product(z.diff(k),r)for k,r in sd.items()),zero)
    C=1+j+4*barA*a*d*w
    size=len(data[0][-1])//2
    length=max(i%size for _,_,q,_,p in data if q<=n for i,x in enumerate(p)if x)+1
    if log:
        cur=[cut(C/2)]
        ts=[cut(I*(1-j)/2+2*a*d*barA*(L/2-a*barA))]
        for q in range(1,length):
            cur.append(dx(cur[-1])+product(cur[-1],q*h))
            ts.append(dx(ts[-1])+product(ts[-1],q*h))
    else:
        cur=[one]
        ts=[cut(-I*(1-j)+2*d*(a*a*barA*barA-a*b-w*w))]
        for q in range(length):
            cur.append(dx(cur[-1])+product(cur[-1],C/2+q*h))
            if q:ts.append(dx(ts[-1])+product(ts[-1],q*h-C))
        cur=cur[1:]
    code=cur+[zero]*(size-length)+ts+[zero]*(size-length)
    @lru_cache(None)
    def prod(t,k):
        if not any(t):return one
        i=next(i for i,v in enumerate(t)if v)
        return product(prod(t[:i]+(t[i]-1,)+t[i+1:],k),code[i],k)
    @lru_cache(None)
    def const(e):
        z=one
        for i,m in enumerate(e):
            if m:
                assert fl[i] is not None
                z*=power(fl[i],m)
        return z
    out=zero
    for m,c,q,b0,jets in data:
        if q>n:continue
        z=prod(jets,n-q)
        if z:out+=z*const(m)*barA**q*(2*a*d)**b0*c
    assert all(m[0]>=3 and m[-1]>=4 for m in out)
    return out*power(g**3*j**4,-1)*(a*d)**5

def run(log):
    rows=base.position()
    Y,vel=u.make(rows,base.chart(rows))
    if log:
        print('logarithmic jet calculation')
        inputs=logarithmic()
    else:
        import fourth_row
        print('position recurrence, four degrees')
        q=fourth_row.rows()[-1]
        print('fourth raw row',len(q),fourth_row.fingerprint(q))
        inputs=physical(q)
    table=read()
    print('retained physical monomials',len(inputs[1]))
    for idx,n in ((0,5),(R.ngens-1,6)):
        out=strip(inputs,vel,idx,n,log)
        reference=u.cut(table,2,[idx])
        assert out==reference
        print('PASS divisibility by g^3 chi^4 in the strip',R.gens[idx],n,'terms after division',len(out))
    print('PASS fourth observation modulo (g^3 chi^3), all 834 coefficients')

if __name__=='__main__':run('--logarithmic' in sys.argv)
