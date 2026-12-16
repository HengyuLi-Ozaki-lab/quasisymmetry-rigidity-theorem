"""The two endpoint obstructions from only the 208 original terms per label.
No multiplier, computer algebra package, sampling or Lean installation is used.
Polynomial pairs of exponents are (power of Y, power of J).  A subscript of
one of the four input rows is a power of H.
"""
from pathlib import Path
import csv, itertools
PRIME=23
def require(ok,where):
    if not ok: raise ArithmeticError(where)

def read(label):
    file=Path(__file__).resolve().parents[1]/'tables'/f'rows{label}.csv'
    rows={k:{} for k in 'ABCD'}
    with file.open() as stream:
        for name,*numbers in list(csv.reader(stream))[1:]:
            h,y,j,value=map(int,numbers)
            r=rows[name].setdefault(h,{})
            require(value and min(h,y,j)>=0 and (y,j) not in r,(name,h,y,j))
            r[y,j]=value
    amounts=[sum(map(len,t.values())) for t in rows.values()]
    require(amounts==[8,11,49,140],'input sizes')
    require([max(t) for t in rows.values()]==[1,1,3,4],'H degrees')
    return list(rows.values())

def add(p,q,m=1):
    v=dict(p)
    for k,c in q.items():
        v[k]=v.get(k,0)+m*c
        if v[k]==0: del v[k]
    return v

def mul(p,q):
    v={}
    for (i,j),a in p.items():
        for (s,t),b in q.items():
            v[i+s,j+t]=v.get((i+s,j+t),0)+a*b
    return {k:b for k,b in v.items() if b}

def power(p,n):
    v={(0,0):1}
    for _ in range(n):v=mul(p,v)
    return v

def substitute(row,pencil):
    """Sum row_i (-pencil_0)^i pencil_1^(n-i), with no variable division."""
    n=max(row)
    v={}
    for i,c in row.items():
        u=mul(power(pencil[1],n-i),power(pencil[0],i))
        v=add(v,mul(c,u),(-1)**i)
    return v

def top(u):return {k:n for k,n in u.items() if sum(k)==max(map(sum,u))}

def homogeneous_divides(d,r):
    # Set J=1 in two homogeneous binary forms and do integer pseudo-division.
    # The divisor must have nonzero pure-Y coefficient.
    leading=max(map(sum,d))
    require(d.get((leading,0),0)!=0,'homogeneous divisor')
    g={i:c for (i,j),c in d.items()}
    f={i:c for (i,j),c in r.items()}
    while f and max(f)>=leading:
        i=max(f)
        f=add({j:c*g[leading] for j,c in f.items()},
              {j+i-leading:c for j,c in g.items()},-f[i])
    return not f

def mod(s):
    return {k:v%PRIME for k,v in s.items() if v%PRIME}

def norm(F,T):
    """Determinant of multiplication by T modulo the quartic F over F_23[J]."""
    F=mod(F)
    inv=pow(F[4,0],-1,PRIME)
    def rem(v):
        v=mod(v)
        for i in range(max((a for a,b in v),default=0),3,-1):
            lead={(i-4,j):(-n*inv)%PRIME for (r,j),n in v.items() if r==i}
            if lead:v=mod(add(v,mul(lead,F)))
        require(all(a<4 for a,b in v),'remainder')
        return v
    columns=[]
    col=rem(T)
    for k in range(4):
        columns.append([{(0,t):c for (s,t),c in col.items() if s==r} for r in range(4)])
        col=rem(mul(col,{(1,0):1}))
    out={}
    for ix in itertools.permutations(range(4)):
        v={(0,0):1}
        for i,j in enumerate(ix): v=mul(v,columns[i][j])
        sign=(-1)**sum(a>b for i,a in enumerate(ix) for b in ix[i+1:])
        out=add(out,v,sign)
    return {j:n for (_,j),n in mod(out).items()}

def divrem(u,v):
    d=max(v)
    inv=pow(v[d],-1,PRIME)
    while u and max(u)>=d:
        i=max(u)
        u=mod(add(u,{j+i-d:b for j,b in v.items()},-u[i]*inv))
    return u

def check(i):
    A,B,C,D=read(i)
    F=substitute(B,A)
    Q=substitute(C,A)
    T=substitute(D,B)
    require([max(map(sum,p)) for p in (F,Q,T)]==[4,8,15],'degrees')
    require(F[4,0]%PRIME,'invertible constant leading coefficient')
    # Prove the degree drop over Q before using any modular determinant.
    require(homogeneous_divides(top(F),mul(top(Q),{(1,0):1})),'F4 divides Y Q8')
    require([max(map(sum,C[k])) for k in range(4)]==[5,4,3,1],'C degrees')
    require([max(map(sum,A[k])) for k in range(2)]==[2,1],'A degrees')
    require(top(F)==mul(top(A[1]),top(B[0])),'F top formula')
    common={(a-1,b):v for (a,b),v in top(B[0]).items()}
    require(min(a for a,b in common)>=0,'Y divides B3')
    require(all(homogeneous_divides(common,top(C[k])) for k in range(3)),'C leading coefficients')
    print('label',i,'over Q: deg F=4, deg Q=8, deg T=15, F4 divides Y Q8, determinant degree bound 8+7+7+7=29')
    u,v=norm(F,Q),norm(F,T)
    require(max(u)==29 and max(v)==46,'nonzero degrees')
    results=[F[4,0]%PRIME, u[max(u)],v[max(v)]]
    for name,g in zip(('NQ','NT'),(u,v)):
        print(name,'low to high',','.join(str(g.get(j,0)) for j in range(max(g)+1)))
    degrees=[]
    while v:
        degrees.append(max(v))
        u,v=v,divrem(u,v)
    require(max(u)==0,'coprime in F_23')
    results.append(u[0])
    require(results==[[12,9,18,7],[13,21,7,14]][i],'summary')
    print('mod 23: c, lc NQ, lc NT, last unscaled Euclidean remainder',*results)
    print('Euclidean degrees',*degrees)
    print('PASS label',i,'no common zero in characteristic zero')
if __name__=='__main__':
    for label in range(2):check(label)
