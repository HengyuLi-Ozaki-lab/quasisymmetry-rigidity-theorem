"""Integer form of the two translation columns and the calibrated field."""
from itertools import combinations_with_replacement as multisets
from math import lcm
from rigorous import require, Q, ZERO, labels, up_sqrt, CORE100, OUTER100
from envelope import weights

N = 24


def integer_rows(rows,scale):
    out=[]
    for r in rows:
        t=[v*scale for v in r]
        require(all(v.denominator==1 for v in t),"non-integer data")
        out.append([int(v) for v in t])
    return out


def build(cert,data):
    modes=labels(cert["modes"])
    t=[i for i,(_,m,_) in enumerate(modes) if m==0]
    f=[i for i in range(len(modes)) if i not in t]
    require(len(t)==2 and len(f)==N and max(abs(m) for _,m,k in modes)==6,"wrong modes")
    m=len(data)
    # All numerators have a single common denominator per group of inputs.
    Cscale=lcm(*(v.denominator for z in data for r in z["axis"] for v in r))
    Xscale=lcm(*(v.denominator for v in cert["x"]+cert["d"]))
    x,d=integer_rows([cert["x"],cert["d"]],Xscale)
    rows=[]
    for z in data:
        rs=[round(r*100) for r in z["rhos"]]
        rows.append([row for r in CORE100+OUTER100 for row in z["B1"][rs.index(r)]])
    Yscale=lcm(*(v.denominator for rows_i in rows for row in rows_i for v in row))
    Y=[integer_rows(b,Yscale) for b in rows]
    Cs=[integer_rows(z["axis"],Cscale) for z in data]
    q=[[x[i]]+[Xscale*int(i==j) for j in f] for i in f]
    q0=[[0]*(1+N) for _ in t]
    fields={}
    # In two dimensions det and the numerator polarize as ordered pairs.
    # Each pair stores (D, D t_rigid, D [t_shaped, dt/dy])*Xscale on translations.
    a,b=t
    trim2=ZERO
    for i,j in multisets(range(m),2):
        e,g=Cs[i]
        r,s=Cs[j]
        D=e[a]*s[b]+r[a]*g[b]-e[b]*s[a]-r[b]*g[a]
        require(D>0,"non-positive determinant")
        def adj(p,h):return [p[1][b]*h[0]-p[0][b]*h[1],p[0][a]*h[1]-p[1][a]*h[0]]
        v=[w*Cscale for w in d]
        ref=[z+w for z,w in zip(adj(Cs[i],v),adj(Cs[j],v),strict=True)]
        columns=[]
        for u in f:
            values=[-z-w for z,w in zip(adj(Cs[i],[r[u],s[u]]),adj(Cs[j],[e[u],g[u]]),strict=True)]
            columns.append(values)
        drift=[[ref[k]+sum(x[u]*z[k] for u,z in zip(f,columns,strict=True))]+
               [Xscale*z[k] for z in columns] for k in range(2)]
        trim2=max(trim2,Q(sum(u*u for col in columns for u in col),D**2))
        fields[i,j]=(D,ref,drift)
    return dict(terms=fields,Y=Y,div=Xscale*Yscale,free=f,tr=t,q=q,slope=up_sqrt(Q(6))+up_sqrt(trim2))


def block(context,ix):
    i,j,k=ix
    Y=context["Y"];f=context["free"];q=context["q"]
    a,b=context["tr"]
    terms=[(*context["terms"][p,r],Y[t]) for p,r,t in ((i,j,k),(i,k,j),(j,k,i))]
    length=len(Y[0])
    # The homogeneous cubic formula is a sum of three terms, including repeats.
    den=sum(d for d,_,_,_ in terms)*context["div"]
    ref=[0]*length
    B=[[0]*(N+1) for _ in ref]
    for d,t,E,F in terms:
        h,z=E
        for l,r in enumerate(F):
            v,w=r[a],r[b]
            ref[l]+=v*t[0]+w*t[1]
            s=B[l]
            s[0]+=v*h[0]+w*z[0]+d*sum(c[0]*r[u] for c,u in zip(q,f,strict=True))
            for g,u in enumerate(f):
                s[g+1]+=v*h[g+1]+w*z[g+1]+d*q[g][g+1]*r[u]
    return den,ref,B


def integral(rs):
    w=weights(rs)
    s=lcm(*(v.denominator for v in w))
    return s,integer_rows([w],s)[0]
