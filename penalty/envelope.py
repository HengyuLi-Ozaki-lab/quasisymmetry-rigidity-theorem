"""Rational convex-hull validation with axis trim AFTER mixing raw response matrices.

The homogeneous numerator for the two trims is quadratic, the field numerator
cubic. Positive Bernstein denominators turn their ratios into convex combinations.
"""
from itertools import combinations_with_replacement as multisets
from paths import OUT, DATA, sha
from rigorous import (Q, ZERO, exact, require, dot, labels, up_sqrt, continuous, outward,
                      CORE100, OUTER100)


def cross(A,B):
    return (A[0][0]*B[1][1]+B[0][0]*A[1][1]-A[0][1]*B[1][0]-B[0][1]*A[1][0])/2


def adj(A,b):
    return [A[1][1]*b[0]-A[0][1]*b[1],A[0][0]*b[1]-A[1][0]*b[0]]


def setup(z,x,d,indices,rs):
    a,b=indices
    C=z["axis"]
    A=[[r[a],r[b]] for r in C]
    h=[v-dot(row,x) for v,row in zip(d,C,strict=True)]
    radius=[round(Q(r)*100) for r in z["rhos"]]
    require(len(set(radius))==len(radius) and all(abs(Q(r,100)-s)<Q(1,10**12)
            for r,s in zip(radius,z['rhos'],strict=True)),"invalid radii")
    require(z["ms"]==list(range(-8,9)),"spectrum mismatch")
    cols=[]
    for r in rs:
        for row in z["B1"][radius.index(r)]:
            cols.append((dot(row,x),row[a],row[b]))
    return A,h,cols


def weights(rs):
    g=[j*j for j in rs]
    delta=2*(g[-1]-g[0])
    return [Q(g[min(i+1,len(rs)-1)]-g[max(0,i-1)],delta*(4 if m else 2))
            for i in range(len(rs)) for m in range(-8,9)]


def pieces(models, cert, translate=False, cap=None):
    modes=labels(cert["modes"])
    idx=(modes.index(("R",0,1)),modes.index(("Z",0,-1)))
    x=[ZERO]*len(modes) if translate else list(cert["x"])
    x[idx[0]]=x[idx[1]]=ZERO
    require(all(labels(z["modes"])==modes for z in models),"boundary mismatch")
    atoms=[setup(z,x,cert["d"],idx,CORE100+OUTER100) for z in models]
    factors={}
    for i,j in multisets(range(len(models)),2):
        A,h,_=atoms[i]
        B,k,_=atoms[j]
        det=cross(A,B)
        require(det>0,"inconclusive mixed orientation")
        p=adj(A,k)
        q=adj(B,h)
        tr=[(a+b)/2 for a,b in zip(p,q)]
        mix=list(x)
        mix[idx[0]],mix[idx[1]]=tr[0]/det,tr[1]/det
        if cap is not None: continuous(mix,modes,cap)
        factors[i,j]=(det,*tr)
    return factors,atoms


def coefficient(factors,atoms,triple):
    i,j,k=triple
    P=[(factors[a,b],atoms[c][2]) for a,b,c in ((i,j,k),(i,k,j),(j,k,i))]
    denom=sum(f[0] for f,_ in P)
    return [sum((dot(f,V[l]) for f,V in P),ZERO)/denom for l in range(len(P[0][1]))]


def verify_hull(models,cert,cap):
    grid=[weights(CORE100),weights(OUTER100)]
    split=len(grid[0])
    out=dict(count=len(models),cap=outward(cap,True))
    for rigid in (False,True):
        f,cols=pieces(models,cert,rigid,cap)
        scale=[t[0] for t in f.values()]
        out.update(det_min_lo=outward(min(scale),False),det_max_hi=outward(max(scale),True),
                   pairs=len(f))
        U=[ZERO,ZERO]
        L=[None,None]
        arg=[None,None]
        first=coefficient(f,cols,(0,0,0))
        n=0
        for ix in multisets(range(len(models)),3):
            n+=1
            a=coefficient(f,cols,ix)
            for j,(w,v,ref) in enumerate(zip(grid,[a[:split],a[split:]],[first[:split],first[split:]])):
                un=up_sqrt(sum(p*q*q for p,q in zip(w,v,strict=True)))
                if un>U[j]:
                    U[j]=un
                    arg[j]=list(ix)
                if rigid:
                    den=up_sqrt(sum(p*q*q for p,q in zip(w,ref,strict=True)))
                    val=sum(p*q*r for p,q,r in zip(w,ref,v,strict=True))/den
                    L[j]=val if L[j] is None else min(L[j],val)
        out["triples"]=n
        if rigid:
            out["rigid_lo"]=[outward(h,False) for h in L]
            out["gain_lo"]=[outward(a/b,False,8) for a,b in zip(L,upper)]
        else:
            upper=U
            out["shaped_hi"]=[outward(h,True) for h in U]
            out["argmax_coeff"]=arg
            out["shell_pass"]=cert['outer'] is None or U[1]<=cert["outer"]
    return out


def load_models(cert):
    models=[]
    for p in cert['terms']:
        s=p['source']
        src=DATA/f"e4_response_n3_M{int(s[4:])}.json" if s.startswith("desc") else OUT/f"{s}.json"
        require(sha(src)==p["sha256"],"source hash")
        models.append(exact(src))
    return models


def run(label):
    from rigorous import check
    p=OUT/f"{label}.proof.json"
    cert=exact(p)
    model=load_models(cert)
    lb=check(model,cert)
    obj=verify_hull(model,cert,Q(cert["cap"]))
    obj["lower"]=lb["lower"]
    obj["proof_sha256"]=sha(p)
    obj["relative_gap_hi"]=outward(1-Q(lb["lower"])/Q(obj["shaped_hi"][0]),True)
    obj["sources"]=[q["source"] for q in cert["terms"]]
    require(exact(OUT/f"{label}.hull.json")==obj,"Archived envelope changed")
    print(label, "core (10 mT units)", lb["lower"], obj["shaped_hi"][0], flush=True)
    return obj
