"""BK. The same core and analytic scale. One 0.06 anchor is added.

For an unknown ellipse parameter in (19/11, infinity) give a sufficient
visibility test relative to the least extension of the archived observations.
The absolute-norm interface in anchored.py is preferable for independent tests.
"""
import argparse
from anchored import (FILE as INPUT,anchored,prepare,expanded,fit_pair,
                      F,Q,ONE,ZERO,I,CHANNELS,W,DEST,read,write,sha,HERE,
                      kernel,f,rat,interval,dot,sqrt,up_sqrt,sqrtlo,sq,fd,
                      inverse,build_S,solve3,imat,size,require,outward)
from analytic_joint import inverse_vandermonde,cheb
from analytic_cover import coeffs,norm

LOCK_NOTE="321e6a6ff7d0fe176883e04a6208bc9d4b552aa61a2882f18e6435a9c5ccb7a3"  # historical metadata only, FORECAST_2026-12-17_BK
TARGET=DEST/"anchor_cover.json"
END=Q(16)
START=Q(19,11)


def raw(doc,lam):
    r,extra,d,z=prepare(doc,lam)
    require(len(extra)==1 and extra[0]/r[-1]==Q(1,5) and len(r)==12,"use 0.06")
    D=expanded(r,extra,lam,doc["case"])
    y=[[f(t)/u**abs(m) for u,t in zip(D["k"],v,strict=True)] for m,v in zip(CHANNELS,zip(*z),strict=True)]
    return D,d,y


def support(D,value,alpha,weights):
    # weights[i] is an upper bound on the squared gradient norm in the
    # angular dual units. First surface is the extra inner observation.
    h=sqrt(value)
    require(h.a>0,"no support")
    core=up_sqrt(sum(z/rat(w) for z,w in zip(weights[1:],D["weights"],strict=True)),60)
    return h.a,alpha/h.a,up_sqrt(weights[0],60)/h.a,core/h.a


def near(doc):
    D,d,y=raw(doc,Q(4))
    q=1/f(START)**2
    require(all(abs(t)<abs(D["x0"]) for t in D["x"]),"ellipse boundary")
    B=inverse([[kernel(v,w,q) for v in D["x"]] for w in D["x"]])
    weights=[ZERO]*len(D["x"])
    val=F(0)
    for m,w,a in zip(CHANNELS,W,y,strict=True):
        val+=f(w)*a[0]**2*B[0][0]
        for i,t in enumerate(D["k"]):
            weights[i]+=rat((B[i][0]*a[0]/t**abs(m))**2)*w
    return support(D,interval(val),ZERO,weights)


def far(doc):
    D,d,y=raw(doc,END)
    p=coeffs(D["x"],D["x0"])
    U=inverse_vandermonde(D["x"])
    n=len(D["x"])
    J=cheb(D["x0"],D["B"],n+1)
    V=[[fd(a,v) for v in zip(*U)] for a in J]
    pp=[fd(a,p) for a in J]
    require(pp[0]==1,"axis value")
    # Upper fit witness: minimum norm in degrees <= n by orthogonally
    # projecting the base interpolation away from the nodal product p.
    w=[f(END)**(2*j) for j in range(n+1)]
    k=[a*b for a,b in zip(p,w)]
    s=fd(k,p)
    g=imat(D["D"],d);base=F(0)
    for a,C,b in zip(y,D["C"],W,strict=True):
        l=[fd(row,a) for row in U];h=fd(k,l)/s
        v=[x-h*z for x,z in zip(l,p)]
        base+=f(b)*sum(t*x*x for t,x in zip(w,v))
        rhs=imat(C,[interval(fd(row,v)) for row in J[:len(C[0])]])
        g=[interval(r+u) for r,u in zip(g,rhs)]
    G=build_S(D,[[[a*b/s for b in pp] for a in pp]]*7)
    fit=sqrt(interval(base)+dot(g,solve3(G,g))).b
    # Lower hiding witness: residual of the 12th-degree cardinal interpolant.
    H,Z,K=D["base"],D["Z"],D["K"]
    A=[[H[i][j]-fd(Z[i],V[j])-fd(Z[j],V[i])+fd([fd(row,V[i]) for row in K],V[j])
            for j in range(2)] for i in range(2)]
    for k in range(n):
        values=[cheb(x,F(0),n+1)[0][k] for x in D["x"]]
        require(all(fd(v,values)==row[k] for row,v in zip(J,V)),"missing annihilation")
    M=build_S(D,[A]*7)
    g=imat(D["D"],d)
    for a,C in zip(y,D["C"],strict=True):
        u=imat(C,[interval(row[0]*a[0]) for row in V[:len(C[0])]])
        g=[interval(v+x) for v,x in zip(g,u)]
    alpha=solve3(M,g)
    vm=[ZERO]*n
    for m,C,b in zip(CHANNELS,D["C"],W,strict=True):
        v=imat(list(zip(*C)),alpha)
        for i,r in enumerate(D["k"]):
            price=dot(v,[interval(row[i]) for row in V[:len(v)]])*rat(1/r**abs(m))
            vm[i]+=size(price)**2/b
    return support(D,dot(g,alpha),norm(alpha),vm),fit


def finite(doc,t):
    A,H=fit_pair(doc,t)
    z=H["norm"].a
    return (z,H["alpha"]/z,H["anchor"][0]/z,H["core"]/z),A["norm"].b


def steps():
    # A denser mesh is needed at the open left endpoint.
    return [Q(j,64) for j in range(111,128)]+[Q(j*2**i,32) for i in range(1,4) for j in range(32,64)]+[END]


def interval_record(lo,hi,x,y):
    b,chi,e,slope=x
    return dict(left=str(lo),right=str(hi) if hi is not None else "infinity",
           invisible_lo=outward(b,False,30),fit_hi=outward(y,True,30),chi_hi=outward(chi,True,30),
           inner_hi=outward(e,True,30),rms_hi=outward(slope,True,30))


def inspect(doc,rows,k,chi=ZERO,inner=ZERO):
    require(k>=1 and min(chi,inner)>=0,"invalid hypothesis")
    scores=[];tols=[];row_errors=[];where=[]
    b=Q(doc["B_axis_T"])
    prev=START
    for z in rows:
        require(prev==Q(z["left"]),"missing cover")
        t=Q(z["right"]) if z["right"]!="infinity" else None
        require((t is not None and t>prev) or (t is None and prev==END),"domain")
        prev=t
        v,x,q,h,j=(Q(z[key]) for key in ("invisible_lo","fit_hi","chi_hi","inner_hi","rms_hi"))
        require(min(v,x,h,j)>0 and q>=0,"support")
        gap=v-k*x-chi*q-inner*h
        where.append(v/x)
        scores.append(max(ZERO,gap)/j)
        tols.append(max(ZERO,gap)/h)
        if q:row_errors.append(max(ZERO,gap)/q)
    require(prev is None,"unbounded end missing")
    s=min(scores)
    return dict(ratio_lo=outward(min(where),False,13),RMS_lo=outward(s,False,26),
            core_uT_lo=outward(s*b*10**6,False,15),additional_inner_uT=outward(min(tols)*b*10**6,False,15),
            additional_chi=outward(min(row_errors),False,22),limiting_interval=scores.index(s))


def run(save=False):
    if save:require(not TARGET.exists(),"prior BK")
    doc=anchored("06")
    require(doc==read(DEST/"in06.json") and read(INPUT)["inputs"]["06"]==sha(DEST/"in06.json"),"source")
    support=near(doc)
    lo=START
    rows=[]
    for j,t in enumerate(steps()):
        tmp,fit=finite(doc,t)
        rows.append(interval_record(lo,t,support,fit))
        if j%15==0:print("to",t,"ratio",float(support[0]/fit),flush=True)
        lo,support=t,tmp
    rows.append(interval_record(END,None,*far(doc)))
    results={str(k):inspect(doc,rows,Q(k)) for k in (1,2,10)}
    print("intervals",len(rows),flush=True)
    for k,z in results.items():print(k,z,flush=True)
    rec=dict(registration=LOCK_NOTE,anchor=sha(INPUT),source=sha(DEST/"in06.json"),rows=rows,results=results)
    if save:write(TARGET,rec)
    else:require(rec==read(TARGET),"BK changed")


if __name__=="__main__":
    if not __debug__:raise RuntimeError("no -O")
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--save",action="store_true")
    ap.add_argument("--multiple",type=Q)
    ap.add_argument("--inner-uT",type=Q)
    ap.add_argument("--chi",type=Q)
    a=ap.parse_args()
    if any(t is not None for t in [a.multiple,a.inner_uT,a.chi]):
        if a.save or None in [a.multiple,a.inner_uT,a.chi]:ap.error("give multiple, inner-uT and chi")
        doc=anchored("06")
        print(inspect(doc,read(TARGET)["rows"],a.multiple,a.chi,a.inner_uT/(Q(doc["B_axis_T"])*10**6)))
    else:run(a.save)
