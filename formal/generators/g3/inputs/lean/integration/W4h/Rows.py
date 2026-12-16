from Emit import *
r=a*d
C0=z*((1+z)**2+A*(4*r*w*(1+z)**2-z*r*r*(1+z)))
def dstar(q,m=1):return sum((b0*q.diff(a0) for a0,b0 in drive.items()),zero)+m*C0*q
def tr(q,n=3):return R.from_dict({m:c for m,c in q.items() if m[2]<=n})
def wt(q,n):return R.from_dict({m:c for m,c in q.items() if deg(m)==n})
def errN(q,n):
    if n==0:return emit(q)
    ss=[zero]*4
    for m,c in q.items():
        assert deg(m)>=n
        j=next(j for j in [7,4,5,6] if m[j])
        a0=R.from_dict({(*m[:j],m[j]-1,*m[j+1:]):c})
        ss[(j+1)%4]+=a0
    return '(four '+' '.join(errN(q0,n-1) for q0 in ss)+')'
F=low['F'];G0=dstar(F);G1=trimA(G0); H0=dstar(G1);H1=trimA(H0)
M0=-4*z-1
M1=3*z*(1+z)**4*(48*z**2+12*z-1)
M2=-6*z*(1+z)**2*(10*z+3)
Q=M0*H1-M1*F-M2*G1
assert Q==wt(Q,2)
J0=dstar(Q,2);J1=trimA(J0)
if __name__=='__main__':
    s=named('shift',emit(C0))+"""
noncomputable def up (q : Form65) : Form65 :=
  .add (diff131 flow q) (.mul shift q)
"""
    proof=''
    for nn,k,jo,lo in [('F','G',G0,G1),('G','H',H0,H1),('Q','J',J0,J1)]:
        print(nn,k,len(jo),len(lo),len(jo-lo),flush=True)
        s+=named('low'+k,emit(lo))+named('cut'+k,errN(jo-lo,3))
        cmd='(up low'+nn+')' if k!='J' else '(.add (up lowQ) (.mul shift lowQ))'
        proof+='theorem jet'+k+' : exact133 (check3 '+cmd+' low'+k+' cut'+k+') = true := by decide +kernel\n'
        proof+='theorem good'+nn+' : good131 low'+nn+' = true := by decide +kernel\n'
    for j,x0 in enumerate([M0,M1,M2]):s+=named('m'+str(j),emit(x0))
    s+=named('lowQ',emit(Q))+named('rowQ','sub (sub (.mul m0 lowH) (.mul m1 lowF)) (.mul m2 lowG)')
    proof+='theorem jetQ : exact133 (sub lowQ rowQ) = true := by decide +kernel\n'
    save('Rows','LowW4h',s)
    save('JetG','RowsW4h','\n'.join(proof.splitlines()[:2]))
    save('JetH','RowsW4h','\n'.join(proof.splitlines()[2:4]))
    save('JetJ','RowsW4h','\n'.join(proof.splitlines()[4:]))
