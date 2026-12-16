from Rows import *
ff=tr(wt(F,1)*inv(z))
gg=tr(wt(G1,1)*inv(z))
ax,az=ff.diff(u),ff.diff(f)
bx,bz=gg.diff(u),gg.diff(f)
di=tr(ax*bz-az*bx)
print("di",coeff(di,0),ff.diff(u),ff.diff(f));assert coeff(di,0)==one
ii=tr(1+(1-di)+(1-di)**2+(1-di)**3)
qx,qz=tr(ii*(bz*ff-az*gg)),tr(ii*(ax*gg-bx*ff))
def red(q):
    Xc=tr(q.diff(u)-qx*(q.diff(u).diff(u)/2))
    q=tr(q-qx*Xc)
    Zc=tr(q.diff(f)-qz*(q.diff(f).diff(f)/2))
    q=tr(q-qz*Zc)
    assert not q.diff(u) and not q.diff(f)
    return q,tr(ii*(bz*Xc-bx*Zc)),tr(ii*(ax*Zc-az*Xc))
q,c,d1=red(tr(Q))
j,ch,dh=red(tr(J1))
dq=q.diff(l).diff(l)/2;dj=j.diff(l).diff(l)/2
alpha=tr(ch*dq-c*dj)
beta=tr(dh*dq-d1*dj)
h=wt(z*(dq*J1-dj*Q)-alpha*F-beta*G1,2)
h3=wt(z*(dq*J1-dj*Q)-alpha*F-beta*G1,3)
test=coeff(h,4)
assert tr(h)==zero
print('test',test.as_expr())
print('err',len(h),len(h3),len(alpha),len(beta),flush=True)
print('div',coeff(alpha,0),coeff(beta,0))
e5=(h-test*z**4)*inv(z**5)
if __name__=='__main__':
 s=''.join(named(k,emit(qq)) for k,qq in zip(['mdq','mdj','alpha','beta','target'],[dq,dj,alpha,beta,test]))
 s+=named('high',errN(e5,2))+named('third',errN(h3,3))+"""
noncomputable def z2 : Form65 := .mul (.atom 13) (.atom 13)
noncomputable def z4 : Form65 := .mul z2 z2
noncomputable def block : Form65 :=
  sub (sub (.mul (.atom 13) (sub (.mul mdq lowJ) (.mul mdj lowQ))) (.mul alpha lowF))
    (.mul beta lowG)
noncomputable def jump : Form65 :=
  .add (.mul z4 target) (.mul (.mul z4 (.atom 13)) high)
"""
 save('Obstruct','RowsW4h',s)
 save('Verify','ObstructW4h','theorem obstruct : exact133 (check3 block jump third) = true := by decide +kernel\n')
