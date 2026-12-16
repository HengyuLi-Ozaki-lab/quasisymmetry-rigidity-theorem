import pathlib,sys
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]/'A131'))
from Eliminate131 import *
p0,m0,n0=make()
def dz(q,h=1):return R.from_dict({m:c for m,c in q.items() if m[2]<=h})
def der(q):return sum((c*q.diff(k) for k,c in D.items()),zero)
def coeff(q,j):return R.from_dict({m:c for m,c in q.items() if m[2]==j})*exp(z,-j)
def brief(q,n):
    print(n,'len/at z=0,1',len(q),len(coeff(q,0)),len(coeff(q,1)),flush=True)
    print(n,0,sy.factor(coeff(q,0).as_expr()),flush=True)
    print(n,1,str(coeff(q,1).as_expr())[:270],flush=True)
pp,mm,nn=map(dz,(p0,m0,n0))
ff,ll=dz(mm+der(pp)),dz(der(pp)-mm)
uf=nn.diff(f);ul=nn.diff(l)
vv=2*nn-dz(uf*ff+ul*ll)
uu=vv.diff(u)
ss=dz(vv-uu*pp)/2
ds=4*dz(der(ss))
rF=ds.diff(f)/2
ds-=dz(rF*ff)
rU=ds.diff(u)
ds-=dz(rU*pp)
if __name__=='__main__':
    for label,q in zip(('P','M','N','F','L','nf','nl','nu','s','rem'),(pp,mm,nn,ff,ll,uf,ul,uu,ss,ds)):brief(q,label)
    for q in [p0,m0,n0,ss,ds]:print('g degrees',max(m[0] for m in coeff(q,1)))
    print("diff",len(ss.diff(u)),len(ss.diff(f)),len(ss.diff(l)))

