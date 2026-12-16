"""Generate explicit finite convolution and triangular-solve homomorphism proofs.
No derivative identities or field equations are used, only zero/one rules.
"""
from pathlib import Path
from functools import cache,reduce
import sys, json, hashlib
root=Path(__file__).resolve().parent
head="""noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Left
open QSR.Target QSR.LocalJet Third IsLocalRing Fast QSR.Projection QSR.Projection.Gauged
attribute [local instance 5000] aK vK rK sK tK wK
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2300000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
"""
end="""
end QSR.Integration.Ord.AxisField.Lower.Left
"""
dag={}
steps={}
def emit(name,src):
    p=root/name
    if '--check' in sys.argv:assert p.read_text()==src,name
    else:p.write_text(src)
    print(name,len(src),hashlib.sha256(p.read_bytes()).hexdigest())
def ref(n):
    return 'L'+str(n)
def syntax(*t):
    return dag.setdefault(t,len(dag))
class E:
    def __init__(self,n,p):
        self.n=n
        self.p=p
    def __add__(self,y):
        if self.n==0:name,n='add0L',y.n
        elif y.n==0:name,n='add0R',self.n
        else:name,n='plus',syntax('add',self.n,y.n)
        return E(n,'('+name+' '+self.p+' '+y.p+')')
    def __sub__(self,y):
        if y.n==0:name,n='sub0R',self.n
        else:name,n='minus',syntax('sub',self.n,y.n)
        return E(n,'('+name+' '+self.p+' '+y.p+')')
    def __mul__(self,y):
        if self.n==0:name,n='mul0L',0
        elif y.n==0:name,n='mul0R',0
        elif self.n==1:name,n='mul1L',y.n
        elif y.n==1:name,n='mul1R',self.n
        else:name,n='times',syntax('mul',self.n,y.n)
        return E(n,'('+name+' '+self.p+' '+y.p+')')
    def __truediv__(self,y):
        if y.n==1:name,n='over1',self.n
        else:name,n='over',syntax('div',self.n,y.n)
        return E(n,'('+name+' '+self.p+' '+y.p+')')
    def __pow__(self,i):
        return E(syntax('pow',self.n,i),'(power '+self.p+' '+str(i)+')')
    def __neg__(self):
        return E(syntax('neg',self.n) if self.n else 0,'('+('flipSign' if self.n else 'flip0')+' '+self.p+')')
def D(x):
    return E(syntax('der',x.n) if x.n else 0,'('+('rate' if x.n else 'rate0')+' '+x.p+')')
def numeral(i):return E(syntax('lit',i),'('+({0:'zBase',1:'oBase'}.get(i,'nBase'+str(i)))+' h r)')
def nat(i):return E(syntax('lit',i),f'(natural h r {i})')
def sym(i):return E(syntax('atom',i),f'(input h r {i})')
Z,O,T=numeral(0),numeral(1),numeral(2)
zvec=(Z,Z,Z)
k,j,a,b,lam,K0=[sym(i) for i in range(6)]
g='LeftLower55'
def save(name,term,x):
    if isinstance(x,tuple):
        return tuple(save(name+'_'+str(i),'('+term+')'+part,y) for i,(part,y) in enumerate(zip(['.1','.2.1','.2.2'],x)))
    assert name not in steps,name
    steps[name]=(g,term,x.n,x.p)
    return E(x.n,'('+name+' h r)')
def scale(u,q):return tuple(u*e for e in q)
def times(x,y):return x*y
def add(x,y):
    if isinstance(x,tuple):return tuple(a+b for a,b in zip(x,y))
    return x+y
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def dot(x,y):return reduce(add,(u*v for u,v in zip(x,y)))
def cross(x,y):return tuple(x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3))
def conv(f,x,y,n,i,p,q):
    op={scale:'scale',times:'(fun x y : K => x*y)',dot:'dot',cross:'cross'}[f]
    s=reduce(add,(reduce(add,(f(x(u,v),y(n-u,i-v)) for v in range(i+1))) for u in range(n+1)))
    C='K' if f in (times,dot) else '(Vec K)'
    A0='K' if f in (times,scale) else '(Vec K)'
    B0='K' if f==times else '(Vec K)'
    eq=f'(expand{n}{i} (A:={A0}) (B:={B0}) (C:={C}) {op} ({p}) ({q}))'
    if isinstance(s,tuple):
        return tuple(E(x.n,'(same (congrArg (fun w : Vec K => w'+part+') '+eq+') '+x.p+')') for part,x in zip(['.1','.2.1','.2.2'],s))
    return E(s.n,'(same '+eq+' '+s.p+')')
A='(domainParams h r)'
M=f'(density {A})'
L=f'(current {A})'
F=f'(frame {A})'
W=f'(completeLayers {A})'
J2=f'(jet2 {F} {W})'
J3=f'(jet3 {F} {W})'
theta=save('tors',f'{A}.τ ()',(a/k**2-k**2*(b+a*j**2+D(j))+lam)/T-a/k**2)
def xy(n,i,d,q,val):return val if (d,q)==(n,i) else Z
@cache
def mass(n,i):
    u=xy(n,i,0,0,O)-xy(n,i,1,0,O)+(sym(9+i) if n==2 and i<=2 else Z)+(sym(30+i) if n==3 and i<=3 else Z)
    return save(f'ms{n}{i}',f'{M} {n} {i}',u)
@cache
def psi(n,i):return xy(n,i,2,0,b/T)+xy(n,i,2,2,a/T)
c1=save('flux1',f'c₁ {A}',-(lam+K0)/T)
@cache
def current(n,i):
    z=mass(n,i)+xy(n,i,1,0,T)+(sym(6+i) if n==2 and i<=2 else Z)+c1*psi(n,i)+(sym(12+i) if n==3 and i<=3 else Z)+Z
    return save(f'cur{n}{i}',f'{L} {n} {i}',z)
@cache
def strength(n,i):
    z=xy(n,i,0,0,O)+c1*psi(n,i)+sym(29)*conv(times,psi,psi,n,i,'Gauged.ψ '+A,'Gauged.ψ '+A)
    return save(f'strength{n}{i}',f'strengthPair {A} {n} {i}',z)
@cache
def radialgoal(n,i):return K0/T if (n,i)==(3,1) else Z
@cache
def curlgoal(n,i):
    def pa(n,i):return xy(n,i,0,0,-lam-c1)+(sym(16)-c1**2-T*sym(29))*psi(n,i)
    def ca(n,i):return xy(n,i,0,0,c1)+T*sym(29)*psi(n,i)
    pp=f'term 0 0 (-{A}.lam-c₁ {A}) + (fun n i => ({A}.n₂ - (c₁ {A})^2 - 2*{A}.C₂)*Gauged.ψ {A} n i)'
    cc=f'term 0 0 (c₁ {A}) + (fun n i => 2*{A}.C₂*Gauged.ψ {A} n i)'
    z=-(conv(times,mass,pa,n,i,M,pp)+conv(times,current,ca,n,i,L,cc))
    return save(f'curlGoal{n}{i}',f'curlTarget {A} {n} {i}',z)
hcomb=f'(term 0 0 (1:K) - {M} : Series K)'
double=f'(conv (fun x y : K => x*y) {hcomb} {hcomb})'
triple=f'(conv (fun x y : K => x*y) {double} {hcomb})'
@cache
def sigma(n,i):
    return save(f'sigma{n}{i}',f'{hcomb} {n} {i}',xy(n,i,0,0,O)-mass(n,i))
@cache
def sq(n,i):
    return save(f'sq{n}{i}',f'{double} {n} {i}',conv(times,sigma,sigma,n,i,hcomb,hcomb))
@cache
def cube(n,i):
    return save(f'cube{n}{i}',f'{triple} {n} {i}',conv(times,sq,sigma,n,i,double,hcomb))
@cache
def invm(n,i):
    return save(f'invm{n}{i}',f'invM {A} {n} {i}',xy(n,i,0,0,O)+sigma(n,i)+sq(n,i)+cube(n,i))
@cache
def invm4(n,i):
    return save(f'invm4_{n}{i}',f'invM4 {A} {n} {i}',invm(n,i)+conv(times,cube,sigma,n,i,triple,hcomb))
# Complete lower layers. Terms are kept in precisely the order of Projection.conv.
def layer(d,second=None,fr=None):
    global g
    G=f'({W}.two)' if d==2 else f'({W}.three {J2})'
    p='(emptyPos 2)' if d==2 else J2
    P=f'(pos {A} {p} (emptyPos 3))'
    R=f'(restrict {d} ({P} ()))'
    V=f'(restrict {d} (Gauged.arc {A} {P} ()))'
    N=f'(numerator {A} {d} {P} ())'
    B=f'(divided {A} {d} {P} ())'
    J=J2 if d==2 else J3
    def keep(key,n,i,term,x):
        return save(f'{key}{d}_{n}{i}',term,x)
    def pos(n,i):
        if n==1 and i==0:return (Z,O/k,k*j)
        if n==1 and i==1:return (Z,Z,k)
        if n==2 and d==3 and i<=2:return second[i]
        return zvec
    def rest(n,i):return pos(n,i) if i<=n<d else zvec
    @cache
    def arc(n,i):
        if n>=d or i>n:return zvec
        if n==0:return O,Z,Z
        t,u,v=pos(n,i)
        return keep('ar',n,i,f'{V} {n} {i}',(D(t)-k*u,D(u)+k*t-theta*v,D(v)+theta*u))
    @cache
    def num(n,i):
        z=conv(scale,current,arc,n,i,L,V)
        rt=scale(b*(nat(i)+O),rest(n,i+1))
        lt=scale(a*(nat(n)+O-nat(i)),rest(n,i-1)) if i else zvec
        return keep('numr',n,i,f'{N} {n} {i}',add(z,sub(rt,lt)))
    @cache
    def div(n,i):
        if i>n or n>d:return zvec
        return keep('closed',n,i,f'{B} {n} {i}',conv(scale,invm4,num,n,i,'invM4 '+A,N))
    @cache
    def magnetic(n,i):
        if i>n or n>=d:return zvec
        return keep('mag',n,i,f'magnetic {A} {d} {P} () {n} {i}',conv(scale,invm,num,n,i,'invM '+A,N))
    if d==2:fr=(magnetic(1,0),magnetic(1,1))
    BX,BY=fr
    def dx(x):return lambda n,i:scale(nat(n)+O-nat(i),x(n+1,i))
    def dy(x):return lambda n,i:scale(nat(i)+O,x(n+1,i+1))
    crossfield=f'(conv cross (dX {R}) (dY {R}))'
    @cache
    def crossprod(n,i):
        return keep('crossp',n,i,f'{crossfield} {n} {i}',conv(cross,dx(rest),dy(rest),n,i,'dX '+R,'dY '+R))
    def rad(n,i):return scale(nat(n),rest(n,i))
    t=[]
    for i in range(d+1):
        wr=conv(dot,num,rad,d,i,N,'radial '+R)-conv(times,mass,radialgoal,d,i,M,'radialTarget '+A)
        w=save(f'rad{d}_{i}',f'{G}.rad {i} ()',wr)
        t.append(save(f'tan{d}_{i}',f'{J}.t {i} ()',-w/nat(d)))
    def angular(i,u):
        pn=u[i+1] if i<d else Z
        return b*(nat(i)+O)*pn-(a*(nat(d)+O-nat(i))*u[i-1] if i else Z)
    u=[]
    for i in range(d+1):
        wr=conv(dot,num,arc,d,i,N,V)-conv(times,mass,strength,d,i,M,'strengthPair '+A)
        w=save(f'lng{d}_{i}',f'{G}.lng {i} ()',wr)
        u.append(save(f'nrm{d}_{i}',f'{J}.u {i} ()',(w+(T*D(t[i])+angular(i,t)))/(T*k)))
    v=[Z]
    for i in range(d):
        wr=conv(dot,arc,crossprod,d-1,i,V,crossfield)-mass(d-1,i)
        w=save(f'vol{d}_{i}',f'{G}.vol {i} ()',wr)
        area=k*((nat(d)-nat(i))*u[i]-j*(nat(i)+O)*u[i+1])
        v.append(save(f'bnrm{d}_{i}',f'{J}.v {i} ()',-(w+area)*k/(nat(i)+O)))
    @cache
    def rot(i):
        vr=conv(dot,dx(div),dy(rest),d-1,i,'dX '+B,'dY '+R)-conv(dot,dy(div),dx(rest),d-1,i,'dY '+B,'dX '+R)-curlgoal(d-1,i)
        return save(f'rot{d}_{i}',f'{G}.rot {i} ()',vr)
    def curl(i):
        def bn(l):return D(v[l])+theta*u[l]+angular(l,v)
        def nm(l):return D(u[l])+k*t[l]-theta*v[l]+angular(l,u)
        def pairing(l,w):return dot(w,(t[l],u[l],v[l]))
        return rot(i)+(nat(d)-nat(i))*(k*bn(i)-pairing(i,BY))+(nat(i)+O)*(pairing(i+1,BX)-nm(i+1)/k-k*j*bn(i+1))
    v[0]=save(f'pure{d}',f'{J}.h ()',curl(1)/(a*k*nat(d)*(nat(d)-O)))
    rows={i:save(f'row{d}_{i}',f'curlRow {F} {G} {J} {i} ()',curl(i)) for i in range(d) if i!=1}
    return list(zip(t,u,v)),rows,fr

s2,R,frame=layer(2)
g='LeftUpper55'
_,RR,_=layer(3,s2,frame)
P,Y,J=R[0],RR[2],RR[0]
C=(numeral(4)*j**2*a*k**4-T*a+numeral(3)*b*k**4-k**2*lam)/(T*a*k**2)+numeral(7)*D(j)*k**2/(numeral(6)*a)-j*k*D(k)/(numeral(3)*a)
value=(numeral(3)*a**2*k**2/numeral(8))*(J-j/a*D(Y)-C*D(D(P)))
assert value.n==len(dag)-1
file='LeftNodes55.lean'
e='import Free55\n\nnoncomputable section\nnamespace QSR.Integration.Ord.AxisField.Lower\nnamespace Left\n'
for op,*args in dag:
    txt=' '.join([str(a) if op in ('atom','lit') or (op=='pow' and i==1) else ref(a) for i,a in enumerate(args)])
    e+=f'noncomputable def {ref(dag[op,*args])} : Term55 := .{op} {txt}\n'
e+='end Left\nnoncomputable def left55 : Term55 := Left.'+ref(value.n)+'\nend QSR.Integration.Ord.AxisField.Lower\n'
emit(file,e)
emit('LeftData.json',json.dumps(list(dag),separators=(',',':'))+'\n')
print('nodes',len(dag),'named coefficients',len(steps))
for module,imports in [('LeftLower55','import LeftCore55\nimport LeftNodes55'),('LeftUpper55','import LeftLower55')]:
    e=imports+'\n'+head+'\n'
    for key,(part,term,idn,proof) in steps.items():
        if part==module:
            e+=f'theorem {key} : Matches h r ({term}) {ref(idn)} :=\n  {proof}\n\n'
    emit(module+'.lean',e+end)
e='import LeftUpper55\n'+head.replace('attribute [local instance 5000] aK vK rK sK tK wK','').replace('AxisField.Lower.Left','AxisField.Lower')+'''
open Left
theorem projection_code (h : Ready u m) (r : Remaining) :
    projectionH h r = read55 h r left55 := by
  exact Matches.value '''+value.p+'''

end QSR.Integration.Ord.AxisField.Lower
'''
emit('Left55.lean',e)

