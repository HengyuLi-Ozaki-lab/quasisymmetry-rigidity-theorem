from NextW4a import *
prefix=Path('../A140/Header140.txt').read_text().replace('import Assembly139','import Assembly141')
end="\nend QSR.Integration.Ord.AxisField.Lower\n"
def emit(name,s):
    path=Path(name+'W4a.lean')
    if '--check' in sys.argv:assert path.read_text()==s
    elif not path.exists() or path.read_text()!=s:path.write_text(s)
    print('emit',name,len(s),flush=True)
names=[0,1,12,13,14,15,16,17,9,10,11,2,3,4,5,6,7,8,*range(26,34)]
def form(items):
    if not any(any(m) for m,c in items):
        return '(.lit ('+str(sum(c for m,c in items))+'))'
    j=max(range(len(names)),key=lambda k:sum(m[k]>0 for m,c in items))
    tail=[(m,c) for m,c in items if not m[j]]
    head=[(m[:j]+(m[j]-1,)+m[j+1:],c) for m,c in items if m[j]]
    x='(.mul (.atom '+str(names[j])+') '+form(head)+')'
    return '(.add '+x+' '+form(tail)+')' if tail else x


def emitq(q):
    items=[]
    for m,c in q.items():
        assert min(m)>=0 and c.x.denominator==1 and c.y.denominator==1
        if c.x:items.append(((0,)+m,int(c.x)))
        if c.y:items.append(((1,)+m,int(c.y)))
    return form(items)
def mul(k,r):return '(.mul (.lit ('+str(k)+')) '+r+')'
def add(t):
    if len(t)==1:return t[0]
    return '(.add '+t[0]+' '+add(t[1:])+')'
def named(k,q):
    return 'noncomputable def '+k+'W4a : Form65 :=\n  '+q+'\n'
def vname(c):return 'var'+c+'140'
s=prefix
s+="""
noncomputable def delUW4a : Form65 :=
  .add varU139 (.add (.mul (.lit (-1)) varX139) (.mul (.lit 5) varR139))
noncomputable def delFW4a : Form65 :=
  .add varF139 (.add (.mul (.lit 2) varB139) varR139)
noncomputable def delLW4a : Form65 :=
  .add varL139 (.add (.mul (.lit (-5)) varR139)
    (.add (.mul (.lit (-1)) varX139) (.add (.mul (.lit (-1)) varB139) varJ139)))
noncomputable def deltaW4a (p q r : Form65) : Form65 :=
  combine140 p q r delUW4a delFW4a delLW4a
"""
def comb(tt,ps):
    return '(combine140 '+' '.join(emitq(x) for x in tt)+' '+' '.join(ps)+')'
def ob(t):return 'out'+t+'W4a'
def inp(t):return 'in'+t+'W4a'
def src(t):
    if t in 'CHG':return mul(4,{'C':'fullP133','H':'fullH133','G':'fullG133'}[t])
    if t in 'DJKY':return '(diff131 drive131 '+ob(dict(zip('DJKY','CQRL'))[t])+')'
    if t in 'QRT':
        _,n,scale,wts=otype['QRT'.index(t)]
        return add([mul(n,ob(dict(zip('QRT','GJK'))[t])),comb([-k for k in wts],[ob(k) for k in 'CHD'])])
    if t=='L':return comb([36*alpha0,6*alpha1,alpha2],[ob(k) for k in 'QRT'])
    assert False
def noise(t0):
    if not t0:return '(.lit 0)'
    out=[]
    for t0v,s0 in zip([z,A,v,u,x,g],[z,A,v+1,u,x,g+1]):
        k=R.gens.index(t0v)
        div=zero
        while t0.diff(t0v):
            top=R.from_dict({m:c for m,c in t0.items() if m[k]})
            t1=top*inv(t0v)
            t0-=t1*s0
            div+=t1
        out.append(div)
    assert not t0
    return '(noise139 '+' '.join(emitq(k) for k in out)+')'
def pert(x):return '(pert140 '+' '.join(emitq(q) for q in x)+')'
def gap(res):
    rs,d2,p,k,df=res
    gap=[]
    for j,r1 in enumerate(p):
        if j in [3,4]:
            gap.append(noise(df[j]))
            continue
        if not any(r1):gap.append('(.lit 0)');continue
        gap.append('(pert140 '+' '.join(noise(s0-base(s0)) if i!=1 else emitq(s0/4) for i,s0 in enumerate(r1))+')')
    vals=[pert([base(s0) if i!=1 else zero for i,s0 in enumerate(r1)]) for r1 in p[:3]]
    return '(.add (err139\n    '+'\n    '.join(gap)+')\n    (deltaW4a\n    '+'\n    '.join(vals)+'))'
for tag,(raw,tgt,res) in data.items():
    s+=named('in'+tag,src(tag))
    s+=named('out'+tag,emitq(4*tgt))
    s+=named('gap'+tag,gap(res))
    s+=named('cmp'+tag,'cmp138 1 '+inp(tag)+' '+ob(tag)+' gap'+tag+'W4a')
emit('Forms',s+end)
for gp in ['CHD','G','QJ','RK','TLY']:
    s=prefix.replace('Assembly141','FormsW4a')
    for tag in gp:
        s+='theorem test'+tag+'W4a : check138 2 1 cmp'+tag+'W4a = true := by decide +kernel\n'
        if tag in 'DJKY':
            s+='theorem good'+tag+'W4a : good131 '+ob(dict(zip('DJKY','CQRL'))[tag])+' = true := by decide +kernel\n'
    emit('Test'+gp,s+end)

s=prefix.replace('Assembly141','FormsW4a')
s+="""
noncomputable def forceW4a : Form65 :=
  .mul (.mul (.atom 2) (.atom 10))
    (.add (.mul (.lit 2) (.atom 11)) (.mul (.atom 0)
      (.add (.mul (.lit 6) (.atom 4)) (.mul (.lit (-2)) (.atom 5)))))
noncomputable def adsW4a : Form65 := .mul (.atom 2) (.atom 10)
noncomputable def adsWW4a : Form65 := .mul adsW4a (.atom 11)
noncomputable def monW4a : Form65 :=
  .mul (.mul (.atom 9) (.atom 9)) (.atom 13)
noncomputable def onFaceW4a (m n : ℤ) (p : Form65) : Form65 :=
  .mul (.mul (.lit 432) (.atom 2))
    (.add (.mul (.lit m) varM139)
      (.add (.mul (.lit n) varN139) (.mul (.mul (.lit 4) monW4a) p)))
noncomputable def remainW4a (p q r t u v : Form65) : Form65 :=
  .mul (.atom 13) (combine140 p q r t u v)
"""
F0=a*d*(2*w+I*(6*lam-2*pr[0]))
choices=[
 [(-4*a*d*(a*d+w)*F0,'(.mul (.lit (-4)) (.mul adsW4a (.mul (.add adsW4a (.atom 11)) forceW4a)))'),
 (8*a*d*(a*d+w)*F0,'(.mul (.lit 8) (.mul adsW4a (.mul (.add adsW4a (.atom 11)) forceW4a)))')],
 [((18*a*d*w-2*F0)*F0,'(.mul (.add (.mul (.lit 18) adsWW4a) (.mul (.lit (-2)) forceW4a)) forceW4a)'),
 ((-40*a*d*w+5*F0)*F0,'(.mul (.add (.mul (.lit (-40)) adsWW4a) (.mul (.lit 5) forceW4a)) forceW4a)')]]
blocks=[[x-f*F0,v+f*F0,u-f*F0],[x,v,2*u+f*F0]]
for j0 in [0,1]:
    for tag,i0,p0t in zip('XVB',[x,v,u],blocks[j0]):
        hp=emitq(p0t.diff(i0))
        coeff0=((p0t-p0t.diff(i0)*i0)*inv(f))
        assert coeff0 in [zero,F0,-F0]
        pc=['(.lit 0)','forceW4a','(.mul (.lit (-1)) forceW4a)'][[zero,F0,-F0].index(coeff0)]
        s+=named('shift'+tag+str(j0),'(.add (.mul '+hp+' core'+tag+'140) (.mul (.atom 9) '+pc+'))')
    for j1,tag in enumerate('LY'):
        val,term=choices[j0][j1]
        q0=bb[j1]-val*f**2*432*a
        factors=[]
        for i0,p0t in zip([x,v,u],blocks[j0]):
            idx=R.gens.index(i0)
            r0=zero
            while q0.diff(i0):
                top=R.from_dict({m:c for m,c in q0.items() if m[idx]})
                tr=top*inv(i0*p0t.diff(i0))
                q0-=p0t*tr
                r0+=tr
            factors.append(pert([4*r0.diff(f),zero,4*r0.diff(x),4*r0.diff(v),4*r0.diff(u)]))
        assert not q0,q0
        tt=tag+str(j0)
        s+=named('face'+tt,'onFaceW4a '+['16 12','(-36) (-28)'][j1]+' '+term)
        s+=named('diff'+tt,'remainW4a\n    '+'\n    '.join('shift'+k+str(j0)+'W4a' for k in 'XVB')+'\n    '+'\n    '.join(factors))
        s+=named('testFace'+tt,'cmp138 1 '+ob(tag)+' face'+tt+'W4a diff'+tt+'W4a')
emit('Center',s+end)
s=prefix.replace('Assembly141','CenterW4a')
for tt in ['L0','Y0','L1','Y1']:
    s+='theorem signed'+tt+'W4a : check138 2 1 testFace'+tt+'W4a = true := by decide +kernel\n'
emit('Signed',s+end)
