from ExactW4d import *
prefix=Path('Header.txt').read_text()
end='\nend Drift4d\nend QSR.Integration.Ord.AxisField.Lower\n'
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
def named(k,q):return 'noncomputable def '+k+' : Form65 :=\n  '+q+'\n'
def write(k,s):
    p=Path(k+'W4d.lean')
    if '--check' in sys.argv: assert p.read_text()==s
    else:p.write_text(s)
    print(k,len(s),flush=True)
s=prefix+''.join(named(k,emitq(h)) for k,h in [('corrF',Fz),('corrX',Xz),('corrZ',Zz),('corrP',Pz),
    ('nf',NF),('nl',NL),('nu',NU),('ku',Kf)])
s+="""
noncomputable def neg (a : Form65) : Form65 := .mul (.lit (-1)) a
noncomputable def sub (a b : Form65) : Form65 := .add a (neg b)
noncomputable def xi : Form65 := .mul (.atom 1) (.add coreX140 coreV140)
noncomputable def zc : Form65 := .mul (.atom 1) coreX140
noncomputable def pc : Form65 := coreP140
noncomputable def push (a b : Form65) : Form65 := .add a (.mul (.atom 13) b)
noncomputable def obs : Form65 :=
  push (neg (.mul pc (.add (.mul (.add (.lit 2) zc) xi)
    (.mul zc (sub (.add (.lit 1) zc) pc))))) corrF
noncomputable def velX : Form65 :=
  push (neg (.mul (.add (.lit 1) (.add (.mul (.lit 2) pc) zc)) xi)) corrX
noncomputable def velZ : Form65 :=
  push (neg (.add xi (.mul zc (.add (.lit 1) (.add pc zc))))) corrZ
noncomputable def velP : Form65 :=
  push (neg (.mul (.add (.lit 1) (.add pc (.add zc xi))) pc)) corrP

noncomputable def plus : Form65 := .add (.mul (.lit 3) (diff131 drive131 fullP133)) fullH133
noncomputable def minus : Form65 := sub (.mul (.lit 3) (diff131 drive131 fullP133)) fullH133
noncomputable def checkObs : Form65 :=
  sub (.mul (.mul (.lit 36) (.atom 2)) obs)
    (.mul (.atom 1) (sub (.mul (.lit 3) fullG133)
      (.add (.mul nf plus) (.add (.mul nl minus) (.mul nu fullP133)))))
noncomputable def checkVel (x y k : Form65) : Form65 :=
  sub (.mul (.lit 6) (sub (diff131 drive131 x) y))
    (.mul (.atom 1) (.add plus (.mul k fullP133)))
noncomputable def checkZ : Form65 :=
  sub (sub (diff131 drive131 zc) velZ) (.mul (.atom 1) fullP133)
"""
if __name__=='__main__':write('Forms',s+end)
if __name__=='__main__':
  s=prefix.replace('JointCases150','FormsW4d')
  write('CheckObs',s+'theorem okObs : exact133 checkObs = true := by decide +kernel\n'+end)
  write('CheckFlow',s+"""
theorem okVelX : exact133 (checkVel xi velX (.add ku (.lit 6))) = true := by decide +kernel
theorem okVelP : exact133 (checkVel pc velP ku) = true := by decide +kernel
theorem okVelZ : exact133 checkZ = true := by decide +kernel
theorem goodP : good131 fullP133 = true := by decide +kernel
theorem goodX : good131 xi = true := by decide +kernel
theorem goodZ : good131 zc = true := by decide +kernel
theorem goodPc : good131 pc = true := by decide +kernel
"""+end)
