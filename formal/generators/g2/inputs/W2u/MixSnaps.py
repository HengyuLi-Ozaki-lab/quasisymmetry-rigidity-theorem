from Snaps import *
from Check import E,L
src=readfile('../W1u/Rows0U.lean')
code=readfile('../W2s/Tables2s.lean')
qs=json.loads(readfile('../W2s/factors.json'))
def tree(fn,L):
 if len(L)==1:return L[0]
 a,b=tree(fn,L[:len(L)//2]),tree(fn,L[len(L)//2:])
 return f'({fn} {a} {b})'
titles=[]
net=None
dim=None
for lab,tag,depth in zip(['dU0','dU1','h2s','f2s'],'RDHF',[4,5,5,9]):
 f=src if depth<=5 and tag!='H' else code
 raw=packed(f,lab)
 sh=shape(raw,depth)
 _,d,den=map(int,re.search('def '+lab+r' : Data := ⟨true,(\d+),(\d+),(\d+),',f).groups())
 p=normalized(raw,depth,d,den)
 if tag=='F':
    net=256*z**5*p-net
    dim=dim+(sh*D(5,0,1))
    print('NET',len(net),dim.b,dim.d,dim.s)
    out('Net2u.lean',''.join('import Mix'+t+'2u\n' for t in 'RDH')+hdr+f"""
noncomputable def residue : Data := {literal(net,dim)}
noncomputable def rhs : Data :=
  (((Data.lit 256).mul ((Data.atom 4).power 5)).mul rowF).plus
    ((((Data.lit 144).mul mixR).plus (((Data.lit 72).mul mixD).plus mixH)).neg)

theorem merge : rhs = residue := by
  apply matchesU_spec
  decide +kernel
"""+end)
    break
 mult=multiplier(qs[tag])
 chunks=[]
 agg=None
 y=L()
 for i in range(5):
    name=tag+str(i)
    q=L({(0,*m[1:]):v for m,v in mult.items() if m[0]==i})*z**5
    c=D(48,5,math.lcm(*(Q(v*Q(2)**m[3]).denominator for m,v in q.items())))
    m=sh*c*D(i,0,1)
    result=p*E**i*q
    print('TEST',name)
    chunks.append(f"""
noncomputable def q{name} : Data := {literal(q,c)}
noncomputable def a{name} : Data := {literal(result,m)}
theorem mix{name} : Product row{tag} a{name} := by
  apply product _ q{name} {i}
  · decide +kernel
  · decide +kernel
""")
    y+=result
    agg=m if agg is None else agg+m
 scaled=dict(R=144,D=72,H=1)[tag]*y
 net=scaled if net is None else net+scaled
 dim=agg if dim is None else dim+agg
 def seq(fn,lab):return tree(fn,[lab+tag+str(i) for i in range(5)])
 out('Mix'+tag+'2u.lean','import Mix2u\n'+hdr+''.join(chunks)+f"""
noncomputable def mix{tag} : Data := {literal(y,agg)}
theorem verify{tag} : Product row{tag} mix{tag} := by
  have eq : {seq('Data.plus','a')} = mix{tag} := by
    apply matchesU_spec
    decide +kernel
  rw [←eq]
  intro O σ x
  exact {seq('Product.join','mix')}
"""+end)

