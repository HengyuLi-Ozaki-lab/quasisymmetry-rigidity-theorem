"""Generate the finite Y^3 DAG from A55, retaining its exact prefix and theorems."""
from pathlib import Path
import sys, json, re, hashlib
root = Path(__file__).resolve().parent
old = root.parent/'A55'
prefix = (old/'LeftGen55.py').read_text().split("file='LeftNodes55.lean'")[0]
def change(a,b):
    global prefix
    assert prefix.count(a)==1,a
    prefix=prefix.replace(a,b)
change("+(sym(12+i) if n==3 and i<=3 else Z)+Z",
       "+(sym(12+i) if n==3 and i<=3 else Z)+(sym(36+i) if n==4 and i<=4 else Z)")
change("def radialgoal(n,i):return K0/T if (n,i)==(3,1) else Z",
       """def radialgoal(n,i):
    if n==4 and 1<=i<=3:return curlgoal(2,i-1)/(numeral(4)-nat(i))
    return K0/T if (n,i)==(3,1) else Z""")
change("else f'({W}.three {J2})'","else (f'({W}.three {J2})' if d==3 else f'({W}.four {J2} {J3})')")
change("P=f'(pos {A} {p} (emptyPos 3))'","q='(emptyPos 3)' if d<4 else J3\n    P=f'(pos {A} {p} {q})'")
change("J=J2 if d==2 else J3","J=J2 if d==2 else (J3 if d==3 else f'(jet4 {F} {W})')")
change("if n==2 and d==3 and i<=2:return second[i]",
       "if n==2 and d>=3 and i<=2:return second[i]\n        if n==3 and d==4 and i<=3:return s3[i]")
change("    v[0]=save","    if d<4:v[0]=save")
change("range(d) if i!=1}","range(d) if i!=1 and (d<4 or i==3)}")
change("_,RR,_=layer(3,s2,frame)","s3,RR,_=layer(3,s2,frame)")
exec(prefix)
assert list(dag)==[tuple(v) for v in json.loads((old/'LeftData.json').read_text())]
oldN,oldNames=len(dag),set(steps)
g='FourthN'
_,rows,_=layer(4,s2,frame)
out=rows[3].n
need=set()
def visit(name):
    if name in need:return
    need.add(name)
    if name in oldNames:return
    for child in re.findall(r'\((\w+) h r\)',steps[name][3]):
        if child in steps:visit(child)
visit("row4_3")
print('nodes',oldN,'+',len(dag)-oldN,'top',out,'reused',len(need&oldNames),'new proofs',len(need-oldNames))
head=head.replace("Lower.Left","Lower.FourN")
end=end.replace("Lower.Left","Lower.FourN")
core=(old/'LeftCore55.lean').read_text().replace('import Free55','import ReadW0n').replace('Lower.Left','Lower.FourN').replace("read55","readW0n").replace("symbol55","symbolW0n")
core=core[:core.index("theorem expand00")]+''.join(f'''theorem expand{n}{i} : conv f v w {n} {i} =
    '''+' +\n    '.join('('+' + '.join(f'f (v {a} {b}) (w {n-a} {i-b})' for b in range(i+1))+')' for a in range(n+1))+''' := by
  simp [conv, Finset.sum_range_succ]
''' for n in range(5) for i in range(5) if n==4 or i==4) + '''end

theorem reuse {x : K} {t : Term55} (p : Left.Matches h r x t)
    (ht : prior t = true) : Matches h r x t :=
  ⟨p.value.trans (conserve h r t ht).symm⟩

end QSR.Integration.Ord.AxisField.Lower.FourN
'''
emit('CoreW0n.lean',core)
def ref(n):return 'Left.L'+str(n) if n<oldN else 'N'+str(n)
e='import ReadW0n\n\nnoncomputable section\nnamespace QSR.Integration.Ord.AxisField.Lower\nnamespace FourN\n'
for op,*args in list(dag)[oldN:]:
    txt=' '.join([str(a) if op in ('atom','lit') or (op=='pow' and i==1) else ref(a) for i,a in enumerate(args)])
    e+=f'noncomputable def {ref(dag[op,*args])} : Term55 := .{op} {txt}\n'
e+='end FourN\nnoncomputable def rawF2W0n : Term55 := FourN.'+ref(out)+'\nend QSR.Integration.Ord.AxisField.Lower\n'
emit('NodesW0n.lean',e)
emit('DataW0n.json',json.dumps(list(dag),separators=(',',':'))+'\n')
head=head.replace("aK vK rK sK tK wK","Left.aK Left.vK Left.rK Left.sK Left.tK Left.wK")
e='import CoreW0n\nimport NodesW0n\n'+head+'\n'
for key,(part,term,idn,proof) in steps.items():
    if key not in need&oldNames:continue
    e+=f'theorem {key} : Matches h r ({term}) {ref(idn)} :=\n  reuse h r (Left.{key} h r) (by decide +kernel)\n\n'
emit('ReuseW0n.lean',e+end)
e='import ReuseW0n\n'+head+'\n'
for key,(part,term,idn,proof) in steps.items():
    if key not in need-oldNames:continue
    proof=re.sub(r'\(expand([0-3][0-3]) ',r'(Left.expand\1 ',proof)
    e+=f'theorem {key} : Matches h r ({term}) {ref(idn)} :=\n  {proof}\n\n'
emit('FourthW0n.lean',e+end)
