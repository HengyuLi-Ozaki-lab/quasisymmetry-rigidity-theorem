from Snaps import *
exec(Path('../W2s/GenTables.py').read_text().split('r,d,h,f=sources()')[0])
code=readfile('../W2s/Tables2s.lean')
raw=packed(code,'f2s')
q=sorted(raw,key=lambda m:tuple(reversed(m)))
bounds=[0,260,470,630,790,970,1100,1160,1250,1380,1450,1510,1567]
def tree(fn,L):
 if len(L)==1:return L[0]
 a,b=tree(fn,L[:len(L)//2]),tree(fn,L[len(L)//2:])
 return f'({fn} {a} {b})'
parts=[]
for k,(lo,hi) in enumerate(zip(bounds,bounds[1:])):
 block={m:raw[m]for m in q[lo:hi]}
 dim=shape(block,9)
 expected=literal(normalized(block,9,3,1),dim)
 initial=pack(block,19,3,1).split(',',4)[4][:-1]
 tag=f'Slice{k}U'
 out(tag+'.lean','import Join2u\n'+hdr+f"""
noncomputable def old{k} : Raw := {initial}
noncomputable def new{k} : Data := {expected}

theorem slice{k} : Part old{k} new{k} := by
  apply part
  decide +kernel
"""+end)
 parts.append(tag)
def seq(fn,lab):return tree(fn,[lab+str(j) for j in range(len(parts))])
out('AllF2u.lean',''.join('import '+n+'\n' for n in parts)+hdr+f"""
noncomputable def sourceF := {seq('cat','old')}
noncomputable def destF := {seq('Data.plus','new')}

theorem source_eq : sourceF = f2s.p := by
  apply matchesRawU_spec
  decide +kernel

theorem dest_eq : destF = rowF := by
  apply matchesU_spec
  decide +kernel

theorem fullF : Part f2s.p rowF := by
  rw [←source_eq,←dest_eq]
  intro O ν
  exact {seq('Part.join','slice')}
"""+end)
