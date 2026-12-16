"""Produce and check a small list of waypoints in the actual proof term.
Use "python3 -B catalog.py prepare" to write Milestones.lean. Otherwise pass
a directory containing the Inventory data and the Milestones stdout.
"""
from pathlib import Path
import hashlib,json,sys,re
ROOT=Path(__file__).resolve().parent
def name(n):return n if n.startswith('QSR.') else 'QSR.Integration.'+n
entries=list(map(name,[
 'QSR.Target.killing_output_axis_is_circle',
 'QSR.DC.Rate.circular_output',
 'output_iff_round',
 'nonround_six',
 'Ord.Lead.nonround_free',
 'Ord.nonround_seven',
 'nonround_iff_measured',
 'counterexample_iff_field',
 'field_iff_general66',
 'conjectureA_iff_exclusions80',
 'not_rotating81',
 'not_line82',
 'not_radial93',
 'no_four158',
 'witness170',
 'witness172',
 'witness192',
 'witness196',
 'reject196',
 'witness197',
 'conjectureA']))
aux=list(map(name,[
 'QSR.DC.Rate.all_fronts','Ord.Lead.Perm.Body.FiveJet.no_permanent',
 'Ord.Lead.Perm.Body.FiveJet.verified20','Ord.AxisField.Fast.measured_three_bound',
 'field_iff_general80','counterexample_iff_general80','conjectureA_iff_exclusion172',
 'Data179.noRate','Data179.noThird','Data179.noQuick',
 'Ord.AxisField.Lower.SlowUa.bezout0','Ord.AxisField.Lower.SlowUa.bezout1']))
defs=list(map(name,[
 'QSR.Target.ConjectureA','QSR.AxisData.Round','QSR.Target.ClosedRotationOutput',
 'Mark','Remaining','Ready','Mark.Sections','Mark.CorrectRows',
 'Pivot.Ordinary','Pivot.PinneyCase','Ord.Obstruction','Ord.Seven','MarkedFailure',
 'Ord.AxisField.MeasuredFiber','Ord.AxisField.Alternatives','Ord.AxisField.RadialBound',
 'Ord.AxisField.FieldRows','FieldFailure','Ord.AxisField.intrinsic',
 'CenterFailure66','Ord.AxisField.Lower.Selected80','CenterFailure80','Witness80','Exclusions80',
 'Data179','Bundle191','Site195','Signs196','Local196']))
def lean_text():
 s='''import Witness197

/- The 21 waypoints of SPINE.md and supporting declarations. All are
   references in the final proof. The printouts are for inspection only. -/
set_option pp.fullNames true
set_option pp.maxSteps 500000
'''
 for i,n in enumerate(entries+aux):
  tag='S%02i'%(i+1) if i<len(entries) else 'support'
  s+=f'\n-- {tag}\n#check @{n}\n#print axioms {n}\n'
 for n in defs:s+=f'\n#print {n}\n'
 s+='\n-- Foundational inductives used in the handwritten axiom signatures.\n#print Eq\n#print Nonempty\n#print Iff\n'
 return s
def inspect(d):
 import verify
 src=ROOT/'Milestones.lean'
 verify.check(src.read_text()==lean_text(),'Milestones mismatch')
 graph=json.loads((ROOT/'clean/graph.json').read_text())
 records={n:(m,int(k)) for m,n,k in (l.split('\t') for l in (d/'dependencies.tsv').read_text().splitlines())}
 for n in entries+aux+defs:
  verify.check(n in records,'not reached: '+n)
  m,k=records[n]
  verify.check(m in graph,m)
  if n in entries:print('S%02d'%(entries.index(n)+1),n,graph[m]['source'],'direct refs',k)
 print('PASS all',len(entries),'statements,',len(aux),'supporting results and',len(defs),'definitions reached')
 if (d/'milestones.txt').exists():
  tx=(d/'milestones.txt').read_text()
  verify.axiom_check(tx,set(entries+aux))
  verify.check(tx.rstrip().endswith('exit 0'),'no catalog exit')
  print('source',hashlib.sha256(src.read_bytes()).hexdigest())
if __name__=='__main__':
 if sys.argv[1]=='prepare':(ROOT/'Milestones.lean').write_text(lean_text())
 else:inspect(Path(sys.argv[1]))
