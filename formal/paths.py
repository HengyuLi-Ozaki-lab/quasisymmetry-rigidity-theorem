"""Check two different traversals of the Lean proof dependency graph.
Usage: python3 -B paths.py logs/original [fully qualified declaration name].
Arrows are kernel dependency edges, including Lean's structural edges for
inductive families, constructors and recursors. They are not module imports.
"""
from pathlib import Path
import sys,collections,json
from collections import Counter
def require(test,msg):
 if not test:raise ValueError(msg)
def main(args=None):
 if args is None:args=sys.argv[1:]
 d=Path(args[0])
 here=Path(__file__).resolve().parent
 mods=json.loads((here/'clean/graph.json').read_text())
 ref={}
 with (d/'dependencies.tsv').open() as f:
  for ln in f:
   m,name,n=ln.rstrip('\n').split('\t')
   require(name not in ref,('nonunique printed name',name))
   ref[name]=(m,int(n))
 names=[]
 used=Counter()
 types=Counter()
 projTypes=Counter()
 pred={0:-1}
 depth={0:0}
 edges=0
 with (d/'edges.tsv').open() as f:
  for i,ln in enumerate(f):
   idx,m,kind,name,col=ln.rstrip('\n').split('\t')
   require(i==int(idx) and i in pred,('BFS',idx))
   neighbors=list(map(int,col.split()))
   require(len(neighbors)==len(set(neighbors)),name)
   require(ref.pop(name,None)==(m,len(neighbors)),('DFS vs BFS',i,m,name,len(neighbors)))
   names.append((m,name))
   used[m]+=1;types[kind]+=1
   if m in mods:projTypes[kind]+=1
   edges+=len(neighbors)
   for j in neighbors:
    if j not in pred:pred[j]=i;depth[j]=depth[i]+1
    require(depth[j]<=depth[i]+1,(i,j))
 require(not ref and len(pred)==len(names) and names[0]==('Witness197','QSR.Integration.conjectureA'),'closure')
 require(all(used[m]==entry['used'] for m,entry in mods.items()),'counts vs graph')
 require(types['axiom']==3 and projTypes['axiom']==0,'axioms')
 print('PASS equal vertex sets, module and outdegree for each vertex, proof root, BFS distances')
 print('reachable declarations',len(names),'references',edges,'modules',len(used),'max BFS distance',max(depth.values()))
 print('including external Lean and mathlib',dict(types))
 print('project declarations',sum(projTypes.values()),dict(projTypes),'from modules',sum(n in mods for n in used))
 print('Imported project modules contributing no reachable declaration',sum(used[n]==0 for n in mods))
 queries=args[1:] or ['QSR.Target.ConjectureA','QSR.Integration.witness197',
                         'QSR.Integration.witness172','QSR.Integration.witness170',
                         'QSR.Integration.no_four158','QSR.Integration.not_radial93',
                         'QSR.Integration.not_line82','QSR.Integration.not_rotating81',
                         'QSR.Integration.Ord.AxisField.Lower.SlowUa.bezout0',
                         'QSR.Integration.Ord.AxisField.Lower.SlowUa.bezout1',
                         'QSR.DC.Rate.circular_output','QSR.Target.killing_output_axis_is_circle']
 wanted={n for n in queries}
 for i,(m,name) in enumerate(names):
  if name in wanted:
   print('\nPATH',name,depth[i])
   chain=[]
   while i>=0:
    m,n=names[i]
    chain.append((n,mods.get(m,{}).get('source',m)))
    i=pred[i]
   for n,file in reversed(chain):print(' ',n,'in',file)
   wanted.remove(name)
 require(not wanted,('declaration not used',sorted(wanted)))
if __name__=='__main__':main()
