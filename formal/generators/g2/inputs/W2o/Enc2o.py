from pathlib import Path
import sys,re
here=Path(__file__).resolve().parent
def write(name,src):
 f=here/(name+'.lean')
 if '--write' in sys.argv:f.write_text(src)
 assert f.read_text()==src
def fresh(s):
 return re.sub(r'\b(price|tally|score|height|high|block|Plan|compute|inspectPlan|Scaled|high_cap)\b',r'\g<1>2o',s)
def transfer(src):
 s=Path('../W1t/'+src+'T1.lean').read_text().replace('CutT1','Cut2o')
 if src=='Cut':
  s=s[:s.index('  if i=0 then')]+'''  if i=0 then 1 else if 17 ≤ i ∧ i ≤ 22 then 2*(i-16)+1 else if 23 ≤ i ∧ i ≤ 28 then 2*(i-22) else
  if i=34 then 15 else if i=35 then 14 else if 42 ≤ i ∧ i < 52 then 2*(i-41) else 2*(i-51)
'''+s[s.index('\nnoncomputable def tally'):]
  s=s.replace('let t := 8+','let t := 7+')
 write(src+'2o',fresh(s))
transfer('Cut')
transfer('Bound')
s=Path('../W1t/encode.py').read_text()
s=s.replace("here.parents[2]/'experiments/review13/lean_review/fused.json'","here/'head2o.json'")
s=s.replace('int(s[1:])+1 if s.startswith(\'L\') else max(int(s[1:])-2,0)','2*(int(s[1:])+1) if s.startswith(\'L\') else 2*(int(s[1:])+1)')
s=s.replace('T1','2o').replace('288*','72*')
s=s.replace("    path=here/(name+'.lean')","    path=here/'pending/Kernel2o.lean.in' if name=='Kernel2o' else here/(name+'.lean')")
s=s.replace("out+='noncomputable def rhs2o : Term55 := '+poly(d['head'])+'\\n'",'''sz=40
    entries=[]
    for j in range(0,len(d['head']),sz):
        ident='chunk2o_'+str(j//sz)
        out+='noncomputable def '+ident+' : Term55 := '+poly(d['head'][j:j+sz])+'\\n'
        entries.append(ident)
    out+='noncomputable def rhs2o : Term55 := '+balanced('.add',entries)+'\\n' ''')
s=s.replace(': Plan :=',': Plan2o :=').replace(': inspectPlan ',': inspectPlan2o ')
exec(compile(s,'encoder','exec'),globals())
