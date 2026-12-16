"""Supplementary *text* checks on the exact import graph, not a kernel."""
from pathlib import Path
import hashlib, re,sys,json,collections,os
root=Path(sys.argv[1])
g=json.loads((root/'graph.json').read_text())
pat=re.compile(rb'\b(sorry|admit|axiom|sorryAx|native_decide|partial|unsafe|ofReduceBool|ofReduceNat|mkSorry|nativeReduce|compiler_ignore|kernel_ignore|skipKernelTC|trustCompiler|declare_syntax_cat|addDecl|run_tac|run_cmd|run_elab|extern|initialize|implemented_by|macro|macro_rules|elab)\b|decide\s*\+native|set_option\s+\S*(?:[Kk]ernel|[Tt]rust)\S*\s')
# Inspect all lines containing a candidate, including possible matches in comments.
# For the few files with hits, remove comments with a second nesting-aware pass.
def uncomment(t):
 stack=0
 in_string=False
 i=0
 b=bytearray(t)
 while i<len(t):
  p=t[i:i+2]
  if stack:
   if p==b'/-':stack+=1
   if p==b'-/':stack-=1
   j=i+(2 if p in (b'/-',b'-/') else 1)
   for k in range(i,j):
    if b[k]!=10:b[k]=32
   i=j
  elif in_string:
   if t[i]==92:i+=2;continue
   if t[i]==34:in_string=False
   i+=1
  elif p==b'--':
   q=t.find(b'\n',i)
   if q==-1:q=len(t)
   b[i:q]=b' '*(q-i);i=q
  elif p==b'/-':
   stack=1;b[i:i+2]=b'  ';i+=2
  else:
   if t[i]==34:in_string=True
   i+=1
 assert not stack and not in_string
 return bytes(b)
def sha(a):return hashlib.sha256(a).hexdigest()
def need(v,why):
 if not v:raise ValueError(why)
hits=[]
tactics=[]
counts=collections.Counter()
for k,d in g.items():
 p=root/'src'/(k.replace('.','/')+'.lean')
 s=p.read_bytes()
 need(sha(s)==d['sha256'],p)
 counts['source files']+=1
 counts['bytes']+=len(s)
 counts['decide +kernel spellings']+=s.count(b'decide +kernel')
 if not pat.search(s):continue
 u=uncomment(s)
 for m in pat.finditer(s):
  pos=m.start()
  lineno=s.count(b'\n',0,pos)+1
  key=m[0].decode()
  code=u[pos:m.end()]==m[0]
  print(k,lineno,key,'in code' if code else 'in comment')
  if not code:continue
  if key=='elab':
   tactics.append(k)
   for z in s.decode().splitlines():
    if any(a in z for a in ['elab "','let empty ←','let pf :=','g.assign pf']):print(' ',z)
   continue
  hits.append((k,lineno,key))
need(set(tactics)==set('Aligned13 Cached13 FifthSparse Merged13 Ordered13 SparseTactic'.split()),tactics)
print('counts',dict(counts))
print('tactic modules',tactics)
need(not hits,hits)
print('PASS text scan of staged sources; no banned spellings in code')
