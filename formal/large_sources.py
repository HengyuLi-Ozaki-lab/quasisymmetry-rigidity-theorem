"""Optional reproducibility pass for large Lean sources. Does not run Lean."""
from pathlib import Path
from hashlib import sha256
import sys, os, re, platform, subprocess, json, shlex, time
ROOT=Path(__file__).resolve().parent
TREE=ROOT/'clean'
SRC=TREE/'src'
KIT=(ROOT/'terminal').is_dir()
TERM=(ROOT/'terminal' if KIT else ROOT.parent)/'W0Ua/regenerate.py'
LIMIT=262144
COUNTS={'g0':7,'g1':71,'g2':27,'g3':10,'ua':2}
def check(b,msg):
 if not b:raise ValueError(msg)
def h(p):return sha256(p.read_bytes()).hexdigest()
def drivers():
 return {k:TERM if k=='ua' else ROOT/'generators'/k/'run.py' for k in COUNTS}
def idx():
 graph=json.loads((TREE/'graph.json').read_text())
 ls={}
 for m,v in graph.items():
  p=SRC/(m.replace('.','/')+'.lean')
  if p.stat().st_size<LIMIT:continue
  folder=Path(v['source']).parent.name
  key='ua' if folder=='W0Ua' else 'g3' if folder=='A4' or folder.startswith('W4') else 'g'+folder[1]
  check(key in COUNTS and h(p)==v['sha256'],m)
  ls[m]=(key,p.stat().st_size,v['sha256'])
 check(len(ls)==117 and len(graph)==5084,len(ls))
 for k,c in COUNTS.items():check(sum(info[0]==k for info in ls.values())==c,k)
 print('selected',len(ls),'modules',sum(n for k,n,x in ls.values()),'bytes; threshold',LIMIT,flush=True)
 return ls
def results(k,text,ls):
 done=set()
 for digest,n in re.findall(r'^MATCH ([0-9a-f]{64}) ([^\s]+)$',text,re.M):
  m=n.removesuffix('.lean')
  if k=='ua' and m not in ls:continue
  check(m in ls and ls[m][0]==k and m not in done and ls[m][2]==digest,(k,n))
  done.add(m)
 check(done=={m for m,v in ls.items() if v[0]==k},(k,len(done)))
 if k=='ua':check('PASS 9 regenerated files' in text,k)
 if k=='g0':
  for path in ('W0q/DataW0q.json','A55/LeftData.json'):
   sig=re.search(r'^intermediate ([a-f0-9]{64}) '+re.escape(path)+'$',text,re.M)
   check(sig,path)
   matches=sorted((ROOT/'generators').glob('g[123]/inputs/**/'+path))
   if path.startswith('W0q/'): check(len(matches)>=2,matches)
   for p in matches:check(h(p)==sig[1],p)
   print('intermediate matches',path,sig[1],len(matches),'copies')
 print('PASS group',k,len(done),'large sources',flush=True)
def run(ls):
 import sympy
 t=time.monotonic()
 print('Python',platform.python_version(),sys.executable,'SymPy',sympy.__version__,flush=True)
 for k,p in drivers().items():
  t0=time.monotonic()
  cmd=[sys.executable,'-B',p.name]
  print('BEGIN',k,str(p.parent),'$',shlex.join(cmd),'driver',h(p),flush=True)
  env=dict(os.environ)
  for key in ['PYTHONOPTIMIZE','PYTHONHOME','PYTHONPATH','LEAN_PATH','LEAN_SRC_PATH']:env.pop(key,None)
  env.update(PYTHONDONTWRITEBYTECODE='1',OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1')
  r=subprocess.run(cmd,cwd=p.parent,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=env,text=True)
  print(r.stdout,end='' if r.stdout.endswith('\n') else '\n')
  print('END',k,'exit',r.returncode,'s',round(time.monotonic()-t0,3),flush=True)
  r.check_returncode()
  results(k,r.stdout,ls)
 print('PASS all large sources',len(ls),'elapsed seconds',round(time.monotonic()-t,3),flush=True)
 print('This is generation using original code and given inputs. It checks no Lean term.')
def recorded(ls):
 tx=(ROOT/'logs/large.txt').read_text()
 check(tx.rstrip().endswith('exit 0') and 'PASS all large sources 117' in tx,'large source log')
 for k,p in drivers().items():
  block=tx.split('BEGIN '+k+' ')
  check(len(block)==2 and block[1].splitlines()[0].endswith('driver '+h(p)),k)
  rows=block[1].split('END '+k+' exit 0 ')
  check(len(rows)==2,k)
  results(k,rows[0],ls)
 print('PASS logged large-file comparison')
def index(ls):
 s=r"""# 大型 Lean 文件复算索引

从 `clean/graph.json` 的 5,084 项中选出所有至少 256 KiB 的 Lean 源文件，共 117 个，合计 SIZE 字节。下表按模块列出分组、原大小和 SHA-256。每个模块名链接到此次重建的实际源文件。

用 Python 3.12.2 与 SymPy 1.14.0 执行 `python -B large_sources.py --run`。命令按组在临时工作区重算，用完整内容和散列核对目标文件。可从根目录分别运行下表的命令。完整复算的[历史输出](logs/large.txt)与当前表可用 `python3 -B large_sources.py --check` 对照。后者不执行生成器。

| 组 | 命令 | 大文件 | 起点或方法 |
|---|---|---:|---|
| g0 | `python -B generators/g0/run.py` | 7 | [四阶卷积、整数消元](generators/g0/README.md)。重建的 DataW0q.json 与 g1、g2 读取的两份文件散列相同。 |
| g1 | `python -B generators/g1/run.py` | 71 | [共享算术表](generators/g1/README.md)。保留原运算及输出编码，按最后使用位置释放中间值。 |
| g2 | `python -B generators/g2/run.py` | 27 | [系数表和分块编码](generators/g2/README.md)。保留给定的整数证书等输入，未重做发现证书的搜索。 |
| g3 | `python -B generators/g3/run.py` | 10 | [A4 和第 4 支](generators/g3/README.md)。从原计算和少量模板重建。 |
| ua | `python -B TERMINAL/W0Ua/regenerate.py` | 2 | [末端九文件](logs/terminal-generation.txt)。两份核验文件达到大小门槛。 |

**证据界限。** 这些程序展示原始符号计算怎样变成部分 Lean 源文件。复跑原生成器不算两个不共享代码的计算。没有把符号搜索的正确性作为定理的前件。检验它们确实给出场方程的矛盾需要按 [验证说明](REBUILD.md) 执行完整 Lean 编译和内核重放。小于门槛的源码同样全部编译，生成索引不宣称逐一重演它们的产生过程。

| 组 | 模块 | 字节 | SHA-256 |
|---|---|---:|---|
""".replace('SIZE',f"{sum(n for k,n,x in ls.values()):,}").replace('TERMINAL','terminal' if KIT else '..')
 for m,(k,n,x) in sorted(ls.items(),key=lambda p:(p[1][0],p[0])):
  s+=f'| {k} | [{m}](clean/src/{m.replace(".","/")}.lean) | {n} | `{x}` |\n'
 return s
if __name__=='__main__':
 check(not sys.flags.optimize,'run without -O')
 check(sys.argv[1:] in [['--run'],['--check'],['--index']],'--run | --index | --check')
 ls=idx()
 if sys.argv[1]=='--run':run(ls)
 else:
  recorded(ls)
  f=ROOT/'LARGE.md'
  if sys.argv[1]=='--index':
   check(not KIT,'do not edit the kit')
   f.write_text(index(ls))
  check(f.read_text()==index(ls),'index is out of date')
  print('PASS index',h(f))
