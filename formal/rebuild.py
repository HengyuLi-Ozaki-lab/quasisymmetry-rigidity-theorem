"""Build only from staged Lean sources, stock Lean and the pinned packages.
No project cache is on LEAN_PATH. Default run refuses any previous output.
Optional --resume checks every completed node against both artifact hashes.
"""
from pathlib import Path
import argparse,hashlib,json,subprocess as sp,os,shlex,sys,time,concurrent.futures as jobs
from datetime import datetime,timezone
from collections import defaultdict
def digest(x):
 return hashlib.sha256(x.read_bytes()).hexdigest()
def now():return datetime.now(timezone.utc).isoformat(timespec="seconds")
def need(v,msg):
 if not v:raise RuntimeError(msg)
def rel(n):return n.replace('.','/')
def tool():
 r=sp.check_output(['lean','--version'],text=True).strip()
 need('version 4.19.0,' in r, r)
 return r
def environment(work,packages):
 pkgs=Path(packages).resolve()
 pinned=json.loads((work/'lake-manifest.json').read_text())['packages']
 libs=[]
 for item in pinned:
  loc=pkgs/item['name']
  lib=loc/'.lake/build/lib/lean'
  if (loc/'.git').exists():
   r=sp.check_output(['git','-C',str(loc),'rev-parse','HEAD'],text=True).strip()
   need(r==item['rev'],(item['name'],r))
   print('pin',item['name'],r)
  else:print('no local git metadata for',item['name'],'requested',item['rev'])
  if lib.is_dir():
   need(not (lib/'QSR').exists(),lib)
   libs.append(lib)
 need(any((p/'Mathlib.olean').is_file() for p in libs),'build the pinned dependencies first')
 env=os.environ.copy()
 env['LEAN_PATH']=os.pathsep.join(str(p) for p in [work/'build',*sorted(libs)])
 return env
def main():
 a=argparse.ArgumentParser()
 a.add_argument('work',type=Path)
 a.add_argument('packages',type=Path)
 a.add_argument('--jobs',type=int,default=4)
 a.add_argument('--resume',action='store_true')
 a.add_argument('--only-check',action='store_true')
 args=a.parse_args()
 assert sys.flags.optimize==0
 work=args.work.resolve()
 build=work/'build'
 logs=work/'compile'
 src=work/'src'
 version=tool()
 print(now(),version,sys.version)
 print('command',shlex.join(sys.argv))
 graph=work/'graph.json'
 g=json.loads(graph.read_text())
 print('modules',len(g),'graph',digest(graph),'pin',digest(work/'lake-manifest.json'))
 env=environment(work,args.packages)
 print('LEAN_PATH',env['LEAN_PATH'])
 need(not any(src.rglob('*.olean')),'object under sources')
 def source(k):return src/(rel(k)+'.lean')
 def target(k):return build/(rel(k)+'.olean')
 def log(k):return logs/(k+'.txt')
 def stamp(k):return logs/(k+'.json')
 def deps(k):return g[k]['imports']
 need(set(src.rglob('*.lean'))=={source(k) for k in g},'source set changed')
 for k in g:need(digest(source(k))==g[k]['sha256'],k)
 if not args.resume and not args.only_check:
  need(not build.exists() and not logs.exists(),'not a clean tree')
  print('EMPTY project build and compile log paths verified',now())
 build.mkdir(exist_ok=True);logs.mkdir(exist_ok=True)
 print('checking existing stamps',now())
 done={}
 for k in g:
  if stamp(k).exists():
   val=json.loads(stamp(k).read_text())
   need(val['version']==version and val['source']==g[k]['sha256'] and val['lean_exit']==0 and
        val['object']==digest(target(k)) and val['log']==digest(log(k)) and
        val['deps']=={d:done[d] for d in deps(k)},('bad stamp',k))
   done[k]=val['object']
 if args.only_check:
  need(len(done)==len(g) and {target(k) for k in done}==set(build.rglob('*.olean')),'incomplete')
  print('PASS entire build digests',len(done))
  return
 print('resume',len(done),'remaining',len(g)-len(done))
 ordidx={n:i for i,n in enumerate(g)}
 remaining={n for n in g if n not in done}
 succ=defaultdict(list)
 for n in g:
  for d in deps(n):succ[d].append(n)
 weight={}
 for k in reversed(g):
  weight[k]=1+min(120,source(k).stat().st_size/35000)+max([weight[q] for q in succ[k]]+[0])
 def run(k):
  obj=target(k)
  obj.parent.mkdir(parents=True,exist_ok=True)
  cmd=['lean','-j1','-s','262144','-o',str(obj),rel(k)+'.lean']
  for item in [obj,log(k)]:
   if item.exists():
    need(args.resume,('untracked artifact',item))
    item.rename(logs/(item.name+'.before-'+str(time.time_ns())))
  t0=time.monotonic()
  with log(k).open('w') as f:
   print(now(),'cwd',src,'\n$',shlex.join(cmd),file=f,flush=True)
   res=sp.run(cmd,cwd=src,env=env,stdout=f,stderr=sp.STDOUT)
   elapsed=round(time.monotonic()-t0,3)
   print(now(),'elapsed',elapsed,'\nexit',res.returncode,file=f)
  report=log(k).read_text()
  need(res.returncode==0 and not any(t in report for t in ['declaration uses \'sorry\'','PANIC','uncaught exception','error: ']),('lean failure',k,report[-1200:]))
  need(g[k]['sha256']==digest(source(k)),('changed',k))
  cert={'version':version,'source':g[k]['sha256'],'lean_exit':res.returncode,'seconds':elapsed,
        'object':digest(obj),'log':digest(log(k)),'deps':{d:done[d] for d in deps(k)}}
  temp=stamp(k).with_suffix('.tmp')
  temp.write_text(json.dumps(cert,sort_keys=True)+'\n')
  temp.replace(stamp(k))
  return cert['object'],elapsed
 running={}
 t0=time.monotonic()
 with jobs.ThreadPoolExecutor(max_workers=args.jobs) as pool:
  while remaining or running:
   slots=args.jobs
   if (work/'workers').exists():
    ceiling=int((work/'workers').read_text().strip() or str(args.jobs))
    if ceiling==0:
     print(now(),'graceful interrupt requested, finish current modules and use --resume')
     raise SystemExit(130)
    slots=min(slots,max(1,ceiling))
   if len(running)<slots:
    possible=[k for k in remaining if all(d in done for d in deps(k))]
    possible.sort(key=lambda k:(-weight[k],ordidx[k]))
    for k in possible[:slots-len(running)]:
     remaining.remove(k)
     print(now(),'start',k,flush=True)
     running[pool.submit(run,k)]=k
   need(running,'import cycle')
   for j in jobs.wait(running,return_when=jobs.FIRST_COMPLETED).done:
    k=running.pop(j)
    done[k],dt=j.result()
    print(now(),'OK',len(done),k,dt,done[k],flush=True)
 print(now(),'PASS',len(done),'from sources in this invocation plus checked stamps; elapsed',time.monotonic()-t0)
if __name__=='__main__':main()
