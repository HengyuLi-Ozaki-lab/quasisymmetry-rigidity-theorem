"""Reconstruct the W0 large files before the terminal, using copied original programs only."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import json, sys, os, platform, shutil, subprocess, time, shlex
import sympy
here=Path(__file__).resolve().parent
tree=here.parents[1]/'clean'
sources=here/'inputs'
inputs={p.relative_to(sources).as_posix():p for p in sources.rglob('*') if p.is_file()}
middle={
 'A55/LeftData.json':'3adfbd0d83e89e80447d0855338e6632df647dfeffccacf568132feb693468a3',
 'W0n/DataW0n.json':'585df6db496d035b2454a6020dd7762e55aa64cf621a49befc7f3ed684c64468',
 'W0q/DataW0q.json':'c264860faad82e598d91ba341c0fbd2c4e5dc5f9421c29fc6ac7b92ae7f8dbc6',
 'W0Jt/logs/integer.json':'a9cd9b695e5f56e18c680359d7b85eb1391de5970c67a3ad5ec5e5e71b5a9d6f',
 'W0Ha/coeff_a.json':'f9986c04f73ed784e450ed1f09f2ec6a8a7ad7db7643ca1a7d26f26915f0e510',
 'W0Ha/coeff_b.json':'5a04ac83013ecae64d8f17784ef6c237ce20a90545aa80a238444a55ccbad607'}
def h(f):return sha256(f.read_bytes()).hexdigest()
def verify():
 if sys.flags.optimize:raise ValueError('Do not turn off assertions')
 print('Python',platform.python_version(),sys.executable,'SymPy',sympy.__version__,flush=True)
 graph=json.loads((tree/'graph.json').read_text())
 selected={k:v for k,v in graph.items() if Path(v['source']).parent.name in {'W0n','W0q','W0Gm','W0Jt','W0Ha'}
           and (tree/'src'/(k+'.lean')).stat().st_size>=262144}
 assert len(selected)==7 and len(inputs)==29 and not set(inputs)&set(middle)
 assert not {Path(v['source']).name for v in selected.values()} & {p.name for p in inputs.values()}
 with TemporaryDirectory(dir=here) as t:
  wd=Path(t)
  for k,p in sorted(inputs.items()):
   print('input',h(p),k)
   assert p.is_file() and not p.is_symlink()
   (wd/k).parent.mkdir(parents=True,exist_ok=True)
   shutil.copyfile(p,wd/k)
  (wd/'W0Jt/logs').mkdir(exist_ok=True)
  def run(folder,*args):
   env=dict(os.environ)
   for k in ['PYTHONPATH','PYTHONHOME','PYTHONOPTIMIZE','LEAN_PATH','LEAN_SRC_PATH']:env.pop(k,None)
   env.update(OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',PYTHONDONTWRITEBYTECODE='1')
   if folder=='W0Gm':
    env['PYTHONPATH']=os.pathsep.join(str(wd/k) for k in ('W0Gd','W1ab','W1aa','W1z','W1t'))
   t0=time.monotonic()
   cmd=[sys.executable,'-B',*args]
   print(folder,'$',shlex.join(cmd),flush=True)
   cp=subprocess.run(cmd,cwd=wd/folder,env=env)
   print('exit',cp.returncode,'seconds',round(time.monotonic()-t0,3),flush=True)
   cp.check_returncode()
  run('A55','LeftGen55.py')
  run('W0n','GenW0n.py')
  run('W0q','TreeW0q.py')
  run('W0Gm','jet.py','--write')
  run('W0Jt','integer.py')
  run('W0Jt','formal.py','--write')
  run('W0Ha','solve.py','--write')
  run('W0Ha','emit.py')
  for k,v in middle.items():
   assert h(wd/k)==v,k
   print('intermediate',v,k)
  for k,v in selected.items():
   f=wd/Path(v['source']).parent.name/(k+'.lean')
   assert f.read_bytes()==(tree/'src'/f.name).read_bytes() and h(f)==v['sha256'],k
   print('MATCH',h(f),k)
 print('PASS W0 preterminal 7 source files')
if __name__=='__main__': verify()
