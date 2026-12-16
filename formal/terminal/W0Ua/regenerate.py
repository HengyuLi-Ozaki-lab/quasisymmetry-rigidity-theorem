"""Regenerate the terminal scripts in a separate directory and compare bytes."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import subprocess,sys,shutil,platform,os,sympy
base=Path(__file__).resolve().parent
def digest(f):return sha256(f.read_bytes()).hexdigest()
print('Python',platform.python_version(),sys.executable,'SymPy',sympy.__version__,flush=True)
with TemporaryDirectory(dir=base) as t:
 parent=Path(t)
 wd=parent/base.name
 (wd/'logs').mkdir(parents=True)
 copies=[base/name for name in ['slow.py','high.py','terminal.py','bez.py','kernel.py']]
 copies+=[base.parent/k for k in ['W0Hb/formulas.py','W0au/Defs0au.lean','W0Tp/DefsTP.lean']]
 for tag in 'RJH':
  for j in range(8 if tag=='H' else 9):
   copies.append(base.parent/('W0Ge' if j<3 else 'W0Gf')/'logs'/f'{tag}{j}.txt')
 for f in copies:
  g=parent/f.relative_to(base.parent)
  g.parent.mkdir(parents=True,exist_ok=True)
  shutil.copyfile(f,g)
  print('input',digest(f),f.relative_to(base.parent))
 for command in ['high.py','terminal.py --write','bez.py 0 1 16 solve','bez.py 1 1 16 solve','kernel.py --write']:
  print('$',sys.executable,'-B',command,flush=True)
  r=subprocess.run([sys.executable,'-B',*command.split()],cwd=wd)
  print('exit',r.returncode,flush=True)
  r.check_returncode()
 for name in ['logs/slow0.txt','logs/slow1.txt','logs/cert0.txt','logs/cert1.txt',
              'TerminalUa.lean','Check0Ua.lean','Check1Ua.lean','End0Ua.lean','End1Ua.lean']:
  if (wd/name).read_bytes()!=(base/name).read_bytes():raise ValueError(name)
  print('MATCH',digest(wd/name),name)
 print('PASS 9 regenerated files')
