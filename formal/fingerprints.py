"""Inventory the first matching project objects without loading proof tactics."""
from pathlib import Path
import hashlib,os,sys,json
def digest(f):return hashlib.sha256(f.read_bytes()).hexdigest()
work=Path(sys.argv[1]).resolve()
graph=json.loads((work/'graph.json').read_text())
roots=list(dict.fromkeys(Path(p).resolve() for p in os.environ['LEAN_PATH'].split(':')))
hits={}
for p in roots:
 for f in p.glob('*.olean'):
  hits.setdefault(f.stem,f)
 for f in (p/'QSR').glob('**/*.olean'):
  hits.setdefault('.'.join(f.relative_to(p).with_suffix('').parts),f)
for k in graph:
 f=hits[k]
 assert f.is_file() and not f.is_symlink()
 print(k,digest(f),str(f),sep='\t')
