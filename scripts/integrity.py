"""Validate the release contents and consistency of the recorded observations.

This does not run Lean. The manifest is an integrity check, not a signature.
"""
import csv, hashlib, json, sys, subprocess, re
from pathlib import Path
root=Path(__file__).resolve().parents[1]
formal=root/'formal'
records=root/'records'
sys.path.insert(0,str(formal))
import verify
def need(test,hint):
    if not test:raise RuntimeError(hint)
def sha(f):
    with f.open('rb') as h:return hashlib.file_digest(h,'sha256').hexdigest()
def local(name):
    p=root/name
    need(p.resolve().is_relative_to(root) and p.is_file() and not p.is_symlink(),name)
    return p
if not __debug__:raise RuntimeError('Run without -O')
need(sha(formal/'MANIFEST.sha256')=='0afeaccd3fd10d0cda05c7d9c284c490d0bd49d43b7cd3657f3de5d08ab0daea','proof input manifest')
entries={}
for line in (root/'DISTRIBUTION.sha256').read_text().splitlines():
    digest,name=line.split('  ',1)
    need(name not in entries and sha(local(name))==digest,name)
    entries[name]=digest
print('PASS distribution files',len(entries))
graph=verify.manifest()
need(len((formal/'MANIFEST.sha256').read_text().splitlines())==5108,'proof file count')
need({p.relative_to(formal/'clean/src').as_posix() for p in (formal/'clean/src').rglob('*.lean')}=={m.replace('.','/')+'.lean' for m in graph},'Lean file set')
origin=list(csv.DictReader((records/'origin.tsv').open(),delimiter='\t'))
for r in origin:
    name=r['repository_path']
    need(entries.get(name)==r['distributed_sha256'],name)
    if r['original_sha256']!=r['distributed_sha256']:
        need(r['package_path'].startswith('logs/') or name=='formal/large_sources.py',name)
print('PASS provenance rows',len(origin))
for name in ('TerminalUa','Check0Ua','Check1Ua','End0Ua','End1Ua'):
    need(sha(formal/f'terminal/W0Ua/{name}.lean')==sha(formal/f'clean/src/{name}.lean'),name)
print('PASS five terminal Lean inputs agree with generator targets')
inv=records/'clean-check'
verify.zero_check(records/'original',inv)
for n,marker in [('original/replay','PASS rebuilt '+verify.FINAL+' : '+verify.TARGET),('clean-check/trace','PASS identical outgoing sets at 158257 nodes'),('clean-check/inventory','(no binders or parameters)')]:
    s=(records/(n+'.txt')).read_text()
    need(marker in s and s.strip().endswith('exit 0'),n)
verify.axiom_check((inv/'geometry.txt').read_text(),{'ReviewFinal.rotation','QSR.Target.killing_output_axis_is_circle','QSR.DC.Rate.circular_output'})
for job in ('catalog','paths'):
    s=subprocess.check_output([sys.executable,'-B',job+'.py',str(inv)],cwd=formal,text=True)
    need('PASS' in s,job)
    print('PASS',job,'on archived dependency records')
print('PASS integrity and historical records. No Lean elaboration or replay has run.')
