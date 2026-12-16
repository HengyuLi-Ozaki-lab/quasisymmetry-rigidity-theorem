"""Portable audit of the Conjecture A source kit. Use Python 3.10+ without -O."""
import sys,subprocess as sp,hashlib,json,shlex,re,argparse,platform
from pathlib import Path
from datetime import datetime,timezone
import rebuild
HERE=Path(__file__).resolve().parent
TREE=HERE/'clean'
TRUST={'propext','Classical.choice','Quot.sound'}
TARGET='QSR.Target.ConjectureA'
FINAL='QSR.Integration.conjectureA'
LAST='QSR.Integration.witness197'
SPEC_HASH={
 'quasisymmetry_rigidity_conjecture.md':'1c7ad22c1574848eec33b3b31e551cce1d9699b8b1d0f3505470eef23a7d7bcb',
 'gpt_6_2_astra_quasisymmetry_prompt.txt':'04548772fefeb9cc79e46de85f62d69aeb922b12e9567af9722f1ad528c00335'}
def now():return datetime.now(timezone.utc).isoformat(timespec='seconds')
def check(b,msg):
 if not b:raise ValueError(msg)
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def manifest():
 f=HERE/'MANIFEST.sha256'
 kit=(HERE/'spec').exists() or (HERE/'evidence').exists()
 if kit:check(f.is_file() and not f.is_symlink(),'kit manifest required')
 if f.is_file():
  seen=set()
  for line in f.read_text().splitlines():
   h,name=line.split('  ',1)
   check(name not in seen and not Path(name).is_absolute() and '..' not in Path(name).parts,name)
   check((HERE/name).resolve().is_relative_to(HERE) and not (HERE/name).is_symlink(),name)
   seen.add(name)
   check(digest(HERE/name)==h,name)
  if kit:
   must=set('verify.py rebuild.py check_sparse.py fingerprints.py paths.py sources.py catalog.py audit_evidence.py Trace.lean Inventory.lean FullReplay.lean KernelFromZero.lean Milestones.lean Direct.lean Geometry.lean Acceptance.lean Cartesian.lean Extension.lean Analytic.lean clean/lean-toolchain clean/lake-manifest.json clean/lakefile.toml clean/graph.json clean/project.txt clean/external.txt'.split())
   must.update('spec/'+n for n in SPEC_HASH)
   must.update(str(p.relative_to(HERE)) for p in (TREE/'src').rglob('*.lean'))
   check(must<=seen,('missing manifest entries',sorted(must-seen)[:5]))
   for n,h in SPEC_HASH.items():check(digest(HERE/'spec'/n)==h,'fixed specification '+n)
   for component in ['logs','evidence']:
    for p in (HERE/component).rglob('*'):
     if p.is_file():check(str(p.relative_to(HERE)) in seen,'unlisted historical data '+str(p))
  print('PASS kit manifest',len(seen))
 check(digest(TREE/'lean-toolchain')=='55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea','lean-toolchain changed')
 check(digest(TREE/'lake-manifest.json')=='d34e50e49f36249946bcd93d5c3df49e061426ad52d3023dbae98ab7d258560e','pinned dependency revisions changed')
 check(digest(TREE/'lakefile.toml')=='8a14ea3bef49dbd4429d9f8ed0078f86e598a0790dfa9d81c914f167044b515d','lakefile changed')
 check(digest(TREE/'graph.json')=='e1e47ebaba02798f4f1ac18ca1d5c96a45ebde9b0241af08f57ae802d52fe2e9','graph changed')
 check(digest(TREE/'src/QSR/Target.lean')=='3bc8a008569a2ddd7305d46a966662ddc9dc96b7781bad41e581ea68ed238241', 'fixed target changed')
 check(digest(TREE/'src/QSR/Local.lean')=='613acc818d1adb7b360642bbd2abd0f6d29888e75d4a2a19c2d134ab049f7e3d','local operators changed')
 check(digest(TREE/'src/Witness197.lean')=='19ae9edb680369602908217c070fd66b98af7b9874cc319478d2e9bff985481d','final theorem changed')
 g=json.loads((TREE/'graph.json').read_text())
 check(len(g)==5084 and list(g)==(TREE/'project.txt').read_text().splitlines(),'project list')
 seen=set()
 for name,meta in g.items():
  check(set(meta['imports'])<=seen,name)
  seen.add(name)
  p=TREE/'src'/(name.replace('.','/')+'.lean')
  check(digest(p)==meta['sha256'],str(p))
 need={'Witness197'}
 for name,meta in reversed(list(g.items())):
  if name in need:need.update(meta['imports'])
 check(need==seen,'unreachable source')
 print('PASS source hashes and DAG',len(g),'modules')
 return g
def axiom_check(txt,names):
 results=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]",txt,re.M)
 check(len(results)==len(names) and {a for a,b in results}==names,(results,names))
 for n,x in results:
  check(set(x.replace('\n',' ').replace(' ','').split(','))<=TRUST,(n,x))
 print('PASS printed axiom reports',len(results))
def zero_check(dest,inv):
 zp=(dest/'zero-names.txt').read_text().splitlines()
 zi=set(zp)
 req={line.split('\t')[1] for line in (inv/'dependencies.tsv').read_text().splitlines()}
 check(len(zi)==len(zp) and len(req)>0 and req<=zi,('zero coverage',len(req-zi),sorted(req-zi)[:5]))
 tx=(dest/'zero.txt').read_text()
 ax={n for n in re.findall('^axiom (\\S+) : ',tx,re.M)}
 check('destination initial constants 0 imports 0 trustLevel 0 quotient false' in tx,'not empty')
 check('source Witness197 root '+FINAL+' strict true' in tx and
       'PASS rejected invalid theorem and nonstandard axiom signature' in tx,'not strict')
 check(ax==TRUST and 'axioms 3 imports 0' in tx,'wrong axioms')
 check(' declarations '+str(len(zi))+' bodies ' in tx,'mismatched zero names')
 check('PASS from zero '+FINAL+' : '+TARGET in tx,'missing zero root')
 print('PASS empty kernel coverage',len(req),'reachable of',len(zi),'reconstructed declarations')
 print('additional declarations created alongside reachable ones',len(zi-req),sorted(zi-req)[:10])
def main():
 pa=argparse.ArgumentParser()
 pa.add_argument('--packages',type=Path,default=TREE/'.lake/packages')
 pa.add_argument('--jobs',type=int,default=3)
 pa.add_argument('--out',type=Path,default=HERE/'checks')
 pa.add_argument('--mode',choices=['full','resume','postbuild','reduced','replay','zero'],default='full')
 args=pa.parse_args()
 check(sys.flags.optimize==0,'run without -O')
 print(now(),'Python',platform.python_version(),shlex.join(sys.argv))
 g=manifest()
 dest=args.out.resolve()
 dest.mkdir(parents=True,exist_ok=False)
 env=None
 def log(label,command,cwd=HERE):
  path=dest/(label+'.txt')
  print(now(),label,'start',flush=True)
  with path.open('w') as fp:
   print(now(),'cwd',cwd,'\n$',shlex.join([str(c) for c in command]),file=fp,flush=True)
   if env is not None:print('LEAN_PATH',env['LEAN_PATH'],file=fp,flush=True)
   r=sp.run(command,cwd=cwd,env=env,stdout=fp,stderr=sp.STDOUT)
   print(now(),'\nexit',r.returncode,file=fp)
  text=path.read_text()
  check(r.returncode==0 and not any(x in text for x in ('error: ','PANIC','uncaught exception','declaration uses \'sorry\'','sorryAx')),str(path))
  print(now(),label,'exit',r.returncode,digest(path),flush=True)
  return text
 py=[sys.executable,'-B','-u']
 log('sources',py+['sources.py','clean'])
 log('integer',py+['check_sparse.py',str(TREE/'src')])
 if args.mode=='reduced':
  print('REDUCED PASS: input integrity, graph, source scan and the two integer combinations only.')
  print('No Lean build, field equations, proof terms, transfer or replay were checked in reduced mode.')
  return
 pk=args.packages.resolve()
 env=rebuild.environment(TREE,pk)
 log('version',['lean','--version'])
 lean=['lean','-j1','-s','262144']
 if args.mode in ('full','resume'):
  log('compile',py+['rebuild.py','clean',str(pk),'--jobs',str(args.jobs)]+(['--resume'] if args.mode=='resume' else []))
 log('compiled',py+['rebuild.py','clean',str(pk),'--only-check'])
 log('before',py+['fingerprints.py','clean'])
 if args.mode in ('postbuild','full','resume'):
  log('explicit',lean+['-o',str(dest/'Witness197.olean'),'Witness197.lean'],TREE/'src')
  check(digest(dest/'Witness197.olean')==digest(TREE/'build/Witness197.olean'),'changed final object from second compilation')
  cart=log('cartesian',lean+['Cartesian.lean'])
  axiom_check(cart,{'Fresh.agree'})
  ext=log('extension',lean+['Extension.lean'])
  axiom_check(ext,{'ReviewFinal.Extensions.Same.all_orders','ReviewFinal.Extensions.independent'})
  analytic=log('analytic',lean+['Analytic.lean'])
  axiom_check(analytic,{'QSR.Target.analytic_strongQS_circle_killing_output','ReviewFinal.analytic_of_axis'})
  accepted=log('acceptance',lean+['Acceptance.lean'])
  check(FINAL+' : '+TARGET in accepted,'closed type not printed')
  axiom_check(accepted,{FINAL,LAST,'QSR.Integration.conjectureA_iff_exclusion172','QSR.ControlWitness.joint_witness'})
  direct=log('direct',lean+['Direct.lean'])
  axiom_check(direct,{'ReviewFinal.direct'}|{'QSR.Integration.'+x for x in ('conjectureA_iff_exclusions80','witness196','reject196','witness172','witness170','not_radial93','no_four158','not_line82','not_rotating81')})
  geom=log('geometry',lean+['Geometry.lean'])
  axiom_check(geom,{'ReviewFinal.rotation','QSR.Target.killing_output_axis_is_circle','QSR.DC.Rate.circular_output'})
  inv=log('inventory',lean+['--run','Inventory.lean',str(dest)])
  check('PASS ' in inv and '(no binders or parameters)' in inv, 'inventory')
  imps=[line.split('\t') for line in (dest/'imports.tsv').read_text().splitlines()]
  check([k for k,n,i in imps if k in g]==list(g),'project imports')
  lib=set()
  for k,n,i in imps:
   parents=i.split()
   if k in g:
    check([p for p in parents if p in g]==g[k]['imports'],k)
    lib.update(set(parents)-set(g))
   else: check(not any(p in g for p in parents),k)
  check(lib==set((TREE/'external.txt').read_text().splitlines()),'external module set')
  print('PASS effective imports',len(imps))
  log('milestones',lean+['Milestones.lean'])
  cat=log('catalog',py+['catalog.py',str(dest)])
  check('PASS all 21 statements' in cat and 'PASS printed axiom reports 33' in cat,'missing catalog')
  trace=log('trace',lean+['--run','Trace.lean',str(dest/'edges.tsv')])
  check('PASS identical outgoing sets at ' in trace,'trace cross-check')
  log('paths',py+['paths.py',str(dest)])
 if args.mode in ('full','resume','replay'):
  rpt=log('replay',lean+['--run','FullReplay.lean','clean','all'])
  check('PASS rebuilt '+FINAL+' : '+TARGET in rpt,'full replay')
 if args.mode in ('full','resume','zero'):
  if args.mode=='zero':
   inv=log('inventory',lean+['--run','Inventory.lean',str(dest)])
   check('PASS ' in inv and '(no binders or parameters)' in inv, 'inventory')
  z=log('zero',lean+['--run','KernelFromZero.lean','save',str(dest/'zero-names.txt')])
  check('PASS from zero '+FINAL+' : '+TARGET in z,'zero replay')
  zero_check(dest,dest)
 log('after',py+['fingerprints.py','clean'])
 def objects(tag):
  return [line for line in (dest/(tag+'.txt')).read_text().splitlines() if line.count('\t')==2]
 check(len(objects('before'))==len(g) and objects('before')==objects('after'),'artifacts changed during audit')
 log('stability',py+['rebuild.py','clean',str(pk),'--only-check'])
 print(now(),'PASS',args.mode,'5084 project modules.')
 if args.mode=='postbuild':print('Postbuild omits both additional replay passes.')
 if args.mode in ('zero','replay'):print('Single replay mode using the already compiled sources.')
if __name__=='__main__':main()
