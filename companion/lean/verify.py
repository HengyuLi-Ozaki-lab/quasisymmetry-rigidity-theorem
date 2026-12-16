"""Check paper sources against the pinned local build without writing to it."""
import os,pathlib,subprocess,sys,hashlib,re,shutil
base=pathlib.Path(__file__).resolve().parent
paper=base.parent
lib=pathlib.Path(os.environ.get('QSR_CLEAN_ROOT',paper.parent/'formal/clean'))
tool=os.environ.get('LEAN', 'lean')
if not pathlib.Path(tool).is_file(): tool=shutil.which(tool) or shutil.which('lean') or 'lean'
def require(b,label):
    if not b:raise ValueError(label)
def sha(path):
    with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
search=os.environ.get('QSR_LEAN_PATH') or os.pathsep.join(map(str,[lib/'build',*sorted((lib/'.lake/packages').glob('*/.lake/build/lib/lean'))]))
print('LEAN_PATH',search,flush=True)
env=dict(os.environ,LEAN_PATH=search)
def call(*args):
    print('$',tool,*args,flush=True)
    r=subprocess.run([tool,*args],cwd=base,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(r.stdout,'exit',r.returncode,flush=True)
    require(r.returncode==0 and 'sorryAx' not in r.stdout and 'declaration uses' not in r.stdout,args)
    return r.stdout
require('4.19.0' in call('--version'),'version')
files={'other_rates':base/'OtherRates.lean','null_laws':base/'NullLaws.lean','slow_check':base/'SlowCheck.lean','ordinary_short':base/'OrdinaryShort.lean','special_short':base/'SpecialShort.lean','two':base/'Two.lean','unit':base/'Unit.lean','oscillator':base/'Oscillator.lean','chart':base/'Chart.lean','radial':base/'Radial.lean','rank':base/'RankFour.lean','compression':base/'Compression.lean','assembly':base/'Assembly.lean',
       'axis_tests':base/'AxisTests.lean','norm':base/'Norm.lean', 'published':base/'Published.lean'}
for k in sys.argv[1:] or files:
    src=files[k]
    print('sha256',sha(src),flush=True)
    s=call('-j1','-s','262144',str(src))
    names=re.findall('^#print axioms (.+)$',src.read_text(),re.M)
    require(names,k)
    for name in names:
        m=re.search(re.escape("'"+name+"' depends on axioms:")+r"\s*\[([^\]]*)\]",s)
        if "'"+name+"' does not depend on any axioms" in s.splitlines():
            continue
        require(m and {t.strip() for t in m[1].split(',')} <= {'propext','Classical.choice','Quot.sound'},name)
    if k=='published':
        types=(base/'types.txt').read_text().strip().split('\n\n')
        require(len(types)==21 and all(t in s for t in types),'21 types')
        print('PASS all 21 printed types match the reference text')
    print('PASS',k,len(names),'axiom reports',flush=True)
