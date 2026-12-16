"""Use the read-only A197 local build. No project files or oleans are written."""
import os,pathlib,subprocess,hashlib,shutil
here=pathlib.Path(__file__).resolve().parent
lib=here.parents[1]/'formal/clean'
base=pathlib.Path(os.environ.get('QSR_CLEAN_ROOT',lib))
tool=os.environ.get("LEAN","lean")
if not pathlib.Path(tool).is_file():tool=shutil.which("lean") or "lean"
search=os.environ.get('QSR_LEAN_PATH') or os.pathsep.join(map(str,[base/'build',*sorted((base/'.lake/packages').glob('*/.lake/build/lib/lean'))]))
def call(*args,stdin=None):
    r=subprocess.run([tool,*args],cwd=here,input=stdin,env=dict(os.environ,LEAN_PATH=search),text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(r.stdout,'exit',r.returncode,flush=True)
    if r.returncode or 'sorryAx' in r.stdout or 'declaration uses' in r.stdout:raise RuntimeError(args)
    return r.stdout
if '4.19.0' not in call('--version'):raise RuntimeError("version")
src=here/'OrdinaryShort.lean'
other=here/'SpecialShort.lean'
for p in [src,other,base/'src/PairGw.lean',base/'build/PairGw.olean']:
    print('sha256',p.name,hashlib.sha256(p.read_bytes()).hexdigest())
def report(out,name):
    if f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in out.splitlines():
        raise RuntimeError("check reported axioms")
if __name__=="__main__":
    print("sha256 bridge.py",hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest())
    import sys
    if "--bridge" not in sys.argv:
        s='special' if '--special' in sys.argv else 'ordinary'
        report(call(other.name if s=='special' else src.name),'QSR.Paper.Shortcuts.'+s)
    else:
        path=base/'src/FinalGw.lean'
        print('sha256',path.name,hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
        head,tail=path.read_text().split('noncomputable section',1)
        if any(head.count("import "+a)!=1 or tail.count("exact "+b)!=1 for a,b in (("OrdinaryGw","ordinary E"),("SpecialGw","special T"))):
            raise RuntimeError("unexpected source")
        # Replace the two imports with the new proofs, redirect their two calls.
        source=head.replace('import OrdinaryGw','import PairGw').replace('import SpecialGw','')+'\n'
        source+=src.read_text().removeprefix('import PairGw')+'\n'
        source+=other.read_text().removeprefix('import PairGw')+'\n'
        source+='noncomputable section'+tail.replace('exact special T','exact QSR.Paper.Shortcuts.special T').replace('exact ordinary E','exact QSR.Paper.Shortcuts.ordinary E')
        name='QSR.Integration.Ord.AxisField.Lower.HarmonicGw.excludeOne'
        source+='\n#print axioms '+name+'\n'
        out=call('--stdin',stdin=source)
        report(out,name)
        for short in ('gap','ordinary','special'):report(out,'QSR.Paper.Shortcuts.'+short)
        if out.count('[propext, Classical.choice, Quot.sound]')!=4:raise RuntimeError("axioms")
        print("PASS both new proofs compose at",name)
