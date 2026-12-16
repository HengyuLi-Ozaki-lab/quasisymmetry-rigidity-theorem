"""Make a separate, uncontracted copy of the four-row computation. Source files only read."""
from pathlib import Path
import sys,types,re
U=Path('../W2u')
def read(n):
    return (U/n).read_text()
def fix(src):
    src=src.replace('.PackT.U2','.PackT.U2.GenI')
    src=src.replace('set_option maxHeartbeats 1800000000','set_option maxHeartbeats 4100000000')
    for n in ['Jets2u','Join2u','Guess2u','Net2u','AllF2u','MixR2u','MixD2u','MixH2u','Tables2u','TestR2u','TestD2u','TestH2u']:
        src=src.replace('import '+n+'\n','import '+n+'I\n')
    src=re.sub(r'import Slice(\d+)U\n',r'import Slice\1UI\n',src)
    for k in ['jets','J','evalJ','concrete','concrete_spec','jet2v','Part','part','N','rowF','rowD','rowR','rowH','residue','mixR','mixH','mixD','rhs','tables','merge','fullF','reconstruct','verifyR','verifyD','verifyH','testR','testH','testD']:
        src=re.sub(r'\b'+k+r'\b',k+'AI',src)
    return src
def write(name,txt):
    name=name.replace('.lean','I.lean')
    txt=fix(txt)
    f=Path(name)
    if f.exists() and f.read_text()==txt:return
    if '--check' in sys.argv:raise AssertionError(name)
    f.write_text(txt)
    print('emit',name,len(txt),flush=True)
def register(n,src):
    obj=sys.modules[n]=types.ModuleType(n)
    obj.__dict__['write']=write
    exec(src,obj.__dict__)
    return obj
gen=read('GenJet.py').split("p=Path('Jets2u.lean')")[0]
gen=re.sub(r'e\*(v[56789])\b',r'\1',gen)
jet=register('GenJet',gen)
orig=Path('../W2v/Setup2v.lean').read_text()
principal=orig[orig.index('noncomputable def jet2v'):orig.index('noncomputable def Finite2v')]
principal=re.sub(r'\(η\*(I|J|dI|dJ|ddJ)\)',r'\1',principal)
src=read('Jet.in')
src='import WitnessCubicI\n'+src[src.index('noncomputable section'):src.index('noncomputable def table')]+'variable {ν : ℕ → K}\n'+principal+src[src.index('INPUTJET'):].replace('INPUTJET',jet.src)
write('Jets2u.lean',src)
if '--jet' in sys.argv:quit()
sys.path.insert(0,str(Path('../W2s').resolve()))
exec(Path('lift.py').read_text().split('exec(s0)')[0])
register('Check',s0)
sn=read('Snaps.py')
sn=sn[:sn.index('def out(')]+'out=write\n'+sn[sn.index('class D:'):]
sn=sn.replace("if __name__=='__main__':","if True:")
register('Snaps',sn)
jn=read('Join2u.lean')
write('Join2u.lean',jn[:jn.index("noncomputable def cat")]+jn[jn.index('def Part'):])
register('SliceAI',read('Slice.py'))
register('MixAI',read('MixSnaps.py').replace('import Mix2u','import Guess2u'))
write('Tables2u.lean',read('Tables2u.lean'))
write('Convolution2u.lean',read('Convolution2u.lean').split('theorem final_step')[0]+'end QSR.Integration.Ord.AxisField.Lower.PackT.U2\n')
