"""Compute candidates using the existing W2o plan and the new W1u encoding."""
from pathlib import Path
from types import ModuleType
import sys
E=ModuleType('enc2o')
E.__file__=str(Path('../W2o/Enc2o.py').resolve())
args=sys.argv[:]
sys.argv=['Enc2o.py']
exec(compile(Path(E.__file__).read_text(),E.__file__,'exec'),E.__dict__)
sys.argv=args
src=Path('../W1t/smoke.py').read_text().replace('import encode as E','')
src=src[:src.index('def wt(i):')]+'''def wt(i):
    if i==0:return 1
    if 17<=i<=22:return 2*(i-16)+1
    if 23<=i<=28:return 2*(i-22)
    if i==34:return 15
    if i==35:return 14
    if 42<=i<52:return 2*(i-41)
    return 2*max(0,i-51)
'''+src[src.index('from functools'):]
exec(src.replace('Fraction(t[0])*288','Fraction(t[0])*72').replace('t=8+m[1]','t=7+m[1]'))
assert len(blocks)==9
print('max coefficient bits',[max(abs(c).bit_length() for c in v[3].values()) for v in blocks])
print('height',max(v[0] for v in blocks))

