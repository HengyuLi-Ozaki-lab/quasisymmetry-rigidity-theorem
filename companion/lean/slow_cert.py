"""Exact characteristic-zero contradiction for each four-row system.

Use only integer elimination to propose a degree-eleven Bezout identity.
Emit the closed Lean terms in tmp/slow-lean, outside the human text. The
kernel checks the identity from the input rows, without trusting the path
by which the multipliers were found. No local project object is written.
"""
from pathlib import Path
from hashlib import sha256
from itertools import product
from math import gcd
import os,re,shutil,subprocess,sys
if not __debug__:raise RuntimeError("enable assertions")
here=Path(__file__).resolve().parent
paper=here.parent
lib=Path(os.environ.get('QSR_CLEAN_ROOT',paper.parent/'formal/clean'))
sys.path.insert(0,str(paper/'checks'))
from slow_rank import read,order,multiply
search=os.environ.get('QSR_LEAN_PATH') or os.pathsep.join(map(str,[
    lib/'build',*sorted((lib/'.lake/packages').glob('*/.lake/build/lib/lean'))]))
tool=os.environ.get('LEAN','lean')
if not Path(tool).is_file():tool=shutil.which(tool) or shutil.which('lean') or 'lean'

def sha(p):return sha256(p.read_bytes()).hexdigest()
def monos(n):
    return sorted((m for m in product(range(n+1),repeat=3) if sum(m)<=n),key=order)

def combination(rows):
    """Store a row and the simultaneous operations on its four multipliers."""
    piv={}
    def add(r,t):
        while r:
            k=max(r,key=order)
            if k not in piv:
                piv[k]=r,t
                return
            s,y=piv[k]
            d=gcd(s[k],r[k])
            a,b=s[k]//d,-r[k]//d
            def combine(r,s):
                q={m:i*a for m,i in r.items()}
                for m,c in s.items():
                    q[m]=q.get(m,0)+b*c
                    if not q[m]:del q[m]
                return q
            r,t=combine(r,s),combine(t,y)
            content=gcd(*r.values(),*t.values())
            if content>1:
                for y0 in (r,t):
                    for m in y0:y0[m]//=content
    key=(0,0,0)
    for i,f in enumerate(rows):
        for m in monos(11-max(map(sum,f))):
            add(multiply(f,m),{(i,m):1})
            if key not in piv:continue
            const,co=piv[key]
            coeffs=[{e:a for (k,e),a in co.items()if k==j}for j in range(4)]
            assert [len(q)for q in coeffs]==[187,75,31,23]
            merged={}
            for w,x in zip(coeffs,rows,strict=True):
                for mm,v in w.items():
                    for kk,c in multiply(x,mm).items():
                        merged[kk]=merged.get(kk,0)+c*v
            assert {k:u for k,u in merged.items()if u}==const
            print('integer elimination rank',len(piv),'nonzero constant bits',abs(const[key]).bit_length())
            return const[key],coeffs
    raise ArithmeticError('no constant found')

def source(k):
    rows=read(k,'compact')
    z,coeffs=combination(rows)
    assert z and [len(q)for q in rows]==[8,11,23,23]
    head=(here/'SlowCheck.lean').read_text()+f"""
set_option maxRecDepth 300000
set_option maxHeartbeats 0
namespace QSRPaper.Slow.Label{k}
"""
    for name,f in zip("ABCDabcd",rows+coeffs,strict=True):
        t=',\n'.join(f'term {h} {y} {j} ({f[h,y,j]})' for h,y,j in sorted(f))
        head+=f'def {name} : Poly := [\n{t}]\n'
    return head+f"""
def scalar : ℤ := {z}
theorem closed : cert (combination A B C D a b c d) scalar = true := by
  decide +kernel
theorem noRoot {{F : Type*}} [Field F] [CharZero F] (H Y J : F)
    (ha : eval H Y J A = 0) (hb : eval H Y J B = 0)
    (hc : eval H Y J C = 0) (hd : eval H Y J D = 0) : False := by
  exact exclude H Y J A B C D a b c d scalar (by decide +kernel) closed ha hb hc hd
end QSRPaper.Slow.Label{k}
#print axioms QSRPaper.Slow.Label{k}.closed
#print axioms QSRPaper.Slow.Label{k}.noRoot
"""

def main():
    assert sys.argv[1:] in ([],['--emit-only'])
    dest=paper/'tmp/slow-lean'
    dest.mkdir(parents=True,exist_ok=True)
    if '--emit-only' not in sys.argv:
        version=subprocess.check_output([tool,'--version'],text=True)
        assert '4.19.0' in version
        print(version.strip())
    for p in [here/'SlowCheck.lean',Path(__file__),paper/'checks/slow_rank.py']:
        print('sha256',p.name,sha(p))
    for i in (0,1):
        p=paper/f'tables/compact{i}.csv'
        print('sha256',p.name,sha(p))
        target=dest/f'SlowLabel{i}.lean'
        target.write_text(source(i))
        print('sha256',target.name,sha(target),flush=True)
        if '--emit-only' in sys.argv:continue
        r=subprocess.run([tool,'-j1','-s','262144',str(target)],cwd=here,
            env=dict(os.environ,LEAN_PATH=search),text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(r.stdout,'exit',r.returncode,flush=True)
        assert r.returncode==0 and 'sorryAx' not in r.stdout and 'declaration uses' not in r.stdout
        for n in ('closed','noRoot'):
            name=f'QSRPaper.Slow.Label{i}.{n}'
            report=re.search(re.escape("'"+name+"' depends on axioms:")+r"\s*\[([^\]]*)\]",r.stdout)
            if "'"+name+"' does not depend on any axioms" in r.stdout.splitlines():
                continue
            assert report and {a.strip() for a in report[1].split(',')} <= {'propext','Classical.choice','Quot.sound'}, name
        print('PASS compact system',i,'has no common root in any field of characteristic zero')
if __name__=='__main__':main()
