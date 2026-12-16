"""Integral Pinney eliminants and finite field certificates."""
from pathlib import Path
import sys, time, json
import sympy as s
base = Path(__file__).resolve().parent
sys.path.insert(0,str(base.parents[2]/'experiments'))
from spatial_pinney_twist_fifth import fifth_elimination
h,x,y = s.symbols('h x y')
def emit(name, value):
    if sys.argv[1:] == ['--write']:
        (base/name).write_text(value)
    else:
        if value != (base/name).read_text():
            raise ValueError(f"generated file differs: {name}")
        print("PASS exact regeneration",name)

def produce():
    a,b,c,r,d,e=fifth_elimination()
    print("time to regenerate =",time.perf_counter()-start)
    _,factors=s.factor_list(s.resultant(a,e,y))
    print("T factor degrees, powers",[(s.degree(z,x),s.degree(z,h),n) for z,n in factors])
    t=next(z for z,n in factors if s.degree(z,x)==16)
    den1,res1=s.Poly(s.resultant(r,d,x),h).primitive()
    den2,res2=s.Poly(s.resultant(r,t,x),h).primitive()
    inputs={name:[[i,j,l,int(n)] for (i,j,l),n in s.Poly(z,h,x,y,domain=s.ZZ).terms()]
            for name,z in zip("ABCERST",[a,b,c,e,r,d,t])}
    inputs["contents"]=[int(den1),int(den2)]
    emit("PinInputs.json",json.dumps(inputs))
    raw="import Mathlib.Data.Int.Basic\nnamespace QSR.Pin\n"
    for name,z in zip(("rawFirst","rawSecond"),(res1,res2)):
        raw+=f"def {name} : List ℤ := "+str([int(w) for w in reversed(z.all_coeffs())])+"\n"
    emit("PinRaw.lean",raw+"end QSR.Pin\n")
    print("Res1 Res2 lengths coeffMaxBits",[(z.degree(),max(int(w).bit_length() for w in z.all_coeffs())) for z in [res1,res2]],flush=True)
    out = []
    for i,z in enumerate((res1,res2)):
        print("eliminant",i)
        for root in (0,1,2):
            cnt=0
            while z.eval(root)==0:
                z=z.exquo(s.Poly(h-root,h))
                cnt+=1
            print("factor",root,"power",cnt)
        print("real residual degree", z.degree(), "bits",max(int(w).bit_length() for w in z.all_coeffs()))
        out.append(z)
    a,b=out
    print("time till eliminants",time.perf_counter()-start)
    emit("PinPolys.json",json.dumps([[int(w) for w in reversed(z.all_coeffs())] for z in (a,b)]))
    for p in s.primerange(3,300):
        f,g=a.set_modulus(p),b.set_modulus(p)
        print('prime, degrees, gcd',p, f.degree(),g.degree(),f.gcd(g).degree())
        if f.gcd(g).degree()==0 and f.degree()==a.degree() and g.degree()==b.degree():
            break
if __name__=='__main__':
    assert __debug__ and sys.argv[1:] in ([],['--check'],['--write'])
    start=time.perf_counter()
    print(sys.version,s.__version__)
    produce()
