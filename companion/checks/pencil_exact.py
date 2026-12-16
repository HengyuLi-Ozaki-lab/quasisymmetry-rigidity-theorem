"""A second path, from the actual Lean infix rows to exact integer resultants.
This file reads neither the original multipliers nor the other checker.  It compares
the two input tables and independently computed final values after its own check.
"""
from pathlib import Path
import ast, hashlib,re,csv
import sympy as s
import sys
if not __debug__:raise RuntimeError('Run without -O')
paper=Path(__file__).resolve().parents[1]
src=Path(sys.argv[1]) if sys.argv[1:] else paper.parent/'formal/clean/src/TerminalUa.lean'
print('SymPy',s.__version__,'input',src.name)
sha=hashlib.sha256(src.read_bytes()).hexdigest()
print('sha256',sha)
assert sha=='095d5348d61015b861f4164b143a6bdaa26715e6973f69dfe2c27c0366f7146d'
H,Y,J=s.symbols('H Y J')
def convert(z):
    if type(z)==ast.Name:return {'H':H,'Y':Y,'J':J}[z.id]
    if type(z)==ast.Constant and type(z.value)==int:return s.Integer(z.value)
    if type(z)==ast.UnaryOp and type(z.op)==ast.USub:return -convert(z.operand)
    if type(z)==ast.BinOp:
        a,b=map(convert,(z.left,z.right))
        if type(z.op)==ast.Pow:return a**b
        if type(z.op)==ast.Add:return a+b
        if type(z.op)==ast.Sub:return a-b
        if type(z.op)==ast.Mult:return a*b
    raise ValueError('unexpected input tree')
for index in '01':
    raw=src.read_text()
    group={}
    for k in 'ABCD':
        texts=re.findall(r'^noncomputable def row'+index+k+r' \(H Y J : F\) : F :=\s*([^\n]+)$',raw,re.M)
        assert len(texts)==1
        group[k]=convert(ast.parse(texts[0].replace('^','**'),mode='eval').body)
    A,B,C,D=group.values()
    f=s.resultant(A,B,H)
    g=s.resultant(A,C,H)
    t=s.resultant(B,D,H)
    assert s.degree(f,Y)==4
    print('label',index,'degrees in Y',*[s.degree(p,Y) for p in (f,g,t)],flush=True)
    # The resultant in Y differs from the monic multiplication determinant
    # by the constant leading coefficient of f to the degree of the other row.
    c=s.Poly(f,Y).LC()
    assert c.is_Integer and c%23
    results=[]
    for u in [g,t]:
        r=s.Poly(s.resultant(f,u,Y),J,domain=s.ZZ)
        print('degree in J',r.degree(),'digits at largest coefficient',max(len(str(abs(n))) for n in r.all_coeffs()),flush=True)
        results.append(r)
    assert [k.degree() for k in results]==[29,46]
    assert s.gcd(*[r.to_field() for r in results]).is_one
    print('PASS integer elimination, gcd over Q is 1')
    arrays=[]
    for r,u in zip(results,(g,t)):
        factor=pow(int(c),-int(s.degree(u,Y)),23)
        arrays.append([int((k*factor)%23) for k in reversed(r.all_coeffs())])
    expect={(k,*powers):int(v) for k,poly in group.items() for powers,v in s.Poly(poly,H,Y,J).terms()}
    txt=(paper/'tables'/('rows'+index+'.csv')).read_text()
    actual=list(csv.reader(txt.splitlines()))[1:]
    assert len(actual)==len(expect)==208
    assert expect=={(k,int(a),int(b),int(c)):int(d) for k,a,b,c,d in actual}
    saved=(paper/'logs/pencil.log').read_text()
    check=re.findall(r'^N[QT] low to high ([\d,]+)$',saved,re.M)
    assert len(check)==4
    offset=2*int(index)
    assert arrays==[list(map(int,w.split(','))) for w in check[offset:offset+2]]
    print('PASS 208 source terms and all 77 modular coefficients agree')
