"""Independent S19 integer evaluation using total degree and a simplex of lattice points."""
import re,hashlib,itertools,platform,math
from pathlib import Path
folder=Path(__file__).resolve().parents[2]/'formal/clean/src'
def require(test):
    if not test: raise ValueError('certificate check failed')
def parse(line):
    tokens=re.findall(r'[()]|\.[a-z]+|[0-9]+',line)
    require(''.join(tokens)==''.join(line.split()))
    stack=[]; program=[]
    for tok in tokens:
        if tok=='(':
            stack.append([])
        elif tok==')':
            op,*args=stack.pop()
            if op in ('.lit','.atom'):
                val,=args
                require(val.isdecimal())
                n=int(val)
                if op=='.atom': require(3<=n<=5)
                degree=int(op=='.atom')
            elif op=='.pow':
                a,n=args
                n=int(n)
                degree=a*n
            elif op=='.neg':
                degree,=args
                n=None
            else:
                require(op in ('.mul','.add','.sub'))
                a,b=args
                degree=a+b if op=='.mul' else max(a,b)
                n=None
            program.append((op,n))
            if stack:stack[-1].append(degree)
        else:stack[-1].append(tok)
    require(not stack)
    return degree,program
def evaluate(ops,x):
    v=[]
    for op,k in ops:
        if op=='.lit':v.append(k)
        elif op=='.atom':v.append(x[k-3])
        elif op=='.pow':v[-1]**=k
        elif op=='.neg':v[-1]=-v[-1]
        else:
            b=v.pop()
            if op=='.mul':v[-1]*=b
            elif op=='.sub':v[-1]-=b
            else:v[-1]+=b
    val,=v
    return val
print('integer simplex verification, Python',platform.python_version())
for i in (0,1):
    raw=(folder/f'Check{i}Ua.lean').read_bytes()
    text=raw.decode()
    print(i,'source',hashlib.sha256(raw).hexdigest())
    rhs=re.search(rf'def rhs{i} : ℕ := (\d+)',text)[1]
    require(int(rhs)>0)
    pairs=[]
    for letter in 'ABCD':
        pair=[parse(re.search(rf'def {role}{i}{letter} : Term55 :=\s*([^\n]+)',text)[1]) for role in ('src','mult')]
        pairs.append(pair)
    N=max(a[0]+b[0] for a,b in pairs)
    count=0
    for point in itertools.product(range(N+1),repeat=3):
        if sum(point)>N:continue
        total=sum(evaluate(a,point)*evaluate(b,point) for (_,a),(_,b) in pairs)
        require(total==int(rhs))
        count+=1
    require(count==math.comb(N+3,3))
    print(i,'degree bound',N,'simplex',count,'positive RHS digits',len(rhs),'sha256',hashlib.sha256(rhs.encode()).hexdigest())
print('PASS both term-tree identities in Z[H,Y,J]')
