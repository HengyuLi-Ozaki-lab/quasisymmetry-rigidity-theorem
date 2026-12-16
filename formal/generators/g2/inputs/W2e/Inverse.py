"""A right inverse over the prime field, checked with packed natural numbers."""
from Literal import A
from pathlib import Path
import sys
N=len(A)
assert N==304
w=22
assert N*100**2<2**w and 1+101*(2**15-1)<2**w
f=Path('inverse22.txt')
def pack(row):
    return sum(v<<(w*j) for j,v in enumerate(row))
def bound(t,b):
    return (0<=t<1<<(w*N)) and all(((t>>(w*j))%(1<<w))<b for j in range(N))
def generate():
    M=[a+[int(i==j) for j in range(N)] for i,a in enumerate(A)]
    for i in range(N):
        j=next(j for j in range(i,N) if M[j][i])
        M[i],M[j]=M[j],M[i]
        t=pow(M[i][i],-1,101)
        b=M[i]=[v*t%101 for v in M[i]]
        for j,a in enumerate(M):
            t=a[i]
            if j!=i and t:
                a[i:]=[(x-t*y)%101 for x,y in zip(a[i:],b[i:])]
    return [pack(a[N:]) for a in M]
def product(i,B):
    return sum(v*B[j] for j,v in enumerate(A[i]) if v)
def one(i):
    return 1<<(w*i)
if '--check' in sys.argv:
    B,K=zip(*(map(int,s.split()) for s in f.read_text().splitlines()))
else:
    B=generate()
    K=[(product(i,B)-one(i))//101 for i in range(N)]
assert len(B)==len(K)==N
assert all(0<=x<=100 for a in A for x in a)
assert all(bound(b,101) for b in B)
assert all(bound(k,1<<15) for k in K)
assert all(product(i,B)==one(i)+101*K[i] for i in range(N))
if '--check' not in sys.argv:
    f.write_text(''.join(f'{b} {k}\n' for b,k in zip(B,K)))
print('PASS packed right inverse',N,'rows','bits',w,'row width',max(sum(v!=0 for v in a) for a in A))
