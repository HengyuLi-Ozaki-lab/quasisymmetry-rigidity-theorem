"""Size a double filtration for the remaining two physical equations."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'A57'))
from Top57 import *
def inputs():
    g=[]
    for node in json.loads((here/'LeftData.json').read_text()):
        g.append(der(g[node[1]]) if node[0]=='der' else evalnode(node,g))
    k,j,a,b=map(atom,range(4))
    P,Y=g[376],g[1227]
    H=plus(plus(Y,neg(prod(k,k,der(der(P)),inv(lit(6))))),prod(a,j,k,k,der(P),inv(lit(6))))
    G=prod(correctedG(),lit(8),inv(prod(lit(3),a,a,k,k)))
    return P,H,G
def weights(i,keep=True):
    ns=[(i//B**j%B,t) for j,t in zip(range(17,29),[*range(1,7),*range(1,7)])]
    return sum(x*t for x,t in ns)-(0 if keep else i//B**23%B),sum(x*(t-1) for x,t in ns)
def splits(p,n,b):
    top={};rest={}
    for i,v in p[3].items():
        x,y=weights(i)
        assert x<=n and y<=b
        (top if x==n or y==b else rest)[i]=v
    return (*p[:3],top),(*p[:3],rest)
def size(p,keep=True):
    r=Counter(weights(i,keep) for i in p[3])
    n=max(x for x,y in r)
    return len(p[3]),n,max(y for x,y in r),sum(r[x,y] for x,y in r if x==n)
def hidden(P,H,G):
    k,j,a,b=map(atom,range(4))
    k1,k2,k3,j1,j2,j3=map(atom,[17,18,19,23,24,25])
    k3p=prod(k,k,k)
    u=(prod(lit(2),plus(k1,neg(prod(a,k,j)))),plus(prod(k3p,simultaneous(j1,b,prod(a,j,j))),neg(prod(a,inv(k)))))
    v=(prod(lit(2),k2),prod(k3p,j2))
    w=(prod(lit(2),k3),prod(k3p,j3))
    def dot(x,y):return plus(prod(x[0],y[0]),prod(x[1],y[1]))
    def det(x,y):return plus(prod(x[0],y[1]),neg(prod(x[1],y[0])))
    N=dot(u,u)
    Pterm=simultaneous(prod(dot(u,v),der(der(P))),
       prod(plus(prod(lit(3),dot(u,w)),prod(lit(2),dot(v,v))),der(P)),
       neg(prod(lit(6),dot(v,w),P)))
    Hterm=plus(prod(det(u,v),der(H)),prod(lit(3),det(u,w),H))
    return simultaneous(prod(N,der(G)),prod(lit(6),dot(u,v),G),
       neg(prod(inv(prod(k,k)),Pterm)),neg(prod(lit(2),inv(prod(a,k,k)),Hterm)))
def inspect():
    full=inputs()
    spl=[splits(p,n,b) for p,n,b in zip(full,[4,5,6],[2,3,4])]
    top,lower=zip(*spl)
    for tag,stuff in [('all',full),('both tops',top),('residual',lower)]:
        out=hidden(*stuff)
        print(tag,'P H G',*(size(p) for p in stuff),'B',size(out),'DB',size(der(out)))
        print('at center weights',size(out,False),size(der(out),False))
    a=hidden(*full);b=hidden(*top)
    for i in range(2):
        err=plus(a,neg(b))
        assert size(err)[1]<=8+i and size(err)[2]<=4+i
        print('residual',i,size(err),'max order',max(((j-17)%6+1) for m in err[3] for j in range(17,29) if m//B**j%B))
        a=der(a);b=der(b)
    print('PASS double filtration')
if __name__=='__main__':inspect()
