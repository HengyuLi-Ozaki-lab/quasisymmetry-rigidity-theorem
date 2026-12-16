"""Look for a single identity for the finite and infinite charts."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'A56'))
from Top56 import *
def simultaneous(*args):
    ans=lit(0)
    for x in args:ans=plus(ans,x)
    return ans
def correctedG():
    g=[]
    for node in json.loads((here/'LeftData.json').read_text()):
        g.append(der(g[node[1]]) if node[0]=='der' else evalnode(node,g))
    k,j,a,b=map(atom,range(4));P=g[376]
    k1,k2,k3,j1,j2,j3=map(atom,[17,18,19,23,24,25])
    x=prod(lit(2),plus(prod(j1,k,k1),prod(j2,k,k)))
    y=simultaneous(prod(lit(2),j1,k,k2),neg(prod(lit(2),j1,k1,k1)),prod(lit(2),j2,k,k1),prod(j3,k,k))
    fix=prod(lit(3),a,k,k,inv(lit(8)),plus(prod(x,der(P)),prod(y,P)))
    return plus(g[-1],neg(fix))
def profile(p):
    out=Counter()
    for i,v in sorted(p[3].items()):
        L=[i//B**t%B for t in range(36)]
        L[0]-=p[1];L[2]-=p[1]
        w=[0]*36
        w[17:23]=[1,2,3,4,5,6];w[23:29]=[0,2,3,4,5,6];w[34:]=[7,7]
        weight=sum(x*y for x,y in zip(L,w))
        e=sum(x*max(0,y-1) for x,y in zip(L,w))
        t=sum(x*(max(0,y-1)//2) for x,y in zip(L,w))
        out[weight,e,t]+=1
        if weight>=6 or t>=2:print(weight,e,t,Fraction(v,p[2]),{k:n for k,n in enumerate(L) if n})
    print('terms',len(p[3]),'profile',out)
if __name__=='__main__':profile(correctedG())
