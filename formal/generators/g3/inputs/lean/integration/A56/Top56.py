"""Print the leading terms of the physical Y combination before kernel reduction."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'A55'))
from Calculate55 import *
from fractions import Fraction
def der(a):
    b,d,s,p=a
    q={}
    def addt(i,t):q[i]=q.get(i,0)+t
    for i,x in p.items():
        for t,u in [(0,17),(1,23)]+[(j,j+1) for j in (*range(17,22),*range(23,28))]:
            n=i//B**t%B
            if n:addt(i-B**t+B**u+A,x*n)
        if d:addt(i+B**17+B**2,-d*x)
    return b+2,d+1,s,{i:c for i,c in q.items() if c}
def prod(*args):
    m=lit(1)
    for a in args:m=mul(m,a)
    return m
def show(p):
    out=Counter()
    for i,v in p[3].items():
        L=[i//B**t%B for t in range(36)]
        L[0]-=p[1];L[2]-=p[1]
        w=[0]*36
        w[17:23]=[1,2,3,4,5,6];w[23:29]=[0,2,3,4,5,6];w[34:]=[7,7]
        weight=sum(x*y for x,y in zip(L,w))
        e=sum(x*max(0,y-1) for x,y in zip(L,w))
        t=sum(x*(max(0,y-1)//2) for x,y in zip(L,w))
        out[weight,e,t]+=1
        if weight>=5:print(weight,e,t,Fraction(v,p[2]),{k:n for k,n in enumerate(L) if n})
    print('terms',len(p[3]),'profile',out)
if __name__=='__main__':
    g=[]
    for node in json.loads((here/'LeftData.json').read_text()):
        g.append(der(g[node[1]]) if node[0]=='der' else evalnode(node,g))
    k,j,a,b=map(atom,range(4))
    P,Y=g[376],g[1227]
    x=plus(der(k),neg(prod(a,k,j)))
    y=plus(prod(k,plus(plus(der(j),b),prod(a,j,j))),neg(prod(a,inv(prod(k,k,k)))))
    dang=der(plus(prod(lit(2),k,x,atom(25)),neg(prod(lit(2),y,atom(19)))))
    H=plus(plus(Y,neg(prod(k,k,der(der(P)),inv(lit(6))))),prod(a,j,k,k,der(P),inv(lit(6))))
    show(plus(H,neg(dang)))
