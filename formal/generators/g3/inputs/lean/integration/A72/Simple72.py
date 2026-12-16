from Pseudo72 import *
a2=prod(aa,aa)
ab=prod(aa,bb)
w2=prod(W,W)
w1=prod(aa,atom(23))
wD=prod(aa,atom(24))
R=plus(ab,w2)
def scale(i,*xs):return prod(lit(i),*xs)
def lin(*terms):return simultaneous(*(scale(*li) for li in terms))
C=prod(lit(2),x,W,inv(a2))
k2=prod(k,k)
D=prod(inv(prod(lit(6),a2)),lin((6,x,aa,atom(4)),(1,k2,W,lin((39,ab),(36,w2),(56,w1))),(2,k2,x,lin((6,ab),(7,w2)))))
Y=prod(k2,inv(prod(lit(12),a2)),lin((75,ab,ab),(108,ab,w2),(110,ab,w1),(33,w2,w2),(206,w2,w1),(69,w1,w1),
     (6,W,lin((16,x,R),(24,x,w1),(13,wD))),(24,dx,R)))
def combo(P,A,H,G):return sub(plus(G,mul(C,H)),plus(mul(D,A),mul(Y,P)))
ans=combo(p,dp,h,g)
if __name__=='__main__':
    analyze("ans",ans,True)

