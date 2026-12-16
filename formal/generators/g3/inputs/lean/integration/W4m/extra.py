from test import *
def degreeD(m):return sum(m[4:7])+m[8]
def sel(q,mind=2):return R.from_dict({m:c for m,c in q.items() if degreeD(m)<mind})
def lowplus(q):
    raw=R.from_dict({m:c for m,c in q.items() if m[7]>=3 and m[8]<2})
    print('extra raw',len(raw),set((m[7],m[8]) for m in raw))
    acc=zero
    for m,c in raw.items():
        b0=m[0]-m[1]-2*m[2]-m[3]
        acc+=sel(R.from_dict({(b0,0,m[2],0,*m[4:]):c})*exp(f+z,m[1])*exp(1+l-z,m[3]))
    val=zero
    for m,c in acc.items():
        b0=m[0]+2
        assert b0>=0 and m[8]==1 and degreeD(m)==1,(m,c)
        val+=R.from_dict({(0,*m[1:]):c})*exp(-one-z,b0)
    return val
ext={}
for tag,qq in rows.items():
    ext[tag]=lowplus(qq)
    print('extra',tag,len(ext[tag]),str(ext[tag])[:180])
    sp(qq*R0-back(low[tag]+ext[tag]),3)
new={k:v+ext[k] for k,v in low.items()}
vel=dict(zip(drive.keys(),[new[j] for j in ['X','Z','P','E','A','D','W']]))
def trim(q):return R.from_dict({m:c for m,c in q.items() if deg(m)<3 or degreeD(m)<2})
def apply(q,m=1):return sum((v*q.diff(k) for k,v in vel.items()),zero)+m*C0*q
Fnew=new['F']
Gnew=trim(apply(Fnew))
Hnew=trim(apply(Gnew))
Qnew=M0*Hnew-M1*Fnew-M2*Gnew
Jnew=trim(apply(Qnew,2))
show({'Fnew':Fnew-F,'Gnew':Gnew-G1,'Hnew':Hnew-H1,'Qnew':Qnew-Q,'Jnew':Jnew-J1})
print('extraQ',str(Qnew-Q)[:550])

