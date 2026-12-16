import sys
sys.path.insert(0,'../W4h')
from Obstruct import *
print("MEASURE",R.gens)
def shp(q):
 return sorted(set((deg(m), sum(m[4:7])+m[8]) for m in q))
def show(ns):
 for k,qq in ns.items():
    print(k,len(qq),shp(qq)[:14])
show(low)
show({'F':F,'G':G1,'Q':Q,'J':J1,'H':H1,'h3':h3,'e5':e5,'alpha':alpha,'beta':beta,'cutG':G0-G1,'cutH':H0-H1,'cutJ':J0-J1})
def sp(q,n,path=[]):
 if n==0:
    if q:
        degd=sum(i>0 for i in path)+min(m[8] for m in q)
        if degd<2:print('bad',path,len(q),degd,str(q)[:100])
    return
 for i,r0 in enumerate(peelCore(q)):
    if i==0 or not path or (1 not in path and 2 not in path and 3 not in path):
        sp(r0,n-1,path+[i])
for key,q0 in rows.items():
    print('gap',key)
    sp(q0*R0-back(low[key]),3)

