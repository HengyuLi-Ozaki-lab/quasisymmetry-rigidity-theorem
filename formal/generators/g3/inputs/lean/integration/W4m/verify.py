from extra import *
assert Qnew==Q and Jnew==J1
def replaced(q,n,s=0):
 if not q:return zero
 if n==0:
    a0=R.from_dict({m:c for m,c in q.items() if m[8]+s<2})
    if a0:
       print('peelExtra',s,len(a0),str(a0)[:70])
       more=peelCore(a0)
       assert not more[0]
       assert s==0 and min(m[8] for m in a0)==1
       return q-a0+sum((c*t for c,t in zip(more,[A,u,f,l])),zero)
    return q
 return sum((replaced(v,n-1,s+(i>0))*t for i,(v,t) in enumerate(zip(peelCore(q),[A,u,f,l]))),zero)
rr={}
for key,q0 in rows.items():
 q=q0*R0-back(new[key])
 print('CHECK',key,max([sum(m[4:7]) for m in q] or [0]))
 r0=replaced(q,3)
 print('proxy',len(r0),min([min(m) for m in r0] or [0]),shp(r0)[:6])
 assert subst(r0,{u:X,f:V,l:B})==q
 rr[key]=r0
rest=z*(dq*Jnew-dj*Qnew)-alpha*Fnew-beta*Gnew-z**4*test-z**5*e5
show({'rest':rest,'e5':e5,'cutG':apply(Fnew)-Gnew,'cutH':apply(Gnew)-Hnew,'cutJ':apply(Qnew,2)-Jnew})

