from Face import *
E0=z*g*g
def back(q):
  return subst(q,{u:Xi,f:Zc,l:p,z:E0})
def peel3(q,n):
   if n==0:
      return [len(q),min([m[0] for m in q] or [999])]
   qs=[peel3(k,n-1) for k in peelCore(q)]
   return [sum(q[0] for q in qs),min(q[1] for q in qs)]
if __name__=='__main__':
 for name,q in zip('XZPH',[Xz,Zz,Pz,Fz]):
    low=z*down(do(q,-2),2)
    gap=(1+E0)**2*z*q-back(low)
    print('peel',name,len(gap),peel3(gap,3),flush=True)
