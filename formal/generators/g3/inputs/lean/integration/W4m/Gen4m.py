from verify import *
from Chunk import chunks
head="""noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000
namespace Face4m
open Drift4d Spectrum4j
open Face4h (b e used chart cube useForm check3 candidate shift mdq mdj alpha beta m0 m1 m2 lowQ lowJ chartE)
"""
tail="""
end Face4m
end QSR.Integration.Ord.AxisField.Lower
"""
def module(name,dep,s):
    path=Path(name+'W4m.lean')
    tx=chunks('import '+dep+'\n'+head+s+tail,'poly'+name)
    if '--check' in sys.argv:assert path.read_text()==tx
    else:path.write_text(tx)
    print(name,len(tx),flush=True)
def chk(n,eq):return 'theorem '+n+' : '+eq+' = true := by decide +kernel\n'
s=''.join(named('lo'+k,emit(q0)) for k,q0 in new.items())
s+="""
def speeds (j : ℕ) : Form65 :=
  if j=12 then loX else if j=13 then loE else if j=14 then loZ else if j=15 then loP
  else if j=9 then loA else if j=10 then loD else if j=11 then loW else .lit 0
def raw (j : ℕ) : Form65 :=
  if j=34 then coreX140 else if j=35 then coreV140 else if j=36 then coreB140 else .atom j
def nxt (q : Form65) : Form65 := .add (diff131 speeds q) (.mul shift q)
"""
s+=named('loG',emit(Gnew))+named('loH',emit(Hnew))+named('cancellation','sub (sub (.mul m0 loH) (.mul m1 loF)) (.mul m2 loG)')
s+="""
def combination : Form65 :=
  sub (sub (.mul (.atom 13) (sub (.mul mdq lowJ) (.mul mdj lowQ))) (.mul alpha loF))
    (.mul beta loG)
"""
module('Low','FinalW4k\nimport JumpW4h',s)
s=t=''
for k,q0 in rr.items():
    G.names=[0,1,12,13,14,34,35,36,9,10,11,2,3,4,5,6,7,8,*range(26,34)]
    s+=named('err'+k,G.emitq(q0))
    t+=chk('ok'+k,'exact133 (cube '+names[k]+' lo'+k+' (useForm raw err'+k+'))')
module('Raw','LowW4m',s)
module('RawCheck','RawW4m',t)
for tag,key,eq,pol in [('G','loG','(nxt loF)',apply(Fnew)-Gnew),('H','loH','(nxt loG)',apply(Gnew)-Hnew),('J','lowJ','(.add (nxt lowQ) (.mul shift lowQ))',apply(Qnew,2)-Jnew),('Jump','pair','combination',rest)]:
    s=named('cut'+tag,emit(pol))
    if tag=='Jump':
        s+=named('lifted',emit(e5))+named('pair','.add (.mul Face4h.z4 candidate) (.mul (.mul Face4h.z4 (.atom 13)) lifted)')
    module('Data'+tag,'LowW4m',s)
    t=chk('row'+tag,'exact133 (check3 '+eq+' '+key+' cut'+tag+')')
    if tag=='J':t+=chk('rowQ','exact133 (sub lowQ cancellation)')
    module('Check'+tag,'Data'+tag+'W4m',t)

