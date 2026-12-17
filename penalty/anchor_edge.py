"""BL: enclose the sharp worst-case separation over the open scale domain."""
import argparse
from anchor_cover import (START,near,finite,anchored,interval_record,inspect,
         read,Q,require,write,sha,DEST,HERE,TARGET)
from anchored import fit_pair,div,outward

LOCK_NOTE="4d655449ec40d01dd06732a09e8ccdf92658919b65c4fba049f1e4fbd8cb27aa"  # historical metadata only, FORECAST_2026-12-17_BL
FILE=DEST/"edge.json"


def cover():
    doc=anchored("06")
    prior=read(TARGET)
    limit=Q(prior["rows"][0]["right"])
    a=START;data=near(doc)
    new=[]
    b0=START+(limit-START)/2**32
    previous=None
    for j in range(32,-1,-1):
        b=START+(limit-START)/2**j
        nxt,fit=finite(doc,b)
        new.append(interval_record(a,b,data,fit))
        a,data=b,nxt
        if j%8==0:print("relative position",j,"ratio lo",float(Q(new[-1]["invisible_lo"])/fit),flush=True)
    A,B=fit_pair(doc,b0)
    trial=div(B["norm"],A["norm"])
    k=inspect(doc,new+prior["rows"][1:],Q(2))
    sup=outward(trial.b,True,13)
    lo=k["ratio_lo"]
    require(Q(lo)<=Q(sup),"bad order")
    vals={str(j):inspect(doc,new+prior["rows"][1:],Q(j)) for j in (1,2,5,9,10)}
    return dict(registration=LOCK_NOTE,cover=sha(TARGET),rows=new,trial=str(b0),
       trial_fit_lo=outward(A["norm"].a,False,30),trial_hide_hi=outward(B["norm"].b,True,30),
       infimum=[lo,sup],width_hi=outward(Q(sup)-Q(lo),True,16),results=vals)


def run(save):
    if save:require(not FILE.exists(),"prior BL")
    obj=cover()
    if save:write(FILE,obj)
    else:require(obj==read(FILE),"bound changed")
    print("infimum",obj["infimum"],"width",obj["width_hi"])
    for j,row in obj["results"].items():
        print(j,"core uT >=",row["core_uT_lo"],"additional inner uT",row["additional_inner_uT"])


if __name__=="__main__":
    if not __debug__:raise RuntimeError("no -O")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--save",action="store_true")
    run(p.parse_args().save)
