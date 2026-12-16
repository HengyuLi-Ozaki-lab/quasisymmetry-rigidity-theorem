"""Read the fixed integer certificate, verify it, and emit plain Lean list literals."""
import hashlib
import json
from pathlib import Path
import re
import sys

root=Path(__file__).resolve().parent
raw=(root.parent/"W2i/Direct2i.json").read_bytes()
assert hashlib.sha256(raw).hexdigest()=="4c940a01f3a89268d00dda9a5d35902d477c6a8ea4f693223e7c02b1023790e6"
cert=json.loads(raw)
forms=cert["forms"]
us=[sorted(u,key=lambda t:t[:3]) for u in cert["multipliers"]]
D=cert["D"]
source=(root.parent/"W2iD/Data2iD.lean").read_text()
for a,g in enumerate(forms):
    s=source.split("noncomputable def G"+str(a)+"_2i ",1)[1].split("\n\n",1)[0]
    terms=re.findall(r"\(\(\((-?\d+):ℤ\):F\)\*m\^(\d+)\*h\^(\d+)\*t\^(\d+)\*p\^(\d+)\)",s)
    assert g==[[int(i),int(j),int(k),int(d),int(c)] for c,i,j,k,d in terms]
    assert len({tuple(t[:3]) for t in us[a]})==len(us[a])

# Check all coefficient identities in ZZ[p] without using the interpolation code.
checks={}
def add(key,d,c,row):
    terms=checks.setdefault(key,[])
    terms.append((d,c,row))
for g,u in zip(forms,us):
    for i,j,k,coeff in u:
        for x,y,z,d,c in g:
            add((x+i,y+j,z+k),d,c,coeff)
for k,d,c in [(3,0,-1),(2,0,-4),(2,1,-4),(2,2,-1)]:
    add((0,0,k),d,c,D)
bounds=[]
for key,terms in checks.items():
    residual=[0]*max(d+len(row) for d,c,row in terms)
    for d,c,row in terms:
        for r,v in enumerate(row):
            residual[d+r]+=c*v
    assert not any(residual),key
    bounds.append(sum(abs(c)*max(map(abs,row)) for d,c,row in terms))
assert len(checks)==149 and sum(D)!=0
print("all 149 residuals zero, bound bits",max(bounds).bit_length(),
      "maximum group length",max(map(len,checks.values())))

def ints(cs):
    return "["+",".join(map(str,cs))+"]"
def lit(ts):
    return "[\n    "+",\n    ".join(ts)+"]"
out="""import JointCases146
noncomputable section
namespace QSR.Integration.RankI
set_option maxHeartbeats 600000000
set_option maxRecDepth 240000

"""
for a,g in enumerate(forms):
    terms=["("+",".join(map(str,r))+")" for r in g]
    out+=f"noncomputable def g{a} : List (ℕ × ℕ × ℕ × ℕ × ℤ) :=\n  "+lit(terms)+"\n\n"
for a,u in enumerate(us):
    terms=[f"({i},{j},{k},"+ints(row)+")" for i,j,k,row in u]
    out+=f"noncomputable def u{a} : List (ℕ × ℕ × ℕ × List ℤ) :=\n  "+lit(terms)+"\n\n"
out+="noncomputable def den : List ℤ :=\n  "+ints(D)+"\n\nend QSR.Integration.RankI\n"
def emit(name,body):
    dest=root/(name+".lean")
    if "--write" in sys.argv:
        if not dest.exists() or dest.read_text()!=body:
            dest.write_text(body)
    else:
        assert dest.read_text()==body
    print(name,len(body.encode()),"bytes",hashlib.sha256(body.encode()).hexdigest())
if "--parts" in sys.argv:
    prefix=out.split("noncomputable def g0")[0]
    group=out[len(prefix):].split("\n\n")
    assert len(group)==10
    for a in range(4):
        part=prefix+"\n\n".join([group[a],group[4+a],group[-1]])
        emit("Input"+str(a)+"_2iK",part)
    if "--entry" in sys.argv:
        names="".join("import Input"+str(a)+"_2iK\n" for a in range(4))
        emit("Inputs2iK",names+prefix.split("\n",1)[1]+group[8]+"\n\n"+group[-1])
else:
    emit("Inputs2iK",out)
