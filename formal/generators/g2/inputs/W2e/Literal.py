"""External exact check on the new Lean literals. No inference in Lean uses this program."""
from pathlib import Path
import re,sys
sys.set_int_max_str_digits(50000)
f=Path('IndicesW2e.lean').read_text()
def coords(name):
    k=int(re.search('def '+name+' .*:= getMonW2e ([0-9]+) i.val',f).group(1))
    return [tuple((k>>(16*i+4*j))%16 for j in range(4)) for i in range(304)]
col,shift=map(coords,['colW2e','shiftW2e'])
hor={(13,0,0,0),(12,0,1,0),(0,13,0,0),(0,12,1,0)}
assert len(set(col))==304 and not set(col)&hor and col[54]==(12,1,0,0)
assert all(a+b+c+2*d==13 for a,b,c,d in col)
s=Path('IntegralW2e.lean').read_text()
rows=[]
for n in range(4):
    expr=s.split(f'def formal{n}W2e ')[1].split('theorem')[0]
    pairs={}
    for a,i,j,k,l in re.findall(r'\(([-0-9r*^+ \n]+), (\d+), (\d+), (\d+), (\d+)\)',expr):
        m=tuple(map(int,[i,j,k,l]))
        assert m not in pairs
        a=re.sub(r'r(?:\^\d+)?','1',a)
        v=0
        for t in a.replace('-','+-').split('+'):
            t=t.strip()
            if t:
                parts=t.split('*')
                assert all(int(u)==1 for u in parts[1:])
                v+=int(parts[0])
        pairs[m]=v
    rows.append(pairs)
    print('row',n,'terms',len(pairs))
M=[]
for i,u in enumerate(shift):
    b=rows[sum(i>=t for t in [125,216,268])]
    M.append([b.get(tuple(x-y for x,y in zip(c,u)),0)%101 for c in col])
A=[row.copy() for row in M]
det=1
for i in range(304):
    j=next(j for j in range(i,304) if M[j][i])
    if i!=j:
        det=-det
        M[i],M[j]=M[j],M[i]
    det=det*M[i][i]%101
    inv=pow(M[i][i],-1,101)
    for row in M[i+1:]:
        if row[i]:
            r=row[i]*inv
            row[i:]=[(x-r*y)%101 for x,y in zip(row[i:],M[i][i:])]
print("residueW2e colW2e shiftW2e fixedW2e external residue",det)
assert det==10
