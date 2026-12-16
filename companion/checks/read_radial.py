"""Eliminate the first nine unknowns over Q in the published CSV, standard library only."""
import csv
from fractions import Fraction as F
from pathlib import Path
def require(test):
    if not test:raise ValueError('unexpected coefficient')
with (Path(__file__).resolve().parents[1]/'tables/radial.csv').open() as inp:
    col,*rows=list(csv.reader(inp))
    require(col=='row d f z M L U q r N T V C E'.split() and len(rows)==13)
mat={name:{k:F(x) for k,x in zip(col[1:],row,strict=True)} for name,*row in rows}
for key,u in zip('P0 P1 H0 P2 H1 P3 H2 P4 H3'.split(),'fzrMNLTUV',strict=True):
    pivot=mat.pop(key)
    require(abs(pivot[u])==2)
    for row in mat.values():
        multiple=row[u]/pivot[u]
        for k in row: row[k]-=multiple*pivot[k]
        require(row[u]==0)
keep='dqCE'
res=[]
for k in ['G0','G1','G2','G3']:
    require(all(not x or j in keep for j,x in mat[k].items()))
    res.append([4*mat[k][j] for j in keep])
def det(m):
    if len(m)==1:return m[0][0]
    return sum((-1)**i*x*det([r[:i]+r[i+1:] for r in m[1:]]) for i,x in enumerate(m[0]))
require(res==[[44,-20,8,28],[-32,4,2,16],[-18,30,-14,-64],[200,-102,37,134]])
require(det(res)==-192)
print('PASS exact elimination of nine variables. Remaining determinant',det(res)/4**4)
