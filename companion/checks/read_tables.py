"""Standalone exact arithmetic check of the article's supplementary CSV files."""
from pathlib import Path
from csv import DictReader
from hashlib import sha256
def require(b):
    if not b: raise ValueError('invalid certificate')
for j,sha in enumerate(('205480c5d75aca2b82fc5b654ed9b2ef02e3f167debf3554090ca7e864880e89',
                        '28323472ac7743bf56b9db6e890f4d1b35e7fdc1ab1d2261a9ef345e26b792ce')):
    p={i:{} for i in ['A','B','C','D','MA','MB','MC','MD','n']}
    with (Path(__file__).resolve().parents[1]/'tables'/f'label{j}.csv').open() as f:
        for t in DictReader(f):
            d=p[t['polynomial']]
            k=tuple(int(t[v]) for v in 'HYJ')
            require(min(k)>=0 and k not in d and int(t['coefficient'])!=0)
            d[k]=int(t['coefficient'])
    n=p['n'][0,0,0]
    require(n>0 and sha256(str(n).encode()).hexdigest()==sha)
    terms={}
    for name,num,deg,termsM in zip('ABCD',[8,11,49,140],[2,3,5,8],[293,105,37,23]):
        a,b=p[name],p['M'+name]
        require((len(a),len(b),max(map(sum,a)),max(map(sum,b)))==(num,termsM,deg,13-deg))
        for (x,y,z),f in a.items():
            for (u,v,w),g in b.items():
                k=x+u,y+v,z+w
                terms[k]=terms.get(k,0)+f*g
    require({k:t for k,t in terms.items() if t}==p['n']=={(0,0,0):n})
    print('PASS label',j,'digits',len(str(n)),sha)
