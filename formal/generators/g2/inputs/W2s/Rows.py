"""Decode audited Lean literals directly. No access to former polynomial code."""
from pathlib import Path
from fractions import Fraction as Q
import re,hashlib
assert __debug__
def readfile(path):
    b=Path(path).read_bytes()
    print(hashlib.sha256(b).hexdigest(),path)
    return b.decode()
def collected(pairs):
    p={}
    for m,c in pairs:
        if not c:continue
        p[m]=p.get(m,0)+c
        if not p[m]:del p[m]
    return p
def packed(src,name):
    line,=re.findall(r'^noncomputable def '+name+r' : Data := (.+)$',src,re.M)
    b,d,s,more=re.fullmatch(r'⟨true,(\d+),(\d+),(\d+),(.+)⟩',line).groups()
    b,d,s=map(int,(b,d,s))
    chunks=re.findall(r'\(unpackU (\d+) 0x([0-9a-f]+) ',more)
    assert chunks and ''.join('(unpackU '+n+' 0x'+h+' ' for n,h in chunks)+'.nil'+')'*len(chunks)==more
    data=[]
    for n,h in chunks:
        word=int(h,16)
        for _ in range(int(n)):
            word,atom=divmod(word,2**1088)
            coeff,exps=divmod(atom,2**992)
            assert all(exps>>j & 65535 <= b for j in range(0,992,16))
            m=tuple((exps>>(16*j)&65535)-(d if j in (0,2) else 0) for j in range(62))
            data.append((m,Q(coeff-2**95,s)))
        assert not word
    return collected(data)
def term(src):
    pieces={}
    line=re.compile(r'^noncomputable def (chunk2o_\d+|rhs2o) : Term55 := (.+)$',re.M)
    for name,rhs in line.findall(src):
        toks=re.findall(r'\(|\)|\.[a-z]+|chunk2o_\d+|\d+',rhs)
        assert ''.join(toks)==rhs.replace(' ','')
        ts=iter(toks)
        def chunk():
            v=next(ts)
            if v!='(':return pieces[v]
            oper=next(ts)
            if oper=='.atom':
                j=int(next(ts)); assert j<62
                out=[(tuple(int(i==j) for i in range(62)),1)]
            elif oper=='.lit':out=[((0,)*62,int(next(ts)))]
            elif oper=='.mul':
                (m,c),=chunk()
                (n,d),=chunk()
                out=[(tuple(i+j for i,j in zip(m,n)),c*d)]
            elif oper=='.add':out=chunk()+chunk()
            elif oper=='.neg':out=[(m,-c) for m,c in chunk()]
            else:
                (m,c),=chunk()
                assert c==1 and oper in ('.inv','.pow')
                a=int(next(ts)) if oper=='.pow' else -1
                out=[(tuple(a*e for e in m),1)]
            assert next(ts)==')'
            return out
        pieces[name]=chunk()
        assert not list(ts)
    return collected(pieces['rhs2o'])
def tables():
    a=readfile('../W1u/Rows0U.lean')
    rows=[packed(a,'dU0'),packed(a,'dU1'),packed(readfile('../W1u/Rows1U.lean'),'dU2'),
          packed(readfile('../W1v/Cells3V.lean'),'snap13276'),term(readfile('../W2o/Plan2o.lean'))]
    for n,p in zip(('R','D','DD','Y','F'),rows):
        used=set(i for m in p for i,a in enumerate(m) if a)
        print(n,len(p),'slots',sorted(used))
    return rows
if __name__=='__main__':tables()
