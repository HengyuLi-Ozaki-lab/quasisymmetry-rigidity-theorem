"""The test line k=1, S=DS=0, Dk=U. Keep three exact grades in xi=1/U.
Only the two solved equations and the corrected third equation are used.
"""
from functools import cache
from ordinary import sp,ring,corrected,A
if not __debug__:raise RuntimeError('Run without -O')

# Work in a Laurent ring in the constants and the three acceleration variables,
# truncated at xi^3. The symbol k only has negative powers at the point k=1.
params=list(map(str,A.symbols[2:17]))
R,*gens=ring(' '.join(['r','v','t',*params,'xi']),sp.QQ)
r,v,t,a,b,lam=gens[:6]
xi=gens[-1]
def cut(m):
    return R.from_dict({j:c for j,c in m.items() if j[-1]<3})
def inverse(f):
    [(m,c)]=f.items()
    return R.from_dict({tuple(-i for i in m):1/c})
def degree(f,j):
    return f.coeff_wrt(xi,j)

def raise_index(row):
    dst={}
    for mon,c in row.items():
        for h0 in (0,9):
            assert mon[h0+8]==0
            for u in range(h0,h0+8):
                if not mon[u]:continue
                z=list(mon)
                z[u]-=1
                z[u+1]+=1
                k=tuple(z)
                dst[k]=dst.get(k,0)+c*mon[u]
    return {j:x for j,x in dst.items() if x}

def layers(f,d):
    out={}
    for mon,c in f.items():
        weight=sum((1+i%6)*h for i,h in enumerate(mon[17:]))
        assert d>=weight
        if weight<d-2:continue
        j=(mon[0],*mon[17:23],0,0,mon[1],*mon[23:29],0,0,*mon[2:17],d-weight)
        out[j]=c
    return out

def solve():
    R0,H0,G0=[layers(u,k) for u,k in zip(corrected(),(4,5,7))]
    state=[R.zero]*18+gens[3:]
    state[0]=state[1]=R.one
    state[2],state[11],state[12]=r,v,t
    def evaluate(row):
        @cache
        def power(i,h):
            if h<0:return inverse(state[i])**(-h)
            if h==1:return state[i]
            return cut(power(i,h//2)*power(i,h-h//2))
        y=R.zero
        for m,c in row.items():
            if any(h and not u for h,u in zip(m,state)):continue
            w=R.ground_new(c)
            for i,h in enumerate(m):
                if h:w=cut(w*power(i,h))
                if not w:break
            y+=w
        return y
    for j in range(3,9):
        if j>3:R0=raise_index(R0)
        if j>4:H0=raise_index(H0)
        eq=[R0] if j==3 else [R0,H0]
        pos=[j,j+9][:len(eq)]
        for n in range(3):
            # Leading Jacobian is diag(8/a,2) for all j>=4.
            z=[-degree(evaluate(row),n)*fac for row,fac in zip(eq,(a/8,sp.QQ(1,2)))]
            for i,x0 in zip(pos,z):
                state[i]+=xi**n*x0
        assert all(not evaluate(row) for row in eq)
        print('solved',j,'jet lengths',*[len(state[i]) for i in pos])
    rows=[]
    for j in range(4):
        if j:G0=raise_index(G0)
        val=evaluate(G0)
        assert not degree(val,0)
        row=degree(val,1)*a
        assert all(not any(m[3:]) for m in row)
        rows.append((row.as_expr(),(degree(val,2)*a).as_expr()))
        print('G',j,'terms',len(row),len(degree(val,2)))
    return rows

def verify():
    # A cross-check only. This special fibre is no longer needed in the proof.
    from radial_chart import make,prepare,jets,closed,d,p,q
    states=solve()
    table=make(prepare())
    radial,_=closed(jets([f[0,0] for f in table]),1)
    ir,iv,it,ia,ib,il=sp.symbols('r v t a b lam')
    change={d:(ir-1)/2,p:iv/4,q:it/8}
    T=[1,-1,1-d,-1+3*d-(d-d*d-p*p)]
    for j,term in enumerate(radial):
        scaled=sum(sp.binomial(j,l)*sp.sympify(T[j-l]).xreplace(change)*states[l][0]/2**l for l in range(j+1))
        assert sp.expand(128*term.xreplace(change)-scaled)==0
    print('PASS all four polynomial identities after d=(r-1)/2, p=v/4, q=t/8 and the lower derivative corrections.')
    def atmark(t):
        return sp.rem(sp.expand(t.subs({ir:1,it:-6*iv})),iv**2-8,iv)
    F=sp.Matrix([u for u,v in states])
    assert all(not atmark(e) for e in F)
    G=F.jacobian([ir,iv,it]).applyfunc(atmark)
    corrections=sp.Matrix([atmark(v) for u,v in states])
    assert atmark(G[:3,:].det())==1294336
    assert atmark(G.row_join(corrections).det(method='domain-ge'))==-73924608*iv*ia
    print('PASS old first variations at the two points in the special fibre, determinant scaled by a^4 = -73924608*a*v')
if __name__=='__main__':verify()
