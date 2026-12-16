from Peel import *
import GenW4d as G
prefix=Path('Header.txt').read_text()
end='\nend Face4h\nend QSR.Integration.Ord.AxisField.Lower\n'
def emit(q,orig=False):
    G.names=[0,1,12,13,14,*([15,16,17] if orig else [12,14,15]),9,10,11,2,3,4,5,6,7,8,*range(26,34)]
    if not orig:assert all(not any(m[j] for j in (0,1,3)) for m in q)
    return G.emitq(q)
def err(q,n):
    if not n:return emit(q,True)
    return '(parts '+' '.join(err(a0,n-1) for a0 in peelCore(q))+')'
def save(k,dep,s):
    path=Path(k+'W4h.lean')
    out=prefix.replace('FinalW4g',dep)+s+end
    if '--check' in sys.argv:
        from Chunk import chunks
        if k in ('Raw','Rows','Obstruct','Sharpen'):out=chunks(out,k.lower()+'Bit')
        assert path.read_text()==out
    else:path.write_text(out)
    print('checked' if '--check' in sys.argv else 'wrote',k,len(out),flush=True)
def named(k,q):return G.named(k,q)
R0=(1+E0)**2
rows={'X':dX,'Z':dZ,'P':P0,'E':der(E0),'A':D[A],'D':D[d],'W':D[w],'F':g*S1}
names={'X':'velX','Z':'velZ','P':'velP','E':'(diff131 drive131 e)','A':'(drive131 9)','D':'(drive131 10)','W':'(drive131 11)','F':'obs'}
low={k:down(do(q),2) for k,q in rows.items()}
drive={u:low['X'],f:low['Z'],l:low['P'],z:low['E'],A:low['A'],d:low['D'],w:low['W']}
if __name__=='__main__':
    s='';t='';proof=''
    for k,q in rows.items():
        gg=q*R0-back(low[k])
        print(k,len(gg),len(low[k]),flush=True)
        s+=named('low'+k,emit(low[k]))
        t+=named('err'+k,err(gg,3))
        proof+='theorem ok'+k+' : exact133 (cube '+names[k]+' low'+k+' err'+k+') = true := by decide +kernel\n'
    s+="""
noncomputable def flow (j : ℕ) : Form65 :=
  if j=12 then lowX else if j=13 then lowE else if j=14 then lowZ else if j=15 then lowP
  else if j=9 then lowA else if j=10 then lowD else if j=11 then lowW else .lit 0
"""
    save('Low','SetupW4h',s)
    save('Raw','LowW4h',t)
    save('CheckRaw','RawW4h',proof)
