"""Write or compare the two polynomial exclusion proofs of Appendix J.

Everything after the calculation of the two primitive remainders P and Q
is checked by ordinary real polynomial identities in OtherRates.lean.
This program merely proposes short multipliers by Sylvester cofactors.
"""
from pathlib import Path
import sys,hashlib
if not __debug__:raise RuntimeError('enable assertions')
here=Path(__file__).resolve().parent
paper=here.parent
sys.path.insert(0,str(paper/'checks'))
from orbit_sign import sp, exterior, check, Q, y,t,s
a,b=sp.symbols("a b")
def write(f,*vs):
    p=sp.Poly(f,*vs,domain=sp.ZZ)
    def mon(e,c):
        parts=[str(c)] if c!=1 or not sum(e) else []
        for n,u in zip(e,vs):
            if n:parts.append(str(u) if n==1 else f'{u}^{n}')
        return '*'.join(parts)
    rows=[mon(e,c) for e,c in p.terms()]
    return (' +\n    '.join(' + '.join(rows[i:i+3])for i in range(0,len(rows),3))).replace('+ -','- ')
def multipliers(F,Q0,x):
    """Cofactors in the constant column express the determinant as u F + v G."""
    G=F-2*Q0 if x==t else Q0
    m,n=sp.degree(F,x),sp.degree(G,x)
    table=[]
    for poly,size in [(F,n),(G,m)]:
        terms=sp.Poly(poly,x).all_coeffs()
        for j in range(size):
            table.append([0]*j+terms+[0]*(size-j-1))
    M=sp.Matrix(table)
    c=[M.cofactor(i,m+n-1,method='berkowitz')for i in range(m+n)]
    u=sum(c[i]*x**(n-i-1)for i in range(n))
    v=sum(c[n+i]*x**(m-i-1)for i in range(m))
    return (-u-v,2*v) if x==t else (u,v)
def prove(n,ex):
    P,R,F,S,k=check(ex,n)
    first=n==Q(2,3)
    name='TwoThirds' if first else 'SevenSixteenths'
    u,v=multipliers(F,R,t if first else y)
    W=sp.cancel(a**10*S.subs(s,b/a)).expand()
    K=W.subs({a:y,b:1-y})if first else W.subs({a:1,b:t})
    assert sp.expand(K-u*F-v*R)==0
    # Reduce the common integer content in the direct identity.
    r=sp.gcd_list([c for f in (K,u,v)for c in sp.Poly(f,y,t).coeffs()])
    u,v,W=u/r,v/r,W/r
    left=sp.expand(W.subs(a,a+k*b))
    right=sp.cancel(k**10*W.subs(b,(b+a)/k))
    for f in [left,right]:
        z=sp.Poly(f,a,b)
        assert len(z.terms())==11 and min(z.coeffs())>0
    txt=f"""
namespace QSRPaper.Rates.{name}
def P (y t : ℝ) : ℝ :=
    {write(P,y,t)}
def Q (y t : ℝ) : ℝ :=
    {write(R,y,t)}
private def F (y t : ℝ) : ℝ :=
    {write(F,y,t)}
private def S (a b : ℝ) : ℝ :=
    {write(W,a,b)}

private lemma positive (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < S a b := by
  by_cases hc : 0 ≤ a - {k}*b
  · have e (a b : ℝ) : S (a+{k}*b) b =
    {write(left,a,b)} := by unfold S; ring
    have h := e (a-{k}*b) b
    rw [sub_add_cancel] at h
    rw [h]
    positivity
  · have hd : 0 < {k}*b - a := by linarith
    have e (a b : ℝ) : ({k}:ℝ)^10*S a ((b+a)/{k}) =
    {write(right,a,b)} := by unfold S; ring
    have h := e a ({k}*b-a)
    rw [show ({k}*b-a+a)/{k}=b by ring] at h
    apply pos_of_mul_pos_right _ (by positivity : (0:ℝ) ≤ {k}^10)
    rw [h]
    positivity

private lemma determinant (y t : ℝ) :
    S {'y (1-y)' if first else '1 t'} =
    ({write(u,y,t)}) * F y t +
    ({write(v,y,t)}) * Q y t := by
  unfold S F Q
  ring

theorem noRoot (y t : ℝ) (hy : 0 < y) (ht : 0 < t)
    (hp : P y t = 0) (hq : Q y t = 0) : False := by
"""
    if first:
        assert sp.expand(P+8*(1+t)*R-(9+8*t-y)*F)==0
        H=sp.expand(R.subs(y,9+8*t))
        Z=sp.expand(F.subs(y,1+y))
        txt+=f"""  have e : (9+8*t-y)*F y t = P y t + 8*(1+t)*Q y t := by unfold P F Q; ring
  rw [hp, hq, mul_zero, add_zero] at e
  have hf : F y t = 0 := by
    rcases mul_eq_zero.mp e with h|h
    · have eq : y=9+8*t := by linarith
      have edge : Q (9+8*t) t = {write(H,t)} := by unfold Q; ring
      rw [eq, edge] at hq
      exact False.elim ((ne_of_gt (by positivity)) hq)
    · exact h
  have hl : 0 < 1-y := by
    apply lt_of_not_ge
    intro h
    have h1 : 0 ≤ y-1 := by linarith
    have e (y : ℝ) : F (1+y) t =
      {write(Z,y,t)} := by unfold F; ring
    have h2 := e (y-1)
    rw [show 1+(y-1)=y by ring,hf] at h2
    exact (ne_of_gt (by positivity)) h2.symm
  have h := determinant y t
  simp only [hf, hq, mul_zero, add_zero] at h
  exact (positive y (1-y) hy hl).ne' h
"""
    else:
        assert sp.expand(9*P-7*t*R-(81*y+175*t-81)*F)==0
        # For 81 y + 175 t = 81 homogenize Q at y=1-175 t/81.
        H=sp.cancel((a+b)**5*R.subs({y:a/(a+b),t:81*b/(175*(a+b))})).expand()
        den=sp.Poly(H,a,b).clear_denoms()[0]
        H*=den
        assert min(sp.Poly(H,a,b).coeffs())>0
        Hv=sp.expand(H.subs({a:81-175*t,b:175*t}))
        assert sp.cancel(Hv-81**5*den*R.subs(y,1-175*t/81))==0
        txt+=f"""  have e : (81*y+175*t-81)*F y t = 9*P y t - 7*t*Q y t := by unfold P F Q; ring
  rw [hp, hq, mul_zero, mul_zero, sub_zero] at e
  have hf : F y t = 0 := by
    rcases mul_eq_zero.mp e with h|h
    · have eq : y=1-175*t/81 := by linarith
      have ha : 0 < 81-175*t := by linarith
      have edge (a b : ℝ) (ea : a=81-175*t) (eb : b=175*t) :
          {81**5*den} * Q (1-175*t/81) t =
          {write(H,a,b)} := by rw [ea, eb]; unfold Q; ring
      have h1 := edge (81-175*t) (175*t) rfl rfl
      rw [eq] at hq
      rw [hq, mul_zero] at h1
      exact False.elim ((ne_of_gt (by positivity)) h1.symm)
    · exact h
  have h := determinant y t
  simp only [hf, hq, mul_zero, add_zero] at h
  exact (positive 1 t (by norm_num) ht).ne' h
"""
    return txt+f"""end QSRPaper.Rates.{name}
#print axioms QSRPaper.Rates.{name}.noRoot
"""
def main():
    assert sys.argv[1:] in ([],['--emit'])
    path=here/'OtherRates.lean'
    ex=exterior()
    src="""import Mathlib.Tactic

/- Appendix J. This file is generated by orbit_cert.py. The two input
   polynomials P,Q are the primitive remainders after the real sign changes.
   The kernel checks the factors, cofactor identities and both sign tests. -/
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
"""
    src+=''.join(prove(n,ex)for n in [Q(2,3),Q(7,16)])
    if '--emit' in sys.argv:path.write_text(src)
    assert src==path.read_text()
    print('PASS exact OtherRates.lean source from position rows',hashlib.sha256(src.encode()).hexdigest())
if __name__=='__main__':main()
