import BodyRotation

noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Projection.Gauged
set_option maxHeartbeats 18000000
set_option maxRecDepth 28000

theorem curl_test0 (p : AtPoint) (q : Cubic.Params) (w : Params ℝ ℝ) (l : Fin 5 → ℝ)
    (a : Data3 p q w) :
    curl3 p w l (trialF p.c p.M p.t q (p.x^2) p.y)
      (trialD p.c p.M p.t q (p.x^2) p.y) 0 = Cubic.rx p.c p.M p.t q (p.x^2) p.y := by
  have P : w.p₂ = ![q.p, 0, p.c^2*(q.p-2)] := by
    funext i; fin_cases i
    · exact a.p0
    · exact a.p1
    · exact a.p2
  have H : w.m₂ = ![q.a, q.b, q.d] := by
    funext i; fin_cases i
    · exact a.m0
    · exact a.m1
    · exact a.m2
  have hx := p.hx.ne'
  have hc := p.hc.ne'
  have M : p.M = (p.y^2+(p.x^2)^2+p.c^2)/p.x^2 := by
    apply (eq_div_iff (pow_ne_zero _ hx)).mpr
    linear_combination -p.conic
  rw [curl_mag p q w l a]
  norm_num (config := { maxSteps := 600000 }) [curl,dX,dY,mag,I20,I22,lin,conv,Finset.sum_range_succ,flow3,AtPoint.spin,
    AtPoint.metric,AtPoint.conn,density,current,curlTarget,term,form,ψ,c₁,
    P,H,a.a,a.b,a.key,a.lam,a.n2,eT,scale]
  simp [trialF,trialD,eU,eV,quad₀,quad₁,quad₂,normal00,keyValue,
    Cubic.rx,Cubic.ry,Cubic.Xm2,Cubic.Xm1,Cubic.X00,Cubic.X01,Cubic.X10,
    Cubic.Y00,Cubic.Y01,Cubic.Y10]
  rw [M]
  field_simp
  ring

end QSR.Integration.Ord.Lead.Perm.Body
