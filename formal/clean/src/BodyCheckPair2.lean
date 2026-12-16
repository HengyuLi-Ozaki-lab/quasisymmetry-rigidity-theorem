import BodyRecipe
import BodyTrialTable

noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Projection.Gauged
set_option maxHeartbeats 25000000
set_option maxRecDepth 26000

theorem pair_test2 (p : AtPoint) (q : Cubic.Params) (w : Params ℝ ℝ) (l : Fin 5 → ℝ)
    (a : Data3 p q w) :
    pair3 p w l (trialF p.c p.M p.t q (p.x^2) p.y)
      (trialD p.c p.M p.t q (p.x^2) p.y) 2 = 0 := by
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
  have A : w.f₃ = ![q.A,q.B,q.C,q.D] := by
    funext i; fin_cases i
    · exact a.f0
    · exact a.f1
    · exact a.f2
    · exact a.f3
  have hx := p.hx.ne'
  have hc := p.hc.ne'
  have M : p.M = (p.y^2+(p.x^2)^2+p.c^2)/p.x^2 := by
    apply (eq_div_iff (pow_ne_zero _ hx)).mpr
    linear_combination -p.conic
  norm_num [pair3,conv,Finset.sum_range_succ,num,flow3,AtPoint.spin,AtPoint.metric,AtPoint.conn,
    fluxI,mass,density,current,strengthPair,term,form,ψ,c₁,P,H,A,a.a,a.b,a.key,a.lam,eT,scale]
  simp [trialF,trialD,eU,eV,quad₀,quad₁,quad₂,normal00,keyValue]
  rw [M]
  field_simp
  ring

end QSR.Integration.Ord.Lead.Perm.Body
