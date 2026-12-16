import BodyRecipe
import BodyTrialTable

/-! Pointwise evaluation of all radial and volume equations at cubic order.
The conic is used only to replace M by a rational expression in x and y.
Every calculation keeps the fourth density l arbitrary. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Projection.Gauged

set_option maxHeartbeats 6500000
set_option maxRecDepth 18000
variable (p : AtPoint) (q : Cubic.Params) (w : Params ℝ ℝ) (l : Fin 5 → ℝ) (a : Data3 p q w)

theorem rv_conic : p.M = (p.y^2 + (p.x^2)^2 + p.c^2) / p.x^2 := by
  rw [eq_div_iff (pow_ne_zero 2 p.hx.ne'),p.conic]
  ring

include a

theorem rv_vol0 :
    vol3 p w l (trialF p.c p.M p.t q (p.x^2) p.y)
      (trialD p.c p.M p.t q (p.x^2) p.y) 0 = 0 := by
  have hc := p.hc.ne'
  have hx := p.hx.ne'
  norm_num [vol3,conv,Finset.sum_range_succ,
    dX,dY,cross,dot,
    mass,form,term,density,flow3,AtPoint.conn,scale,eT,eU,eV,
    trialF,trialD,a.m0,a.m1,a.m2,a.key,a.lam,a.p0,a.p1,a.p2,a.a,a.b]
  simp only [quad₀,quad₁,quad₂,normal00,keyValue]
  rw [rv_conic]
  field_simp
  ring

theorem rv_vol1 :
    vol3 p w l (trialF p.c p.M p.t q (p.x^2) p.y)
      (trialD p.c p.M p.t q (p.x^2) p.y) 1 = 0 := by
  have hc := p.hc.ne'
  have hx := p.hx.ne'
  norm_num [vol3,conv,Finset.sum_range_succ,
    dX,dY,cross,dot,
    mass,form,term,density,flow3,AtPoint.conn,scale,eT,eU,eV,
    trialF,trialD,a.m0,a.m1,a.m2,a.key,a.lam,a.p0,a.p1,a.p2,a.a,a.b]
  simp only [quad₀,quad₁,quad₂,normal00,keyValue]
  rw [rv_conic]
  field_simp
  ring

theorem rv_vol2 :
    vol3 p w l (trialF p.c p.M p.t q (p.x^2) p.y)
      (trialD p.c p.M p.t q (p.x^2) p.y) 2 = 0 := by
  have hc := p.hc.ne'
  have hx := p.hx.ne'
  norm_num [vol3,conv,Finset.sum_range_succ,
    dX,dY,cross,dot,
    mass,form,term,density,flow3,AtPoint.conn,scale,eT,eU,eV,
    trialF,trialD,a.m0,a.m1,a.m2,a.key,a.lam,a.p0,a.p1,a.p2,a.a,a.b]
  rw [show w.m₂ ⟨2,by decide⟩ = q.d from a.m2]
  simp only [quad₀,quad₁,quad₂,normal00,keyValue]
  rw [rv_conic]
  field_simp
  ring

theorem verify_vol (j : ℕ) (hj : j ≤ 2) :
    vol3 p w l (trialF p.c p.M p.t q (p.x^2) p.y)
      (trialD p.c p.M p.t q (p.x^2) p.y) j = 0 := by
  interval_cases j
  · exact rv_vol0 p q w l a
  · exact rv_vol1 p q w l a
  · exact rv_vol2 p q w l a

theorem rv_rad0 :
    rad3 p w l (trialF p.c p.M p.t q (p.x^2) p.y)
      (trialD p.c p.M p.t q (p.x^2) p.y) 0 = 0 := by
  have hc := p.hc.ne'
  have hx := p.hx.ne'
  norm_num [rad3,conv,Finset.sum_range_succ,
    num,AtPoint.spin,radial,AtPoint.metric,radialTarget,fluxI,current,ψ,c₁,
    mass,form,term,density,flow3,AtPoint.conn,scale,eT,eU,eV,
    trialF,trialD,a.m0,a.m1,a.m2,a.key,a.lam,a.p0,a.p1,a.p2,a.a,a.b]
  simp only [quad₀,quad₁,quad₂,normal00,keyValue]
  rw [rv_conic]
  field_simp
  ring

theorem rv_rad1 :
    rad3 p w l (trialF p.c p.M p.t q (p.x^2) p.y)
      (trialD p.c p.M p.t q (p.x^2) p.y) 1 = 0 := by
  have hc := p.hc.ne'
  have hx := p.hx.ne'
  norm_num [rad3,conv,Finset.sum_range_succ,
    num,AtPoint.spin,radial,AtPoint.metric,radialTarget,fluxI,current,ψ,c₁,
    mass,form,term,density,flow3,AtPoint.conn,scale,eT,eU,eV,
    trialF,trialD,a.m0,a.m1,a.m2,a.key,a.lam,a.p0,a.p1,a.p2,a.a,a.b]
  simp only [quad₀,quad₁,quad₂,normal00,keyValue]
  rw [rv_conic]
  field_simp
  ring

theorem rv_rad2 :
    rad3 p w l (trialF p.c p.M p.t q (p.x^2) p.y)
      (trialD p.c p.M p.t q (p.x^2) p.y) 2 = 0 := by
  have hc := p.hc.ne'
  have hx := p.hx.ne'
  norm_num [rad3,conv,Finset.sum_range_succ,
    num,AtPoint.spin,radial,AtPoint.metric,radialTarget,fluxI,current,ψ,c₁,
    mass,form,term,density,flow3,AtPoint.conn,scale,eT,eU,eV,
    trialF,trialD,a.m0,a.m1,a.m2,a.key,a.lam,a.p0,a.p1,a.p2,a.a,a.b]
  simp only [quad₀,quad₁,quad₂,normal00,keyValue]
  rw [rv_conic]
  field_simp
  ring

theorem rv_rad3 :
    rad3 p w l (trialF p.c p.M p.t q (p.x^2) p.y)
      (trialD p.c p.M p.t q (p.x^2) p.y) 3 = 0 := by
  have hc := p.hc.ne'
  have hx := p.hx.ne'
  norm_num [rad3,conv,Finset.sum_range_succ,
    num,AtPoint.spin,radial,AtPoint.metric,radialTarget,fluxI,current,ψ,c₁,
    mass,form,term,density,flow3,AtPoint.conn,scale,eT,eU,eV,
    trialF,trialD,a.m0,a.m1,a.m2,a.key,a.lam,a.p0,a.p1,a.p2,a.a,a.b]
  simp only [quad₀,quad₁,quad₂,normal00,keyValue]
  rw [rv_conic]
  field_simp
  ring

theorem verify_rad (j : ℕ) (hj : j ≤ 3) :
    rad3 p w l (trialF p.c p.M p.t q (p.x^2) p.y)
      (trialD p.c p.M p.t q (p.x^2) p.y) j = 0 := by
  interval_cases j
  · exact rv_rad0 p q w l a
  · exact rv_rad1 p q w l a
  · exact rv_rad2 p q w l a
  · exact rv_rad3 p q w l a
end QSR.Integration.Ord.Lead.Perm.Body

