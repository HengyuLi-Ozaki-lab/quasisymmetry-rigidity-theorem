import FourTrial
import SparseTactic

noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Four
open QSR.Projection.Gauged

set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

theorem checkRad0 (p : AtPoint) (z : High) :
    rad p z 0 = 0 := by
  have hc := p.hc.ne'
  have hu := pow_ne_zero 2 p.hx.ne'
  have hm := Sparse.positiveM p
  have law := p.conic
  norm_num (config := { maxSteps := 2400000 }) [rad,coeffs,Step.chart,Step.num,prescribed,
    AtPoint.spin,AtPoint.metric,AtPoint.conn,locV,flow3,locF,locD,trialF,trialD,rate4,pos4,
    conv,Finset.sum_range_succ,dX,dY,cross,dot,radial,scale,
    mass,fluxI,current,density,strengthPair,radialTarget,curlTarget,term,form,ψ,c₁,eT,eU,eV,rhs]
  simp only [small,quad₀,quad₁,quad₂,normal00,keyValue,
    Cubic.pressure,Cubic.solA,Cubic.solC,Cubic.sola,Cubic.soln,
    pos40T,pos40U,pos40V,pos41T,pos41U,pos41V,pos42T,pos42U,pos42V,pos43T,pos43U,pos43V,pos44T,pos44U,pos44V,rate40T,rate40U,rate40V,rate41T,rate41U,rate41V,rate42T,rate42U,rate42V,rate43T,rate43U,rate43V,rate44T,rate44U,rate44V]
  sparse_nf p.c p.M p.t (p.x^2) p.y z hc hm hu law 2

end QSR.Integration.Ord.Lead.Perm.Body.Four
