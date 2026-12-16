import FourTrial
import SparseTactic
import FourField
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Four
open QSR.Projection.Gauged

set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

theorem checkRot0 (p : AtPoint) (z : High) :
    Step.curl 2 p (locF p z) (magnetic p z (locF p z) (locV p z)) 0 -
      (coeffs p z).rot 3 0 = rhs p.c p.M p.t z (p.x^2) p.y 0 := by
  have hc := p.hc.ne'
  have hu := pow_ne_zero 2 p.hx.ne'
  have hm := Sparse.positiveM p
  have law := p.conic
  norm_num (config := { maxSteps := 2400000 }) [Step.curl,magnetic,Step.divide,Step.lift,Step.clip,mag,lin,I20,I22,coeffs,Step.chart,Step.num,prescribed,
    AtPoint.spin,AtPoint.metric,AtPoint.conn,locV,flow3,locF,locD,trialF,trialD,rate4,pos4,
    conv,Finset.sum_range_succ,dX,dY,cross,dot,radial,scale,
    mass,fluxI,current,density,strengthPair,radialTarget,curlTarget,term,form,ψ,c₁,eT,eU,eV,rhs]
  simp only [small,quad₀,quad₁,quad₂,normal00,keyValue,
    Cubic.pressure,Cubic.solA,Cubic.solC,Cubic.sola,Cubic.soln,
    pos40T,pos40U,pos40V,pos41T,pos41U,pos41V,pos42T,pos42U,pos42V,pos43T,pos43U,pos43V,pos44T,pos44U,pos44V,rate40T,rate40U,rate40V,rate41T,rate41U,rate41V,rate42T,rate42U,rate42V,rate43T,rate43U,rate43V,rate44T,rate44U,rate44V,xM2,xM1,x00,x10,x01,y00,y10,y01,z00,z10,z01]
  sparse_nf p.c p.M p.t (p.x^2) p.y z hc hm hu law 2

end QSR.Integration.Ord.Lead.Perm.Body.Four
