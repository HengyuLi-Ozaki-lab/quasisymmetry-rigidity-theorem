import FifthTest
import FifthSparse

noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.FiveJet
open Four QSR.Projection.Gauged

set_option maxHeartbeats 40000000
set_option maxRecDepth 80000

theorem checkRad5 (p : AtPoint) (z : High) (e : Extra) (g : ℕ → ℝ) :
    rad5 p z e g 5 = 0 := by
  have hc := p.hc.ne'
  have hu := pow_ne_zero 2 p.hx.ne'
  have hm := Sparse.positiveM p
  have law := p.conic
  norm_num (config := { maxSteps := 4900000 }) [rad5,fluxVec,setup,Extra.current5,Extra.mass4,
    Step.chart5,Step.desired5,Step.ray5,Step.chart,Step.num,prescribed,
    AtPoint.spin,AtPoint.metric,AtPoint.conn,motion,flow3,pos,rate,locF,locD,trialF,trialD,
    pos5,rate5,block5,rate4,pos4,conv,Finset.sum_range_succ,dX,dY,cross,dot,radial,scale,
    mass,fluxI,current,density,strengthPair,radialTarget,curlTarget,term,form,ψ,c₁,eT,eU,eV]
  simp only [small,quad₀,quad₁,quad₂,normal00,keyValue,
    Cubic.pressure,Cubic.solA,Cubic.solC,Cubic.sola,Cubic.soln,
    pos40T,pos40U,pos40V,pos41T,pos41U,pos41V,pos42T,pos42U,pos42V,pos43T,pos43U,pos43V,pos44T,pos44U,pos44V,rate40T,rate40U,rate40V,rate41T,rate41U,rate41V,rate42T,rate42U,rate42V,rate43T,rate43U,rate43V,rate44T,rate44U,rate44V,
    part0T,part0U,part0V,part1T,part1U,part1V,part2T,part2U,part2V,part3T,part3U,part3V,part4T,part4U,part4V,part5T,part5U,part5V,
    Part.pos,Part.rate,Part.weight,horner,slopeH,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceAdd]
  sparse5_nf p.c p.M p.t (p.x^2) p.y z e hc hm hu law 3

end QSR.Integration.Ord.Lead.Perm.Body.FiveJet
