import JointTn
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.LinearTk
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x FastGe
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option maxRecDepth 70000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {r : Remaining} {w t S U V₀ : ℂ}
variable {b θ μ G : ℝ}

theorem Joint.top (j : Joint h r b θ μ G) (w : ℂ) :
    realInclusion G*(δ (P h)-c w*P h) =
      realInclusion G*(cut h (W h) w*(P h/k h))+
      2*realInclusion b*realInclusion θ*W h+
      realInclusion μ*((k h)⁻¹*(P h/k h)-2*q68 h)-δ (P h)/k h*(P h/k h) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have a := j.eq
  unfold mass U₀ at a
  unfold cut
  field_simp
  linear_combination k h^3*a

namespace First
variable (g : First h r O w t S U V₀)
include g

theorem jointRate (j : Joint h r b θ μ G) :
    orderOne h O (2*c w*(realInclusion G*(δ (P h)-c w*P h))-
      realInclusion (b*(alpha m r-4*(m.a*m.b)*θ))+c w*realInclusion (4*(m.a*m.b)*μ)) := by
  have co := g.site.co
  have cc (a : ℝ) : realInclusion a∈O := co _
  have two : (2:K)∈O := natCast_mem O.toSubring 2
  have iw : c w∈O := co _
  have ip : c (peak m t)∈O := co _
  have l := ((g.shifts.1.scale g.overK).add
    (g.scaledP.byLeft (show c S∈O from co _))).byLeft (cc G)
  have tw : orderOne h O (W h-c w) := g.regular.1
  have v := tw.byLeft (O.toSubring.mul_mem (O.toSubring.mul_mem two (cc b)) (cc θ))
  have n := (g.site.tangent.inverse.scale g.overK).byLeft (cc μ)
  have d := (g.scaledV.scale g.overK).add (g.scaledP.byLeft (O.toSubring.mul_mem iw ip))
  have a := (((l.add v).add n).sub d).byLeft (O.toSubring.mul_mem two iw)
  have e : 2*c w*c S=c (peak m t) := by
    rw [←g.facts.1];unfold c;rw [map_mul,map_mul,map_ofNat]
  rw [j.top]
  convert a using 1
  rw [map_mul,map_sub,map_mul,map_mul,map_ofNat,q_real h,map_mul,map_mul,map_ofNat,q_real h]
  have f : realInclusion G=realInclusion b-2*q68 h := by
    rw [j.hg,map_sub,map_mul,map_ofNat,q_real h]
  linear_combination realInclusion G*c (peak m t)*e+
    (realInclusion G-2*c w^2)*g.peak_sq+
    (4*realInclusion b*realInclusion θ-2*realInclusion (alpha m r))*g.squareW+
    realInclusion (alpha m r)*f

end First
end QSR.Integration.Ord.AxisField.Lower.LinearTk
