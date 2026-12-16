import FinalFastTm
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

theorem q_real (h : Ready u m) : realInclusion (m.a*m.b)=q68 h := by
  rw [map_mul];rfl

structure Joint (h : Ready u m) (r : Remaining) (b θ μ G : ℝ) : Prop where
  hb : Speed m r b
  hg : G=b-2*(m.a*m.b)
  dy : MassLaw h r θ
  speed : defect h b=realInclusion μ

theorem Joint.eq (j : Joint h r b θ μ G) :
    δ (P h)*(P h+realInclusion G*U₀ h) =
    mass h*(realInclusion G*P h+2*realInclusion b*realInclusion θ)+
    realInclusion μ*(P h-2*q68 h*U₀ h) := by
  have q := Finite0an.conicRate h
  rw [j.dy] at q
  have f := j.speed
  unfold defect pred at f
  have e : 2*realInclusion b*(realInclusion (eta m r)-1)=realInclusion G := by
    rw [←map_one realInclusion,←map_sub,←map_ofNat realInclusion 2,←map_mul,←map_mul]
    apply congrArg realInclusion
    unfold eta
    rw [j.hg]
    exact (by have t := j.hb; unfold Speed at t;linear_combination -t : 2*b*((1-gain m r)/2-1)=b-2*(m.a*m.b))
  have g : realInclusion G=realInclusion b-2*q68 h := by
    rw [j.hg,map_sub,map_mul,map_ofNat,q_real h]
  linear_combination -realInclusion b*q+(P h-2*q68 h*U₀ h)*f+
    mass h*P h*e+U₀ h*δ (P h)*g

namespace First
variable (g : First h r O w t S U V₀)
include g

theorem scaledP : orderOne h O (P h/k h-c (peak m t)) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  unfold orderOne
  rw [mul_sub,mul_div_cancel₀ _ nk,mul_comm (k h)]
  exact g.rest_mem

theorem overK : P h/k h ∈ O := by
  have a := O.toSubring.add_mem (as_member (g.scaledP.residue g.site.tangent))
    (show c (peak m t)∈O from g.site.co _)
  rwa [sub_add_cancel] at a

theorem dv_mem : δ (P h)-c w*c (peak m t)*k h∈O := by
  have a := O.toSubring.add_mem (as_member (g.gain_v.residue g.site.tangent))
    (O.toSubring.mul_mem (show c (peak m t)∈O from g.site.co _) (show c U∈O from g.site.co _))
  rwa [sub_add_cancel] at a

theorem remV : δ (P h)-c w*P h∈O := by
  convert O.toSubring.sub_mem g.dv_mem (O.toSubring.mul_mem
    (show c w∈O from g.site.co _) g.rest_mem) using 1
  unfold rest;ring

theorem scaledV : orderOne h O (δ (P h)/k h-c w*c (peak m t)) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  unfold orderOne
  rw [mul_sub,mul_div_cancel₀ _ nk,mul_comm (k h)]
  exact g.dv_mem

end First
end QSR.Integration.Ord.AxisField.Lower.LinearTk
