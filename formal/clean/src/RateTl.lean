import BaseTl
import Core0an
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
variable {r : Remaining} {w t : ℂ}

variable {S U V₀ : ℂ}

namespace First
variable (g : First h r O w t S U V₀)

theorem torqueCut (h : Ready u m) (t : ℂ) :
    cut h (torque h/k h) t=torque h-k h*c t := by
  rw [cut,mul_sub,mul_div_cancel₀ _ (show k h≠0 from inc_ne (curvature_nonzero h))]

include g
theorem mass_int :
    δ (mass h)+2*q68 h*U₀ h-realInclusion (eta m r)*P h∈O := by
  have co := g.site.co
  have it : (2:K)∈O := by simpa only [map_ofNat] using co (2:ℂ)
  have rx : k h*(cut h (X h) w-c U)∈O := g.shifts.2.1
  have rs : k h*(cut h (W h) w-c S)∈O := g.shifts.1
  have ia : realInclusion m.a∈O := co _
  have il : realInclusion m.lam∈O := co _
  have ie : realInclusion (eta m r)∈O := co _
  have h1 := O.toSubring.mul_mem (O.toSubring.mul_mem it (show c w∈O from co w))
    (O.toSubring.add_mem rx rs)
  have h2 := O.toSubring.mul_mem it (O.toSubring.mul_mem g.regular.2.1 g.regular.1)
  have h3 := O.toSubring.mul_mem ia (O.toSubring.sub_mem il
    (O.toSubring.mul_mem it g.regular.2.2))
  have h4 := O.toSubring.mul_mem (O.toSubring.add_mem ie O.one_mem) g.rest_mem
  have j : 2*c w*c U+2*c w*c S-2*realInclusion m.a*c t-
      (realInclusion (eta m r)+1)*c (peak m t)=0 := by
    have e : 2*w*U+2*w*S-2*(m.a:ℂ)*t-((eta m r:ℂ)+1)*peak m t=0 := by
      have u := g.facts.2.1
      have v := g.facts.1
      unfold peak at *
      linear_combination u+v/2
    have f := congrArg c e
    simp only [c,map_mul,map_add,map_sub,map_ofNat,map_one,map_zero] at f
    exact f
  convert O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem h1 h2) h3) h4 using 1
  rw [torqueCut,Finite0an.shearRate,←neg_eq_iff_eq_neg.mpr g.squareW]
  unfold mass U₀ cut rest
  linear_combination k h*j

theorem gain_v :
    orderOne h O (δ (P h)-c w*c (peak m t)*k h-c (peak m t)*c U) := by
  have co := g.site.co
  have two : (2:K)∈O := by simpa only [map_ofNat] using co (2:ℂ)
  have four : (4:K)∈O := by simpa only [map_ofNat] using co (4:ℂ)
  have ia : realInclusion m.a∈O := co _
  have il : realInclusion m.lam∈O := co _
  have iw : c w∈O := co _
  have ip : c (peak m t)∈O := co _
  have it : c t∈O := co _
  have rw : orderOne h O (W h-c w) := g.regular.1
  have rx : orderOne h O (X h-c w) := g.regular.2.1
  have dx : orderOne h O (X h-W h) := by simpa only [sub_sub_sub_cancel_right] using rx.sub rw
  have v1 := (g.shifts.2.1.sub g.shifts.1).byLeft (O.toSubring.mul_mem two ip)
  have v2 := dx.scale (O.toSubring.mul_mem two g.rest_mem)
  have v3 := (rw.byLeft (O.toSubring.mul_mem two ia)).scale (O.toSubring.sub_mem il
    (O.toSubring.mul_mem two g.regular.2.2))
  have v4 := g.shifts.2.2.byLeft (O.toSubring.mul_mem (O.toSubring.mul_mem four ia) iw)
  have v5 := g.shifts.1.byLeft (O.toSubring.mul_mem (O.toSubring.mul_mem four ia) it)
  have v6 := (g.site.tangent.inverse.scale (as_member g.site.eta)).byLeft
    (O.toSubring.mul_mem (O.toSubring.mul_mem four (as_member g.site.st.rx))
      (O.toSubring.pow_mem ia 2))
  have j := congrArg c g.facts.2.2.2.2
  have p : c (peak m t)= -4*realInclusion m.a*c t := by
    unfold c peak;rw [map_mul,map_mul,map_neg,map_ofNat];rfl
  simp only [c,map_mul,map_add,map_sub,map_ofNat] at j
  have v := ((((v1.add v2).add v3).sub v4).sub v5).sub v6
  rw [torqueCut] at v
  convert v using 1
  rw [dP]
  unfold rest cut
  change 2*c (peak m t)*(c U-c S)+2*c w*realInclusion m.a*(realInclusion m.lam-2*c V₀)-
    4*c S*realInclusion m.a*c t=c (peak m t)*c U at j
  linear_combination j-k h*c w*p

end First
end QSR.Integration.Ord.AxisField.Lower.LinearTk
