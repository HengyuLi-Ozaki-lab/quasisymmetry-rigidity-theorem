import BandTl
import Final0an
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

noncomputable def adjusted (h : Ready u m) (r : Remaining) (b : ℝ) :=
  energy h r-defect h b^2

theorem adjusted_eq (h : Ready u m) (r : Remaining) (b : ℝ) :
    adjusted h r b=2*realInclusion b*(pred h*δ (P h))-(realInclusion b)^2*pred h^2+
      q68 h*realInclusion (alpha m r)*U₀ h-realInclusion (lin m r)*P h := by
  unfold adjusted defect energy
  ring

theorem adjusted_finite (rows : FieldRows h r) (closed : intrinsic h=L h 3)
    (rank : Algebra.trdeg ℂ (intrinsic h)≤1)
    (co : ConstantsIn O) (ik : k h∈O) (ip : P h∈O) (iu : δ (U₀ h)∈O) (b : ℝ) :
    adjusted h r b∈O := by
  have coR (x : ℝ) : realInclusion x∈O := co _
  have dv : pred h*δ (P h)∈O := Finite0an.product_regular r rows closed rank co ik ip iu
  have two : (2:K)∈O := by simpa only [map_ofNat] using co (2:ℂ)
  have d : pred h∈O := O.toSubring.sub_mem iu
    (O.toSubring.mul_mem two (mass_mem_of_regular co ik ip))
  rw [adjusted_eq]
  exact O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem
    (O.toSubring.mul_mem (O.toSubring.mul_mem two (coR b)) dv)
    (O.toSubring.mul_mem (O.toSubring.pow_mem (coR b) _) (O.toSubring.pow_mem d _)))
    (O.toSubring.mul_mem (O.toSubring.mul_mem (c_mem h co) (coR _))
      (O.toSubring.pow_mem ik 2))) (O.toSubring.mul_mem (coR _) ip)

theorem First.at_infinity (g : First h r O w t S U V₀) {b : ℝ} (s : Speed m r b) :
    adjusted h r b∈O := O.toSubring.sub_mem g.energy_mem (O.toSubring.pow_mem (g.defect_mem s) 2)

theorem First.value (g : First h r O w t S U V₀) (a : ℝ) :
    Reduces O ((P h+realInclusion a)^2/U₀ h) (putConstant g.site.co (alpha m r:ℂ)) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have b := smulW1f g.site.eta (O.toSubring.add_mem g.rest_mem
    (show realInclusion a∈O from g.site.co _))
  have v := b.add (g.site.co.specialize (peak m t))
  rw [zero_add] at v
  have d : Reduces O ((P h+realInclusion a)/k h) (putConstant g.site.co (peak m t)) := by
    convert v using 1
    unfold rest c
    field_simp;ring
  have v2 := d.pow 2
  rw [div_pow,←map_pow,g.facts.2.2.1] at v2
  exact v2

end QSR.Integration.Ord.AxisField.Lower.LinearTk
