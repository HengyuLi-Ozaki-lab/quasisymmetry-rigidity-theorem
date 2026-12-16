import JetsTO
import CoefTO
import SplitHTO
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTO
open FaceZ





open CommonTL Time0s Time0t CommonTN

theorem readH {r : Remaining} {t c z : ℝ} (s : Sheet h t c z) (rows : FieldRows h r)
    (q : r.p₂ 1=0) (rel : m.a*r.f₃ 1-3*m.a*r.m₂ 1-m.b*r.f₃ 3=0)
    (co : ConstantsIn O) (out : k h∉O) :
    (colH2.read (fields m r t c z))=0 ∧
    (colH3.read (fields m r t c z))=0 ∧
    (colH4.read (fields m r t c z))=0 ∧
    (colH5.read (fields m r t c z))=0 ∧
    (colH6.read (fields m r t c z))=0 ∧
    (colH7.read (fields m r t c z))=0 := by
  have e := fromH r rows
  rw [change_chart s q,expr_equal68 _ _ _ _ checkH] at e
  let κ := stage h r t c z
  change quotH.read κ*transfer.read κ+(skew.read κ)+(U₀ h)^2*horH.read κ=0 at e
  rw [show transfer.read κ=0 from transferred s r,mul_zero,(show skew.read κ=0 from unskew t c z rel h),zero_add,zero_add] at e
  have nk : U₀ h ≠ 0 := pow_ne_zero _ (inc_ne (curvature_nonzero h))
  have b := (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 nk)
  change ((fixed colH2).read κ)+(U₀ h)*(((fixed colH3).read κ)+(U₀ h)*(((fixed colH4).read κ)+(U₀ h)*(((fixed colH5).read κ)+(U₀ h)*(((fixed colH6).read κ)+(U₀ h)*(((fixed colH7).read κ))))))=0 at b
  unfold κ at b
  simp only [fixed_read] at b
  exact coefficients _ (trans co out) _ _ _ _ _ _ b

end CommonTO
end QSR.Integration.Ord.AxisField.Lower
