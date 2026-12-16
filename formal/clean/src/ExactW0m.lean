import CheckGW0m
import FormsGW0m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1900000000
set_option maxRecDepth 300000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {R : ResidueField O}

theorem exactW0m (r : Remaining) (rows : FieldRows h r) :
    allGW0m (realInclusion m.a) (q68 h) (realInclusion m.lam) (W h)
      (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2))
      (realInclusion (r.m₂ 0)) (realInclusion (r.m₂ 1)) (realInclusion (r.m₂ 2))
      (realInclusion (r.f₃ 0)) (realInclusion (r.f₃ 1)) (realInclusion (r.f₃ 2))
      (realInclusion (r.f₃ 3)) (realInclusion r.n₂)
      (k h) (k h)⁻¹ (X h) (δ (X h)) (δ (δ (X h))) (δ (δ (δ (X h))))
      (V76 h) (δ (V76 h)) (δ (δ (V76 h))) (δ (δ (δ (V76 h)))) = 0 := by
  have gp : read55 h r pW1k = 0 := by
    change 2*(realInclusion m.a)^3*read55 h r originalP59 = 0
    have z : read55 h r originalP59 = 0 := rowP_zero h r rows
    rw [z,mul_zero]
  have gz : read55 h r originalG59 = 0 := by
    change read55 h r g57 / (3*(realInclusion m.a)^2*(k h)^8) = 0
    rw [g57_vanish h r rows,zero_div]
  have gh : read55 h r leftHW1j = 0 := by
    change 6*read55 h r HP74=0
    rw [vanish74 h r rows,mul_zero]
  have l : read55 h r lagW0m = 0 := by
    change 24*(realInclusion m.a)^5*read55 h r originalG59 -
      read55 h r alphaW0m * read55 h r pW1k -
      read55 h r betaW0m * δ (read55 h r pW1k) -
      read55 h r thetaW0m * read55 h r leftHW1j = 0
    rw [gz,gp,gh,map_zero,mul_zero,mul_zero,mul_zero,mul_zero,sub_zero,sub_zero,sub_zero]
  rw [check_equal h r lagW0m rhsW0m checkGW0m] at l
  obtain ⟨_,rx,rw',_⟩ := readS74 h r
  rw [←readVW1k h r,←rx,←rw']
  exact l

end QSR.Integration.Ord.AxisField.Lower
