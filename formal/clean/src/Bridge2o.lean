import Slots2o
import Sound2o
import Plan2o
import FinalW0q
import Final2n

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000

namespace PackT
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K}

theorem equations2o_zero (rows : FieldRows h r) :
    ∀ i, readW0q h r (equations2o i) = 0 := by
  intro i
  by_cases z : i < 9
  · interval_cases i
    · exact vanishF2W0q h r rows
    · exact vanishR3W0q h r rows
    · exact vanishR2W0q h r rows
    · exact vanishR1W0q h r rows
    · exact vanishR0W0q h r rows
    · exact vanishX1W0q h r rows
    · exact vanishY0W0q h r rows
    · exact vanishY1W0q h r rows
    · exact vanishY2W0q h r rows
  · have he : equations2o i = .lit 0 := by
      unfold equations2o
      split_ifs <;> first | rfl | omega
    rw [he]
    exact Nat.cast_zero

theorem tiny2o {x y k : K} (nk : k ≠ 0) (ik : Reduces O k⁻¹ 0)
    (a : x*k^2 ∈ O) (b : k⁻¹ ^ 7 * y ∈ O) :
    Reduces O (x ^ 4 * y) 0 := by
  have z := smulW1f ik (O.toSubring.mul_mem (O.pow_mem a 4) b)
  have zz : k⁻¹ * ((x*k^2)^4 * (k⁻¹^7*y)) = x^4*y := by
    field_simp <;> ring
  rw [zz] at z
  exact z

theorem bridge2o (rows : FieldRows h r) (co : ConstantsIn O)
    {v t p c q z : ResidueField O}
    (g : Tangent69 h O (X h)⁻¹) (ik : Reduces O (k h)⁻¹ 0)
    (mw : W h ∈ O) (mu : U h ∈ O) (f : FaceW2 h O co v t p c q z)
    (check : inspectPlan2o equations2o total2o rhs2o = true) :
    Reduces O ((X h)⁻¹ ^ 4 * readW0q h r rhs2o) 0 := by
  have b := result2o h r equations2o (scaled2o r (jets2o co g ik mw mu f))
    (equations2o_zero h r rows) total2o rhs2o check
  exact tiny2o (inc_ne (curvature_nonzero h)) ik (as_member f.speed) b

end PackT
end QSR.Integration.Ord.AxisField.Lower
