import InitialTe
import TwoFracJTc
import SevenFracJTc

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastTc
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 100000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}


open FastGe FastGf
variable {r : Remaining}

theorem twoPivot {y U V B : ℂ} (ny : y≠3)
    (R : ((((-4) * (y - 3)) * ((((-9) * U) + ((12 * V) * y)) - (10 * V))) / 3) = 0) (H : ((4 * (((((((-27) * U) * y) - (9 * U)) + ((21 * V) * (y ^ 2))) - ((11 * V) * y)) + (4 * V))) / 3) = 0) (J : ((-4) * ((((((((((-27) * B) * U) + (((36 * B) * V) * y)) - ((30 * B) * V)) + ((36 * U) * y)) + (36 * U)) + ((12 * V) * (y ^ 2))) - ((20 * V) * y)) - (80 * V))) = 0)
    (nn : U≠0 ∨ V≠0) : False := by
  rcases nn with p|p
  · apply mul_ne_zero (sub_ne_zero.mpr ny) p
    linear_combination ((-5*y/4224 - 19/4224)*(28*y^2 - 44*y/3 + 16/3) + (5*y/50688 + 53/152064)*(-144*B*y + 120*B - 48*y^2 + 80*y + 320))*R+(-4*(5*y/4224 + 19/4224)*(y - 1*3)*(12*y - 10)/3)*H+(-4*(-5*y/50688 - 53/152064)*(y - 1*3)*(12*y - 10)/3)*J
  · apply mul_ne_zero (sub_ne_zero.mpr ny) p
    linear_combination (-(-36*y - 12)*(-5*y/4224 - 19/4224) - (5*y/50688 + 53/152064)*(108*B - 144*y - 144))*R+((-5*y/4224 - 19/4224)*(12*y - 36))*H+((5*y/50688 + 53/152064)*(12*y - 36))*J

theorem twoFirst (s : Two h r O w x t) (rows : FieldRows h r) :
    orderOne h O (X h-c x) ∧ orderOne h O (torque h/k h-c t) := by
  by_contra n
  obtain ⟨g,q,e,z,d,p,b,v⟩ := s.tangent.overOne n _ s.scale
  have mt := as_member s.st.rt
  have ok := fixTwofrac s g e z
  have ny : g.d≠3 := by
    have he : g.d=((q*(2/3):ℚ):ℂ) := by push_cast;exact d
    rw [he]
    exact_mod_cast (by linarith : q*(2/3)≠3)
  exact twoPivot ny (readTwoFracR r g s.nw ok s.e (rowR_small r rows s.st.base mt))
    (readTwoFracH r g s.nw ok s.e (rowH_small r rows s.st.base mt))
    (readTwoFracJ r g s.nw ok s.e (rowJ_small r rows s.st.base mt)) (s.nonzero g v)

theorem sevenPivot {y U V B : ℂ} (ny : y≠3)
    (R : (((y - 3) * ((((-72) * U) + ((8 * V) * y)) - (3 * V))) / 16) = 0) (H : ((-((((((96 * U) * y) + (648 * U)) + ((160 * V) * (y ^ 2))) - ((132 * V) * y)) + (9 * V))) / 32) = 0) (J : ((3 * ((((((((((-3456) * B) * U) + (((384 * B) * V) * y)) - ((144 * B) * V)) + ((1440 * U) * y)) - (22584 * U)) + ((128 * V) * (y ^ 2))) + ((1620 * V) * y)) + (705 * V))) / 256) = 0)
    (nn : U≠0 ∨ V≠0) : False := by
  rcases nn with p|p
  · apply mul_ne_zero (sub_ne_zero.mpr ny) p
    linear_combination ((22745504/3813145875 - 646144*y/141227625)*(-5*y^2 + 33*y/8 - 9/32) + (-82706432*y/11439437625 - 14864384/1271048625)*(9*B*y/2 - 27*B/16 + 3*y^2/2 + 1215*y/64 + 2115/256))*R+((646144*y/141227625 - 22745504/3813145875)*(y - 1*3)*(8*y - 3)/16)*H+((82706432*y/11439437625 + 14864384/1271048625)*(y - 1*3)*(8*y - 3)/16)*J
  · apply mul_ne_zero (sub_ne_zero.mpr ny) p
    linear_combination (-(22745504/3813145875 - 646144*y/141227625)*(-3*y - 81/4) - (-82706432*y/11439437625 - 14864384/1271048625)*(-81*B/2 + 135*y/8 - 8469/32))*R+((22745504/3813145875 - 646144*y/141227625)*(27/2 - 9*y/2))*H+((27/2 - 9*y/2)*(-82706432*y/11439437625 - 14864384/1271048625))*J

theorem sevenFirst (s : Seven h r O w x t) (rows : FieldRows h r) :
    orderOne h O (X h-c x) ∧ orderOne h O (torque h/k h-c t) := by
  by_contra n
  obtain ⟨g,q,e,z,d,p,b,v⟩ := s.tangent.overOne n _ s.scale
  have mt := as_member s.st.rt
  have ok := fixSevenfrac s g e z
  have ny : g.d≠3 := by
    have he : g.d=((q*(7/16):ℚ):ℂ) := by push_cast;exact d
    rw [he]
    exact_mod_cast (by linarith : q*(7/16)≠3)
  exact sevenPivot ny (readSevenFracR r g s.nw ok s.e (rowR_small r rows s.st.base mt))
    (readSevenFracH r g s.nw ok s.e (rowH_small r rows s.st.base mt))
    (readSevenFracJ r g s.nw ok s.e (rowJ_small r rows s.st.base mt)) (s.nonzero g v)

end QSR.Integration.Ord.AxisField.Lower.FastTc
