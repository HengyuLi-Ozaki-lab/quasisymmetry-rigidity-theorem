import Last1D
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT SmallAB FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open SmallAC Bounded1

theorem normalizeR (h : Ready u m) (r : Remaining) :
    algebraMap ℂ K (4*cst m)*(k h^2*(δ (X h)+3*W h*X h+q68 h-2*W h^2) +
      radial (algebraMap ℂ K) m r (W h) (torque h) (δ (torque h))) =
      readW0q h r topR1 := by
  have a := (map_ne_zero (algebraMap ℂ K)).mpr (na m)
  have b := (map_ne_zero (algebraMap ℂ K)).mpr (nb m)
  rw [readtopR1]
  simp only [radial,rad,moment,force,cst,evalInc,q68,map_add,map_mul,map_ofNat,map_sub,map_div₀]
  field_simp
  ring



end QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
