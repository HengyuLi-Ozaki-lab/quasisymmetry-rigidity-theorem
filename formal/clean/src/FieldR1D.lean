import Core1D
import HeadR1D
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT SmallAB FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 640000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open SmallAC

theorem fromR (r : Remaining) (rows : FieldRows h r) (s : Solo m r) (g : Good h O r)
    (v : Late h O r) :
    Reduces O (k h^2*(δ (X h)+3*W h*X h+q68 h-2*W h^2) +
      radial (algebraMap ℂ K) m r (W h) (torque h) (δ (torque h))) 0 := by
  have p := obtainedR r rows s g v
  unfold Small at p
  rw [readtopR1] at p
  refine unscale g.co (4*cst m) (mul_ne_zero (by norm_num) (nc m)) ?_
  have a := (map_ne_zero (algebraMap ℂ K)).mpr (na m)
  have b := (map_ne_zero (algebraMap ℂ K)).mpr (nb m)
  convert p using 1
  simp only [radial,rad,moment,force,cst,evalInc,q68,map_add,map_mul,map_ofNat,map_sub,map_div₀]
  field_simp
  ring

end QSR.Integration.Ord.AxisField.Lower.Bounded1
