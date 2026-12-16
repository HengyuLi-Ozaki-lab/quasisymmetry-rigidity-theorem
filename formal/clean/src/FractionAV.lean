import MovingAV
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.EulerAV
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {i j k l : ℤ} {n p : ℕ} {x y a b c d f r s : ResidueField O}

open JointAR StationAV RawAP RawAU FourthAT ChainAW


theorem fraction {F : Type} [_root_.Field F] {t den x v y u r : F}
    (nt : t≠0) (hd : den≠0)
    (id : (u-x+y)*den*t+v*t+r=0) :
    u= -(v+r/t)/den+x-y := by
  suffices u-x+y= -(v+r/t)/den by linear_combination this
  rw [eq_div_iff hd]
  apply mul_right_cancel₀ nt
  rw [neg_mul,add_mul v (r/t) t,div_mul_cancel₀ _ nt]
  linear_combination id

end QSR.Integration.Ord.AxisField.Lower.EulerAV
