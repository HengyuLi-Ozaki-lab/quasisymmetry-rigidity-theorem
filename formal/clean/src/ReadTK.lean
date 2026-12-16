import DataTK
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
namespace CommonTK
open FaceZ





set_option maxHeartbeats 2400000000
set_option maxRecDepth 500000
theorem low :
    CommonTA.test true 7 4 ((runCode (head.term source)).plus lowered.neg)=true := by
  decide +kernel

variable {η : K} {R Z T : ResidueField O}
theorem read_low (r : Remaining) (rows : FieldRows h r) (g : ClockW0j h O η R)
    (rw : Reduces O (η*W h) (-R)) (rz : Reduces O (X h/k h) Z)
    (rt : Reduces O ((k h)⁻¹*torque h) T) :
    Reduces O (η^7*(X h/k h)^4*readW0q h r (head.term source)) 0 := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nx := right_ne_zero_of_mul_eq_one g.one
  have eq : η*(X h/k h)=(k h)⁻¹ := by rw [←mul_div_assoc,g.one,one_div]
  have b := CommonTA.physical (q:=true) r g (as_member rw) g.te
    (as_member rz) (div_ne_zero nx nk) (by
      rw [show CommonTA.center true=1 by rfl,pow_one,eq,inv_mul_cancel₀ nk]) (by
      rw [show CommonTA.grad true=0 by rfl,pow_zero,mul_one]) (by
      rw [eq];exact as_member rt)
  have c := (runCode_spec h r (head.term source)).plus (loweredCorrect r rows).neg
  rw [neg_zero,add_zero] at c
  exact b.transfer c low

end CommonTK
end QSR.Integration.Ord.AxisField.Lower
