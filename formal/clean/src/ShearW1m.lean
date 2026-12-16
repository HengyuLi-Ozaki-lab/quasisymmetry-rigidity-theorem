import PhysicalW1m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

variable {x y z D : ResidueField O} {γ v : K}

theorem shearW1m (base : ∀ z∈FW1g h, z∈O) (st : Reduces O (k h)⁻¹ 0) (nu : U h≠0) :
    OrderW1m O (xkW1m h) (ykW1m h) (zkW1m h) 4 (timeW1m (U h)⁻¹ (W h)+2) := by
  have co : ConstantsIn O := fun z => base _ ((FW1g h).algebraMap_mem z)
  have ma : realInclusion m.a∈O := co (m.a:ℂ)
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have na : realInclusion m.a≠0 := (map_ne_zero (algebraMap ℂ K)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have ca := O.toSubring.mul_mem (show (2:K)∈O from natCast_mem O.toSubring 2) (O.pow_mem ma 2)
  have t := ((zmemW1m O (xkW1m h) (ykW1m h) (zkW1m h)).scale ca).scale (O.pow_mem (as_member st) 4)
  have t' := t.scale (shearIW1i h base st)
  rw [zkW1m,div_mul_cancel₀ _ (mul_ne_zero two_ne_zero (pow_ne_zero _ na)),
    mul_assoc _ (k h^4),←mul_pow,mul_inv_cancel₀ nk,one_pow,mul_one,
    mul_add,mul_left_comm (U h)⁻¹ 2,inv_mul_cancel₀ nu,mul_one] at t'
  exact t'

end QSR.Integration.Ord.AxisField.Lower
