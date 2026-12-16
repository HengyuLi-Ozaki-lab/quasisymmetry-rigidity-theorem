import Projection2l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {h : Ready u m} {O : ValuationSubring K} {η : K}
  {x y e p : ResidueField O}

theorem restore2m (g : Tangent69 h O η) (de : Reduces O (δ η) (-p))
    (r : Pair74 h O η (η⁻¹*η⁻¹) x y) :
    Pair74 h O η 1 x (y+2*p*x) := by
  obtain ⟨z,mz,rz,dz⟩ := r
  refine ⟨η⁻¹*η⁻¹*z,mul_mem (mul_mem (inv_mem g.inside) (inv_mem g.inside)) mz,
    by rw [one_mul];exact rz,?_⟩
  have f := (dz.sub (de.mul rz)).sub (de.mul rz)
  convert f using 1
  · rw [one_mul]
    have f := congrArg δ (mul_inv_cancel₀ g.ne)
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.map_one_eq_zero] at f
    simp only [Derivation.leibniz,smul_eq_mul]
    linear_combination 2*η⁻¹*z*f
  · ring

theorem compare2m (g : Tangent69 h O η) (de : Reduces O (δ η) 0)
    (r : Pair74 h O η (η⁻¹*η⁻¹) x y) (d : Pair74 h O η 1 x e) : y=e := by
  have r' := restore2m g (p:=0) (by rw [neg_zero]; exact de) r
  have s := (subW1e r' d).zero g (sub_self x)
  linear_combination s

end QSR.Integration.Ord.AxisField.Lower
