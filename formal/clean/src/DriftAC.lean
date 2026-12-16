import ExpandAC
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
namespace SmallAC
open FaceZ




open LiftAA

theorem tail (co : ConstantsIn O) (sk : Reduces O (k h)⁻¹ 0)
    (sm : Reduces O (torque h/k h) 0) (st : Reduces O (torque h)⁻¹ 0) (nt : torque h≠0) :
    Reduces O (scale h*(δ (W h)+q68 h+W h^2)) 0 := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have z : uA h*vA h=(torque h)⁻¹ := by
    unfold uA vA
    field_simp
    <;> ring
  have e : uA h^3*vA h^2=uA h*(uA h*vA h)^2 := by ring
  have mu : uA h∈O := by
    have u := O.toSubring.mul_mem (as_member sm) (as_member sk)
    rw [div_eq_mul_inv] at u
    change torque h/(k h)^2∈O
    rwa [div_eq_mul_inv,←inv_pow,pow_two,←mul_assoc]
  have ma : realInclusion m.a∈O := co _
  have ml : realInclusion m.lam∈O := co _
  have t := smulW1f st (O.toSubring.sub_mem
    (O.toSubring.sub_mem
      (O.toSubring.mul_mem (O.toSubring.mul_mem ma ml) (as_member st))
      (O.toSubring.mul_mem (O.pow_mem ma 2)
        (O.toSubring.mul_mem mu (O.pow_mem (as_member st) 2))))
      (O.toSubring.mul_mem (show (2:K)∈O from natCast_mem O.toSubring 2) ma))
  rw [dw nt,mul_assoc ((realInclusion m.a)^2),e,z]
  rw [show scale h=vA h from rfl]
  rw [←z] at t
  rw [←z]
  convert t using 1
  ring

theorem derivScale (nt : torque h≠0) :
    δ (scale h)=2*(X h-speed h)*scale h := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nd : ratio h 2 2≠0 := div_ne_zero (pow_ne_zero _ nt) (pow_ne_zero _ nk)
  have e : scale h=(ratio h 2 2)⁻¹ := by unfold scale ratio;rw [div_pow,inv_div]
  rw [e,Derivation.leibniz_inv,derivative_ratio nt,smul_eq_mul]
  simp only [Nat.cast_ofNat]
  field_simp
  <;> ring

theorem derivCoef {r : Remaining} (nt : torque h≠0) (v : Tags m r) :
    δ (coef h r)=(2*(X h-speed h)-3*W h)*coef h r+drift h r-
      scale h*(δ (W h)+q68 h+W h^2)*hub m r := by
  unfold coef drift gap
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivScale nt,
    map_sub,Derivation.leibniz _ (hub m r),smul_eq_mul,smul_eq_mul,v.val,Derivation.map_algebraMap]
  ring

theorem coefMem (h : Ready u m) (r : Remaining) (v : Tags m r) :
    coef h r∈intrinsic h := by
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  unfold coef scale gap
  rw [v.val]
  exact mul_mem (pow_mem (div_mem (intrinsic_jets h 0).1 (torsion_mem h)) _)
    (sub_mem (l (first_coords h).2.2.2)
      (mul_mem ((intrinsic h).algebraMap_mem _) (l (first_coords h).2.1)))

end SmallAC
end QSR.Integration.Ord.AxisField.Lower
