import HeadsZ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 35000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace FaceZ


noncomputable def speed (h : Ready u m) := δ (torque h)/torque h

theorem speedRate (h : Ready u m) :
    δ (speed h)=δ (δ (torque h))/torque h-speed h^2 := by
  simp only [speed,div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,smul_eq_mul]
  ring

theorem up (r : Remaining) (rows : FieldRows h r)
    {s t : K} (g : Box O s t 2 (symbolW0q h r)) (eq : s^2*t*torque h=1) :
    Reduces O (4*W h*X h-4*W h^2+2*q68 h+8*(δ (speed h)+speed h^2)
      +(20*W h-16*X h)*speed h+8*speed h^2) 0 ∧
    Reduces O (26*W h*speed h-(10*W h^2+2*q68 h)) 0 := by
  have p := upRFace r rows g
  have u := upHFace r rows g
  have nz : torque h ≠ 0 := right_ne_zero_of_mul (eq.symm ▸ one_ne_zero : s^2*t*torque h ≠ 0)
  have t0 := eq_inv_of_mul_eq_one_left eq
  rw [upRRead,show s^4*t^2=(s^2*t)^2 by ring,t0,inv_pow,←div_eq_inv_mul] at p
  rw [upHRead,show s^6*t^3=(s^2*t)^3 by ring,t0,inv_pow,←div_eq_inv_mul] at u
  have c : q68 h=realInclusion m.a*realInclusion m.b := rfl
  rw [c,speedRate,sub_add_cancel]
  constructor
  · convert p using 1
    unfold speed
    field_simp [nz]
    <;> ring
  · convert u using 1
    unfold speed
    field_simp [nz]
    <;> ring

noncomputable def radial {F : Type} [Field F] (a b l p q r x d w : F) :=
  12*a*w*x-4*a*w^2-4*a^2*b+4*a*d-4*a*b^2*r+2*a^2*b*p-6*a*b*q*w+a^2*b^2*l+
    a*b*l*w^2-4*a*p*w^2+2*b*r*w^2

noncomputable def label (h : Ready u m) (r : Remaining) :=
  radial (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam)
    (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2))
    (X h) (δ (X h)) (W h)

theorem down (r : Remaining) (rows : FieldRows h r)
    {s t : K} (g : Box O s t 0 (symbolW0q h r)) (sk : s*t*k h=1) (eq : t*torque h=1) :
    Reduces O (label h r) 0 ∧
    Reduces O (6*W h^2-12*W h*X h+2*q68 h+2*δ (X h)+8*X h^2+
      (2*X h-W h)*speed h-(δ (speed h)+speed h^2)) 0 := by
  have p := downRFace r rows g
  have u := downHFace r rows g
  have nz : torque h ≠ 0 := right_ne_zero_of_mul (eq.symm ▸ one_ne_zero : t*torque h ≠ 0)
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  rw [downRRead,←mul_pow,eq_inv_of_mul_eq_one_left sk,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ nk)] at p
  rw [downHRead,show s^2*t^3=t*(s*t)^2 by ring,eq_inv_of_mul_eq_one_left sk,inv_pow,
    mul_assoc,inv_mul_cancel_left₀ (pow_ne_zero _ nk),eq_inv_of_mul_eq_one_left eq,←div_eq_inv_mul] at u
  refine ⟨p,?_⟩
  have c : q68 h=realInclusion m.a*realInclusion m.b := rfl
  rw [c,speedRate,sub_add_cancel]
  convert u using 1
  unfold speed
  field_simp [nz]
  <;> ring


end FaceZ
end QSR.Integration.Ord.AxisField.Lower
