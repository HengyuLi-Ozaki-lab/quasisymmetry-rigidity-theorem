import Tag0y

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bound0y
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}
variable {r : Remaining}

def A (h : Ready u m) (r : Remaining) := U₀ h * (2*X h-realInclusion (diff m r)*W h)

def F (h : Ready u m) := U₀ h * δ (W h)

def G (h : Ready u m) := U₀ h * (q68 h + W h^2)

theorem u_mem (h : Ready u m) : U₀ h∈intrinsic h := pow_mem (intrinsic_jets h 0).1 2

theorem x_mem (h : Ready u m) : X h∈intrinsic h := by
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  exact l (first_coords h).2.2.2

theorem w_mem (h : Ready u m) : W h∈intrinsic h := by
  have nu : U₀ h≠0 := pow_ne_zero 2 (inc_ne (curvature_nonzero h))
  have d := div_mem (mass_mem h) (u_mem h)
  change U₀ h*W h / U₀ h ∈ intrinsic h at d
  rw [mul_div_cancel_left₀ _ nu] at d
  exact d

theorem a_mem (h : Ready u m) (r : Remaining) : A h r∈intrinsic h :=
  mul_mem (u_mem h) (sub_mem (mul_mem (by rw [show (2:K)=1+1 by norm_num]; exact add_mem (one_mem _) (one_mem _)) (x_mem h))
    (mul_mem ((intrinsic h).algebraMap_mem (diff m r:ℂ)) (w_mem h)))

theorem G_value (h : Ready u m) :
    G h=P h-(realInclusion m.a)^2*(k h)⁻¹^2 := by
  rw [P_expand,div_eq_mul_inv,U₀,inv_pow,add_sub_cancel_right]; rfl

theorem F_value (h : Ready u m) :
    F h=realInclusion m.a*(realInclusion m.lam-2*torque h)-P h := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have e : δ (W h)+q68 h+W h^2=
        realInclusion m.a*realInclusion m.lam/k h^2-(realInclusion m.a)^2/k h^4-
        2*(realInclusion m.a*torque h/k h^2) := shear_law h
  rw [P_expand]
  unfold F U₀
  field_simp
  field_simp at e
  apply mul_left_cancel₀ (pow_ne_zero 4 nk)
  linear_combination e

theorem radial_law {E : Type} [Field E] {a b l p z w x d : E} (na : a≠0) :
    radial a b l p 0 z x d w =
      a*(4*d+12*w*x-6*(p-b*z/a)*w^2+
        (6*(p-b*z/a)-4-(4*p-2*b*z/a-b*l))*(a*b+w^2)) := by
  unfold FaceZ.radial
  field_simp
  ring

theorem identity (h : Ready u m) (r : Remaining) (q : r.p₂ 1=0) :
    label h r = realInclusion m.a*(4*δ (X h)+12*W h*X h-6*realInclusion (diff m r)*W h^2+
      (6*realInclusion (diff m r)-4-realInclusion (tag m r))*(q68 h+W h^2)) := by
  unfold label diff tag q68
  simp only [q,map_zero,map_mul,map_sub,map_div₀,map_ofNat]
  exact radial_law ((map_ne_zero realInclusion).mpr m.a_ne)

theorem rate (h : Ready u m) (r : Remaining) (q : r.p₂ 1=0) :
    δ (A h r)=(2*X h-3*W h)*A h r+
      ((U₀ h*label h r)/(2*realInclusion m.a)-realInclusion (diff m r)*F h-
        (6*realInclusion (diff m r)-4-realInclusion (tag m r))*G h/2) := by
  have na := (map_ne_zero realInclusion).mpr m.a_ne
  have cn : δ (realInclusion (diff m r))=0 := Derivation.map_algebraMap δ (diff m r:ℂ)
  rw [identity h r q]
  unfold A F G
  rw [Derivation.leibniz,du,map_sub,Derivation.leibniz,Derivation.leibniz,twoD,cn]
  simp only [smul_eq_mul]
  field_simp
  ring

end QSR.Integration.Ord.AxisField.Lower.Bound0y
