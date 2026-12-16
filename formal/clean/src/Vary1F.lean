import Perturb1F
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

noncomputable def linW (h : Ready u m) : K := k h^2*(δ (W h)+W h^2+q68 h)
noncomputable def z1 (h : Ready u m) : K := k h^2*(δ (X h)+W h^2+q68 h)
noncomputable def z2 (h : Ready u m) : K := k h^2*(δ (δ (X h))-2*W h*(W h^2+q68 h))
noncomputable def z3 (h : Ready u m) : K :=
  k h^2*(δ (δ (δ (X h)))+2*(W h^2+q68 h)*(3*W h^2+q68 h))

theorem inQ (h : Ready u m) : q68 h∈intrinsic h :=
  mul_mem ((intrinsic h).algebraMap_mem _) ((intrinsic h).algebraMap_mem _)

theorem inK (h : Ready u m) : k h^2∈intrinsic h :=
  pow_mem (show k h∈intrinsic h from (intrinsic_jets h 0).1) 2

theorem inZ1 (h : Ready u m) : z1 h∈intrinsic h :=
  mul_mem (inK h) (add_mem (add_mem (intrinsic_stable h _ (inX h)) (pow_mem (inW h) 2)) (inQ h))

theorem inZ2 (h : Ready u m) : z2 h∈intrinsic h :=
  mul_mem (inK h) (sub_mem (intrinsic_stable h _ (intrinsic_stable h _ (inX h)))
    (mul_mem (mul_mem (show (2:K)∈intrinsic h from by
       simpa only [map_ofNat] using (intrinsic h).algebraMap_mem (2:ℂ)) (inW h))
       (add_mem (pow_mem (inW h) 2) (inQ h))))

theorem powerK (h : Ready u m) : δ (k h^2)=2*X h*k h^2 := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have dk : δ (k h)=X h*k h := (div_mul_cancel₀ _ nk).symm
  rw [pow_two,Derivation.leibniz,dk,smul_eq_mul]
  ring

theorem dz1 (h : Ready u m) :
    z1 h=δ (correction h)-2*X h*correction h+linW h := by
  unfold z1 correction linW
  rw [Derivation.leibniz,powerK,map_sub,smul_eq_mul,smul_eq_mul]
  ring

theorem dq (h : Ready u m) : δ (q68 h)=0 := by
  unfold q68
  simp only [Derivation.leibniz,Derivation.map_algebraMap,smul_zero,add_zero]

theorem dz2 (h : Ready u m) :
    z2 h=δ (z1 h)-2*X h*z1 h-2*W h*linW h := by
  unfold z1 z2 linW
  rw [Derivation.leibniz,powerK]
  simp only [Derivation.leibniz,map_add,dq,Derivation.leibniz_pow,smul_eq_mul]
  norm_num
  ring

theorem dz3 (h : Ready u m) :
    z3 h=δ (z2 h)-2*X h*z2 h+(6*W h^2+2*q68 h)*linW h := by
  have two : δ (2:K)=0 := by simpa only [map_ofNat] using Derivation.map_algebraMap δ (2:ℂ)
  unfold z2 z3 linW
  rw [Derivation.leibniz,powerK]
  simp only [Derivation.leibniz,map_add,dq,Derivation.leibniz_pow,smul_eq_mul,map_sub,
      two]
  norm_num
  ring

variable {w t : ResidueField O}

theorem readW (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (rt : Reduces O (torque h) t) :
    Reduces O (linW h) (putConstant co (m.a:ℂ)*(putConstant co (m.lam:ℂ)-2*t)) := by
  have r := co.specialize (m.a:ℂ)
  have b := (r.mul ((co.specialize (m.lam:ℂ)).sub ((num O 2).mul rt))).sub
    ((r.pow 2).mul (st.pow 2))
  unfold linW
  rw [shearEq]
  simpa only [evalInc,Nat.cast_ofNat,zero_pow (by decide : 2≠0),mul_zero,sub_zero] using b

end QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
