import RiccatiGe
import RejectGe
import RootsGe

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGe
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 100000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}

variable {r : Remaining}

theorem Center.riccati (s : Center h r O w t) (g : Position h O w w t)
    (M : g.p.M=k h) (sm : short h O (X h-c w) ∧ short h O (torque h/k h-c t)) :
    2*g.T*w^2=m.lam*w^2-4*(m.a:ℂ)*t^2-2*g.U*t*w := by
  let z := shearChange h w-c (headRate m.a w t)
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have mz : z ∈ intrinsic h := by
    have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
    exact sub_mem (mul_mem mk
      (sub_mem (l (first_coords h).2.1) ((intrinsic h).algebraMap_mem _))) ((intrinsic h).algebraMap_mem _)
  have dz : δ z= -c w*z+(X h-c w)*shearChange h w-
        c (2*(m.a:ℂ))*(torque h/k h-c t)+(k h)⁻¹*remShear h w := s.shifted
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have dk : δ (k h)=k h*X h := by unfold X;field_simp
  have kd : δ (k h*z)= k h*((X h-c w)*z)+k h*((X h-c w)*z)+
      c (headRate m.a w t)*(k h*(X h-c w))-c (2*(m.a:ℂ))*(k h*(torque h/k h-c t))+remShear h w := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,dk,dz]
    unfold z
    field_simp
    ring
  have su : Reduces O (k h*((X h-c w)*z)) 0 := short_cross sm.1 (s.readChange sm)
  have rate := g.p.Λ.kill (mul_mem mk mz)
  have vx := g.vx.value
  have vt := g.vt.value
  rw [M] at vx vt
  rw [kd,map_add,map_sub,map_add,map_add,g.p.Λ.tiny su,zero_add,zero_add,
    g.p.Λ.scale,g.p.Λ.scale,vx,vt,project_value g.p.Λ s.readRem] at rate
  unfold headRate at rate
  have nw := s.nw
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  field_simp at rate
  apply mul_left_cancel₀ (mul_ne_zero na nw)
  linear_combination -rate

theorem Center.reading (s : Center h r O w t) (rows : FieldRows h r) : signature m r w t := by
  have sm : short h O (X h-c w) ∧ short h O (torque h/k h-c t) := by
    by_contra n
    obtain ⟨a,q,e,z,d,_,bd,nn⟩ := s.tangent.broken n 1 (one_mul _).symm
    rw [mul_one] at d
    exact s.reject rows a e z q d bd nn
  obtain ⟨g,e,z,d,M⟩ := s.tangent.full s.shear (one_mul _).symm sm
  exact s.applyRates rows g e d z (s.riccati g M sm)

end QSR.Integration.Ord.AxisField.Lower.FastGe
