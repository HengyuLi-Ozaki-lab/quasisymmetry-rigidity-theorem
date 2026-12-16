import GrowthTe
import ReadTe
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
variable {s U V₀ ρ z : ℂ}

theorem Tangent.regularize (g : Tangent h O w x t) {a : ℂ} {f : K}
    (mf : f∈intrinsic h) (ifr : f∈O) (na : a≠0)
    (rr : orderOne h O (δ f-c a*f)) (non : ∀ q : ℚ, 0<q → q<1 → -(q:ℂ)*x≠a) :
    orderOne h O f := by
  have m := (g.base.still _ mf ifr).sub (rr.residue g)
  rw [sub_sub_cancel,sub_zero] at m
  have one : c a*c a⁻¹=1 := by unfold c;rw [←map_mul,mul_inv_cancel₀ na,map_one]
  have z := smulW1f m (g.co a⁻¹)
  change Reduces O (c a*f*c a⁻¹) 0 at z
  rw [mul_right_comm,one,one_mul] at z
  exact g.closing mf z rr non

namespace RegTe
variable (b : RegTe h O w x t s U V₀)
include b

theorem next_eq (bc : (2*x-2*w)*z+U*s-2*(m.a:ℂ)*V₀+(m.a:ℂ)*m.lam-s^2=0) :
    let Y := shearChange h w
    let Z := k h*(Y-c s)
    δ (Z-c z)-c (2*x-2*w)*(Z-c z)=
      (X h-c x)*Z+devTe h (X h) x U*Y+c U*(Y-c s)-
      c (2*(m.a:ℂ))*devTe h (torque h/k h) t V₀-
      (Y-c s)*(Y+c s)-c ((m.a:ℂ)^2)*(k h)⁻¹^2 := by
  dsimp only
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have dk : δ (k h)=k h*X h := by unfold X;field_simp
  have dc : δ (c z)=0 := Derivation.map_algebraMap δ z
  rw [map_sub,dc,sub_zero,Derivation.leibniz,smul_eq_mul,smul_eq_mul,dk,
    sub_eq_iff_eq_add.mp b.da]
  have e := congrArg c bc
  unfold devTe remShear
  simp only [c,map_zero,map_mul,map_add,map_sub,map_ofNat,map_pow] at e ⊢
  have i := mul_inv_cancel₀ nk
  linear_combination e+((algebraMap ℂ K) (m.a:ℂ)*(algebraMap ℂ K) (m.lam:ℂ)-(shearChange h w)^2-(algebraMap ℂ K) (m.a:ℂ)^2*(k h)⁻¹^2)*i

theorem second (ng : ∀ q : ℚ, 0<q → q<1 → -(q:ℂ)*x≠x-2*w)
    (nj : ∀ q : ℚ, 0<q → q<1 → -(q:ℂ)*x≠2*x-2*w)
    (nn : 2*x-2*w≠0)
    (du : orderOne h O (devTe h (X h) x U))
    (dv : orderOne h O (devTe h (torque h/k h) t V₀))
    (bc : (2*x-2*w)*z+U*s-2*(m.a:ℂ)*V₀+(m.a:ℂ)*m.lam-s^2=0) :
    orderOne h O (k h*(shearChange h w-c s)-c z) := by
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mem := mul_mem (intrinsic_jets h 0).1 (dev_memTe (l (first_coords h).2.1) w s)
  have one := b.first ng
  have bd : k h*(shearChange h w-c s)∈O := one
  have ix : orderOne h O (X h-c x) := as_member b.ru
  apply b.toTangent.regularize (f:=k h*(shearChange h w-c s)-c z) (sub_mem mem ((intrinsic h).algebraMap_mem z))
    (O.toSubring.sub_mem bd (b.co z)) nn _ nj
  rw [b.next_eq bc]
  have k2 := b.toTangent.inverse.scale (as_member b.eta)
  rw [←pow_two] at k2
  exact (((((ix.scale bd).add (du.scale b.shear)).add (one.byLeft (b.co _))).sub
    (dv.byLeft (b.co _))).sub (one.scale (O.toSubring.add_mem b.shear (b.co _)))).sub
    (k2.byLeft (b.co _))

end RegTe
end QSR.Integration.Ord.AxisField.Lower.FastGe
