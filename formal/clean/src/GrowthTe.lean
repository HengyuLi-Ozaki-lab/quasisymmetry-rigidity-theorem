import InitialTe
import LiftGi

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

variable {f g : K} {s U V₀ ρ : ℂ}

theorem orderOne.add (v : orderOne h O f) (u : orderOne h O g) : orderOne h O (f+g) := by
  unfold orderOne
  rw [mul_add]
  exact O.toSubring.add_mem v u

theorem orderOne.sub (v : orderOne h O f) (u : orderOne h O g) : orderOne h O (f-g) := by
  unfold orderOne
  rw [mul_sub]
  exact O.toSubring.sub_mem v u

theorem orderOne.scale (v : orderOne h O f) (u : g∈O) : orderOne h O (f*g) := by
  unfold orderOne
  rw [←mul_assoc]
  exact O.toSubring.mul_mem v u

theorem orderOne.byLeft (v : orderOne h O f) (u : g∈O) : orderOne h O (g*f) := by
  rw [mul_comm]
  exact v.scale u

theorem orderOne.residue (v : orderOne h O f) (g : Tangent h O w x t) : Reduces O f 0 := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have η : Reduces O (k h)⁻¹ 0 := (small_iff (inv_ne_zero nk)).mpr (by rw [inv_inv];exact g.base.out)
  simpa only [inv_mul_cancel_left₀ nk] using smulW1f η (show k h*f∈O from v)

theorem Tangent.inverse (g : Tangent h O w x t) : orderOne h O (k h)⁻¹ := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  unfold orderOne
  rw [mul_inv_cancel₀ nk]
  exact O.one_mem

theorem Tangent.closing (g : Tangent h O w x t) {a : ℂ}
    (mf : f∈intrinsic h) (r : Reduces O f 0)
    (rr : orderOne h O (δ f-c a*f)) (non : ∀ q : ℚ, 0<q → q<1 → -(q:ℂ)*x≠a) :
    orderOne h O f := by
  by_contra bad
  obtain ⟨nz,ih⟩ := leading_bad h O bad
  obtain ⟨q,hq,bq,rz⟩ := g.leading_slope mf r bad
  have m := smulW1f ih (show k h*(δ f-c a*f)∈O from rr)
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  rw [show (k h*f)⁻¹*(k h*(δ f-c a*f))=δ f/f-c a by field_simp;ring] at m
  have e := (rz.sub (g.co.specialize a)).unique m
  exact non q hq bq ((putConstant g.co).injective (sub_eq_zero.mp e))

structure RegTe (h : Ready u m) (O : ValuationSubring K) (w x t s U V₀ : ℂ) : Prop
    extends Tangent h O w x t where
  sq : w^2= -(m.a:ℂ)*m.b
  balance : (x-2*w)*s=2*(m.a:ℂ)*t
  rw : Reduces O (shearChange h w) (putConstant co s)
  ru : Reduces O (k h*(X h-c x)) (putConstant co U)
  rv : Reduces O (k h*(torque h/k h-c t)) (putConstant co V₀)

namespace RegTe
variable (b : RegTe h O w x t s U V₀)
include b

theorem da :
    δ (shearChange h w-c s)-c (x-2*w)*(shearChange h w-c s)=
      (X h-c x)*shearChange h w-c (2*(m.a:ℂ))*(torque h/k h-c t)+(k h)⁻¹*remShear h w := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have id : c w^2 = -q68 h := by
    unfold c q68
    rw [←map_pow,b.sq,map_mul,map_neg,neg_mul]
  have dw : δ (W h) = c m.a*c m.lam/k h^2-(c m.a)^2/k h^4-
      2*(c m.a*torque h/k h^2)+c w^2-W h^2 := by
    rw [id]
    change δ (W h) = realInclusion m.a*realInclusion m.lam/k h^2-(realInclusion m.a)^2/k h^4-
      2*(realInclusion m.a*torque h/k h^2)+ -q68 h-W h^2
    have law : δ (W h)+q68 h+W h^2=
        realInclusion m.a*realInclusion m.lam/k h^2-(realInclusion m.a)^2/k h^4-2*(realInclusion m.a*torque h/k h^2) := shear_law h
    linear_combination law
  have f (a : ℂ) : δ (c a)=0 := Derivation.map_algebraMap δ a
  have e := congrArg c b.balance
  unfold remShear shearChange
  rw [map_sub,f,sub_zero,Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_sub,f,sub_zero,dw]
  simp only [c,map_mul,map_sub,map_ofNat,map_pow,X] at e ⊢
  field_simp
  linear_combination (k h)^12*e

theorem eta : Reduces O (k h)⁻¹ 0 := b.toTangent.inverse.residue b.toTangent

theorem rem : remShear h w∈O := by
  unfold remShear
  exact O.toSubring.sub_mem (O.toSubring.sub_mem (b.co _) (O.pow_mem b.shear 2))
    (O.toSubring.mul_mem (b.co _) (O.pow_mem (as_member b.eta) 2))

theorem first (ng : ∀ q : ℚ, 0<q → q<1 → -(q:ℂ)*x≠x-2*w) :
    orderOne h O (shearChange h w-c s) := by
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have m := sub_mem (mul_mem (intrinsic_jets h 0).1
    (sub_mem (l (first_coords h).2.1) ((intrinsic h).algebraMap_mem w))) ((intrinsic h).algebraMap_mem s)
  have tiny := b.rw.sub (b.co.specialize s)
  rw [sub_self] at tiny
  apply b.toTangent.closing (f:=shearChange h w-c s) m tiny _ ng
  rw [b.da]
  have a : orderOne h O (X h-c x) := as_member b.ru
  have d : orderOne h O (torque h/k h-c t) := as_member b.rv
  exact ((a.scale b.shear).sub (d.byLeft (b.co _))).add (b.toTangent.inverse.scale b.rem)

end RegTe
end QSR.Integration.Ord.AxisField.Lower.FastGe
