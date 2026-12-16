import UnitGGe
import UnitRGe
import UnitHGe
import UnitJGe
import BindGe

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

theorem splitRates {a w t l U V C : ℂ} (na : a≠0)
    (v : 2*V*w^2=l*w^2-4*a*t^2-2*U*t*w)
    (R : -8*a*(-4*t^2*U*w-61*t^2*a*t-U*w-2*V*t*w^2+a*t+l*t*w^2)=0)
    (H : 2*(240*(t^2)^2*a^3+20*t^2*U*a^2*t*w+4*t^2*V*a^2*w^2+36*t^2*a^3-
      2*t^2*a^2*l*w^2+8*U*a^2*t*w-36*a^3-C)=0)
    (G : C+62*(t^2)^2*a^3+46*t^2*a^3+33*a^3=0) :
    54*(t^2)^2-30*t^2+1=0 := by
  apply mul_left_cancel₀ (show -3*a^3≠0 from mul_ne_zero (by norm_num) (pow_ne_zero _ na))
  linear_combination H/2-a*t*R+G+6*a^2*t^2*v

noncomputable def mix (m : Mark Ω B Ψ) (r : Remaining) (w : ℂ) : ℂ :=
    2*r.K₀*(m.a:ℂ)^2*w^2-6*(m.a:ℂ)^3*r.f₃ 0+16*(m.a:ℂ)^3*r.m₂ 0+
    6*(m.a:ℂ)^2*r.f₃ 1*w+(m.a:ℂ)^2*m.lam*w^2-18*(m.a:ℂ)^2*r.m₂ 1*w-
    6*(m.a:ℂ)*r.f₃ 2*w^2+20*(m.a:ℂ)*r.m₂ 2*w^2+6*r.f₃ 3*w^3

noncomputable def mid (m : Mark Ω B Ψ) (r : Remaining) (w t : ℂ) : ℂ :=
    116*(t^2)^2*(m.a:ℂ)^3+124*t^2*(m.a:ℂ)^3+3*r.K₀*(m.a:ℂ)^2*w^2-
    6*(m.a:ℂ)^3*r.f₃ 0+18*(m.a:ℂ)^3*r.m₂ 0+26*(m.a:ℂ)^3+
    6*(m.a:ℂ)^2*r.f₃ 1*w-18*(m.a:ℂ)^2*r.m₂ 1*w-
    6*(m.a:ℂ)*r.f₃ 2*w^2+18*(m.a:ℂ)*r.m₂ 2*w^2+6*r.f₃ 3*w^3

def signature (m : Mark Ω B Ψ) (r : Remaining) (w t : ℂ) : Prop :=
    54*(t^2)^2-30*t^2+1=0 ∧
    mix m r w+62*(t^2)^2*(m.a:ℂ)^3+46*t^2*(m.a:ℂ)^3+33*(m.a:ℂ)^3=0 ∧
    mid m r w t=0

theorem Center.applyRates {r : Remaining} (s : Center h r O w t) (rows : FieldRows h r)
    (g : Position h O w w t) (e : g.θ=1) (u : g.d=1) (z : g.S= -2*(m.a:ℂ)*t/w)
    (v : 2*g.T*w^2=m.lam*w^2-4*(m.a:ℂ)*t^2-2*g.U*t*w) : signature m r w t := by
  have mt := as_member s.st.rt
  have ok := s.fixed_whole g e u z
  have R := readUnitR r g s.nw ok (rowR_small r rows s.st.base mt)
  have H := readUnitH r g s.nw ok (rowH_small r rows s.st.base mt)
  have G := readUnitG r g s.nw ok (rowG_small r rows s.st.base mt)
  have J := readUnitJ r g s.nw ok (rowJ_small r rows s.st.base mt)
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  have q : 24*(m.a:ℂ)*t*w≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) na) s.nt) s.nw
  rw [R,H,mul_zero,add_zero,mul_zero,add_zero] at G
  have C := (mul_eq_zero.mp G).resolve_left q
  refine ⟨splitRates na v R H C,?_,?_⟩
  · unfold mix
    convert C using 1
  · have k : 48*w^2≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ s.nw)
    have j := (mul_eq_zero.mp ((div_eq_zero_iff.mp J).resolve_right na)).resolve_left k
    unfold mid
    convert j using 1

end QSR.Integration.Ord.AxisField.Lower.FastGe
