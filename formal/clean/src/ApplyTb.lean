import MarkTb
import FloatRTb
import FloatHTb
import FloatJTb
import HarborRTb
import HarborHTb
import HarborGTb
import RestJTb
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

theorem FreeTb.control (s : FreeTb h r O w t) (rows : FieldRows h r) :
    short h O (X h-c w) ∧ short h O (torque h/k h-c t) := by
  by_contra n
  obtain ⟨g,q,e,z,d,_,bd,nn⟩ := s.tangent.broken n 1 (one_mul _).symm
  rw [mul_one] at d
  have mt := as_member s.st.rt
  have ok := s.fixed_fr g e z
  have R := readFloatR r g s.nw ok (rowR_small r rows s.st.base mt)
  have H := readFloatH r g s.nw ok (rowH_small r rows s.st.base mt)
  have J := readFloatJ r g s.nw ok (rowJ_small r rows s.st.base mt)
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  refine halfSlope na s.nw s.nt q d bd R H ?_ nn
  have z3 : g.d-3 ≠ 0 := by rw [d];exact_mod_cast (by linarith : q-3≠0)
  apply mul_left_cancel₀ (mul_ne_zero na z3)
  linear_combination (m.a:ℂ)*(g.d-3)*J-
    9*((m.a:ℂ)*m.lam*w^2+m.a*r.p₂ 1*w-2*r.p₂ 2*w^2-(48*t^2-6)*(m.a:ℂ)^2)*R

noncomputable def tbB (m : Mark Ω B Ψ) (r : Remaining) : ℝ :=
  2*m.b*r.p₂ 2/m.a-m.b*m.lam

theorem FreeTb.Force (s : FreeTb h r O w t) (rows : FieldRows h r) :
    (2*t^2-1)*((Bound0y.diff m r:ℂ)+tbB m r+1)=1 := by
  have sm := s.control rows
  obtain ⟨g,e,z,d,M⟩ := s.tangent.full s.shear (one_mul _).symm sm
  have ric := s.riccati g M sm
  have mt := as_member s.st.rt
  have ok := s.fixed_un g e d z
  have R := readHarborR r g s.nw ok (rowR_small r rows s.st.base mt)
  have H := readHarborH r g s.nw ok (rowH_small r rows s.st.base mt)
  have G := readHarborG r g s.nw ok (rowG_small r rows s.st.base mt)
  conv at G =>
    lhs
    lhs
    congr
    · rw [mul_assoc,H,mul_zero]
    · rw [mul_assoc,R,mul_zero]
  rw [zero_add,zero_add] at G
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  let a : ℂ := m.a
  let D : ℂ := a*m.lam*w^2+a*r.p₂ 1*w-2*r.p₂ 2*w^2
  have W : (2*t^2+1)*(4*t^2*g.U*a*w+12*t^2*a^2*t+4*a^2*t+D*t)=0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (36:ℂ)≠0) (pow_ne_zero 2 na)) s.nw)
    unfold D a
    linear_combination G
  have u : (2*t^2+1)*g.U*a*w+(9*t^2+5)*a^2*t+D*t=0 := by
    unfold D a
    linear_combination R/8-(m.a:ℂ)*t*ric
  have act : (2*t^2-1)*D+(12*(t^2)^2-4)*a^2=0 := by
    apply mul_right_cancel₀ s.nt
    linear_combination 4*t^2*u-W
  have c0 : ((Bound0y.diff m r:ℂ)+tbB m r+1)*a^2=(6*t^2+3)*a^2+D := by
    obtain ⟨b,p⟩ := s.parameters
    simp only [Bound0y.diff,tbB,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_div,Complex.ofReal_ofNat,b,p]
    unfold D a
    have a0 := div_mul_cancel₀ (w^2*(r.p₂ 2:ℂ)) (pow_ne_zero 2 na)
    have a1 := div_mul_cancel₀ (w*(r.p₂ 1:ℂ)) na
    have a2 := div_mul_cancel₀ (-w^2:ℂ) na
    have a3 := div_mul_cancel₀ ((-w^2/(m.a:ℂ))*(r.p₂ 2:ℂ)) na
    have a4 := div_mul_cancel₀ (2*(-w^2/(m.a:ℂ))*(r.p₂ 2:ℂ)) na
    linear_combination -a0+(m.a:ℂ)*a1+((r.p₂ 2:ℂ)-(m.lam:ℂ)*m.a)*a2-
      (m.a:ℂ)*a3+(m.a:ℂ)*a4
  apply mul_right_cancel₀ (pow_ne_zero 2 na)
  change _*a^2=1*a^2
  rw [mul_assoc,c0]
  linear_combination act

end QSR.Integration.Ord.AxisField.Lower.FastGe
