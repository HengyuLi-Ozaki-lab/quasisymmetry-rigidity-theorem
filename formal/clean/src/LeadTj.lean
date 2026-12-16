import RowsTj
import SlopeTj
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FractionTj
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x FastGe
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option maxRecDepth 70000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {r : Remaining} {w t S U V : ℂ} {p : Scale h O}

theorem Scale.shearZero (g : FreeTb h r O w t)
    (W₀ : p.Jet (W h) w S) (X₀ : p.Jet (X h) w U) (T₀ : p.Jet (torque h/k h) t V) : S=0 := by
  letI : CharZero (ResidueField O) := p.co.characteristic
  have id : c w^2 = -q68 h := by
    unfold c q68
    rw [←map_pow,g.sq,map_mul,map_neg,neg_mul]
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have dw : δ (W h) =
      (c ((m.a:ℂ)*m.lam)*((k h)⁻¹*(k h)⁻¹) +
        c (-((m.a:ℂ)^2))*(((k h)⁻¹*(k h)⁻¹)*((k h)⁻¹*(k h)⁻¹))+
        c (-2*(m.a:ℂ))*((torque h/k h)*(k h)⁻¹) + c (w^2))+ -(W h*W h) := by
    have law : δ (W h)+q68 h+W h^2=
        realInclusion m.a*realInclusion m.lam/k h^2-(realInclusion m.a)^2/k h^4-2*(realInclusion m.a*torque h/k h^2) := shear_law h
    rw [show c (w^2)= -q68 h by rw [←id,c,map_pow]]
    simp only [c,realInclusion,RingHom.comp_apply,Complex.ofRealHom_eq_coe,map_mul,map_neg,map_pow,map_ofNat] at law ⊢
    rw [←eq_sub_iff_add_eq,←eq_sub_iff_add_eq] at law
    rw [law];ring
  have s := p.param
  have ss := s.mul s
  have rhs := (((((p.constant ((m.a:ℂ)*m.lam)).mul ss).add
    ((p.constant (-((m.a:ℂ)^2))).mul (ss.mul ss))).add
    ((p.constant (-2*(m.a:ℂ))).mul (T₀.mul s))).add (p.constant (w^2))).add (W₀.mul W₀).neg
  have lhs := W₀.derive X₀
  rw [dw] at lhs
  unfold Scale.Jet at lhs rhs
  have eq := (putConstant p.co).injective (lhs.unique rhs)
  have nd : p.d≠2 := by
    intro e
    apply p.p.gap 2
    rw [e,map_ofNat,Nat.cast_ofNat]
  apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr nd) g.nw)
  linear_combination -eq

theorem Scale.allowed (g : FreeTb h r O w t) (rows : FieldRows h r)
    (W₀ : p.Jet (W h) w 0) (X₀ : p.Jet (X h) w U) (T₀ : p.Jet (torque h/k h) t V)
    (q : ℚ) (e : p.d=(q:ℂ)) (v : q<2) (nn : U≠0 ∨ V≠0) : Allowed p.d t w U V := by
  let c : Position h O w w t := ⟨p,p.d,0,0,U,V,rfl,p.param,W₀,X₀,rfl,T₀⟩
  have ok := fixedFrac g c rfl rfl
  have mt := as_member g.st.rt
  have R := projectR r c g.nw ok (rowR_square r rows g.st.base mt)
  have H := projectH r c g.nw ok (rowH_square r rows g.st.base mt)
  have J := projectJ r c g.nw ok (rowJ_square r rows g.st.base mt)
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  change Allowed c.d t w c.U c.T
  have d : c.d=(q:ℂ) := e
  refine slope na g.nw g.nt q d v R H ?_ nn
  have z3 : c.d-3 ≠ 0 := by rw [d];exact_mod_cast (by linarith : q-3≠0)
  apply mul_left_cancel₀ (mul_ne_zero na z3)
  linear_combination (m.a:ℂ)*(c.d-3)*J-
    9*((m.a:ℂ)*m.lam*w^2+m.a*r.p₂ 1*w-2*r.p₂ 2*w^2-(48*t^2-6)*(m.a:ℂ)^2)*R

end QSR.Integration.Ord.AxisField.Lower.FractionTj
