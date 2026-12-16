import MotionGh


noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGh
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf FastGe FastGg FastGg.Taylor
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 130000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {w x t : ℂ} {r : Remaining}
theorem force_eq (q : Params) (s : K) :
    force.atK q s=1+(4800853970461/7568309925)*s^2+1024*c q.B*s^4 := by
  change (((7568309925:ℕ):K)+s^2*(((4800853970461:ℕ):K)+
    ((7749949363200:ℕ):K)*(c q.B*s^2)))/((7568309925:ℕ):K)=_
  simp only [Nat.cast_ofNat]
  ring

theorem diffZ (g : FastGf.Seven h r O w x t) (lab : Chosen m r) :
    δ (axisZ h w)=c w*(force.atK (profile7 m r w) (axisS h w t)-
                       (axisZ h w)^2-2*axisS h w t*axisT h w t 0) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nw : c w≠0 := (map_ne_zero _).mpr g.nw
  have na : c m.a≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have id : c w^2 = -q68 h := by
    unfold c q68
    rw [←map_pow,g.sq,map_mul,map_neg,neg_mul]
  have dw : δ (W h) = c m.a*c m.lam/k h^2-(c m.a)^2/k h^4-
      2*(c m.a*torque h/k h^2)+c w^2-W h^2 := by
    rw [id]
    change δ (W h) = realInclusion m.a*realInclusion m.lam/k h^2-(realInclusion m.a)^2/k h^4-
      2*(realInclusion m.a*torque h/k h^2)+ -q68 h-W h^2
    have law : δ (W h)+q68 h+W h^2= realInclusion m.a*realInclusion m.lam/k h^2-
      (realInclusion m.a)^2/k h^4-2*(realInclusion m.a*torque h/k h^2) := shear_law h
    linear_combination law
  have a (v : ℂ) : δ (c v)=0 := Derivation.map_algebraMap δ v
  have t2 : c t^2=1/32 := by
    unfold c;rw [←map_pow,g.e,map_div₀,map_one,map_ofNat]
  have sa : axisS h w t=c t*c m.a/(c w)^2/k h := by
    unfold axisS c;rw [map_div₀,map_mul,map_pow]
  have sa2 : (axisS h w t)^2=1/32*(c m.a)^2/(c w)^4/k h^2 := by
    rw [sa,div_pow,div_pow,mul_pow,t2,←pow_mul]
  have sY : axisS h w t *axisT h w t 0 = c m.a*torque h/(c w)^2/k h^2 := by
    have y := chart_t g 0
    rw [pow_zero,mul_one,Function.iterate_zero_apply] at y
    rw [sa]
    calc
      _ = c m.a*(axisT h w t 0*c t)/(c w)^2/k h := by ring
      _ = _ := by rw [y];ring
  have cB : c (profile7 m r w).B= -(c w)^6/(c m.a)^2 := by
    change c (gaugeB m w)=_
    unfold c gaugeB;rw [map_div₀,map_neg,map_pow,map_pow]
  have cl : c m.lam=4800853970461*c m.a/(242185917600*(c w)^2) := by
    unfold c
    rw [(FastGg.constants g lab).2.1,map_div₀,map_mul,map_mul,map_pow,map_ofNat,map_ofNat]
  rw [force_eq,show (axisS h w t)^4=((axisS h w t)^2)^2 from (pow_mul _ 2 2),sa2,cB,mul_assoc 2,sY]
  unfold axisZ
  rw [div_eq_mul_inv,Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz_inv,
    smul_eq_mul,a,mul_zero,mul_zero,zero_add,dw,cl]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
  have hw := mul_inv_cancel₀ nw
  have ha := mul_inv_cancel₀ na
  have hw7 : (c w*(c w)⁻¹)^7=1 := by rw [hw,one_pow]
  have ha2 : (c m.a*(c m.a)⁻¹)^2=1 := by rw [ha,one_pow]
  linear_combination
    ((c w)⁻¹*(c m.a)^4*(c m.a)⁻¹^2*(k h)⁻¹^4)*hw7+
    ((c w)⁻¹*(c m.a)^2*(k h)⁻¹^4)*ha2+
    (2*torque h*(c w)⁻¹*c m.a*(k h)⁻¹^2-
      (4800853970461/242185917600)*(c w)⁻¹^3*(c m.a)^2*(k h)⁻¹^2+
      (c w)⁻¹*(W h)^2+c w)*hw

end QSR.Integration.Ord.AxisField.Lower.FastGh
