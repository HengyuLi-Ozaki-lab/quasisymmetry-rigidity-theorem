import ClockTj
import CenterTc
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
variable {r : Remaining} {w t : ℂ}

open ReadingTi
variable {D : Derivation ℂ K K} {v : K} {a b : ℂ}
variable {f : FastGe.Position h O w w t}

theorem first (g : Normal0as.Clock (intrinsic h) O (k h)⁻¹ D)
    (mx : v∈intrinsic h) (rx : Reduces O v (putConstant g.co a))
    (dv : Reduces O (D v) (putConstant g.co b)) :
    Reduces O (k h*(v-c a)) (putConstant g.co b) := by
  have e := rx.sub (g.co.specialize a)
  rw [sub_self] at e
  have t : Reduces O ((k h)⁻¹*D (v-c a)/(k h)⁻¹) (putConstant g.co b) := by
    rw [map_sub,Derivation.map_algebraMap,sub_zero,mul_div_cancel_left₀ _ g.ns]
    exact dv
  have u := recover g (sub_mem mx ((intrinsic h).algebraMap_mem _)) g.ms g.ns e
    (baseRate g) one_ne_zero t
  rw [div_one,div_inv_eq_mul,mul_comm] at u
  exact u

theorem second (s : FreeTb h r O w t)
    (g : Normal0as.Clock (intrinsic h) O (k h)⁻¹ D)
    (mx : v∈intrinsic h) (rx : Reduces O v (putConstant g.co a))
    (dv : Reduces O (D v) (putConstant g.co b)) (dm : D (D v)∈O) :
    k h^2*(v-c a-c b*(k h)⁻¹)∈O := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have ns := g.ns
  have mdx := g.closed _ mx
  obtain ⟨z,dz⟩ := FastGi.residue_lift s.st.base (g.closed _ mdx) g.ms ns g.ts dm
  have dd := first g mdx dv dz
  have rs := mulRate ns ns (baseRate g) (baseRate g)
  have r : Reduces O ((k h)⁻¹*D (v-c a-c b*(k h)⁻¹)/((k h)⁻¹*(k h)⁻¹)) (putConstant g.co z) := by
    simp only [map_sub,c,Derivation.map_algebraMap,sub_zero,
      Derivation.leibniz,smul_eq_mul,mul_zero,add_zero,g.ds,mul_one]
    rw [mul_div_mul_left _ _ ns,div_inv_eq_mul,mul_comm]
    exact dd
  have u := recover g (sub_mem (sub_mem mx ((intrinsic h).algebraMap_mem _))
    (mul_mem ((intrinsic h).algebraMap_mem _) g.ms)) (mul_mem g.ms g.ms)
    (mul_ne_zero ns ns) (by simpa only [sub_self,mul_zero] using
      (rx.sub (g.co.specialize a)).sub ((g.co.specialize b).mul g.ts))
    rs (by norm_num) r
  rw [←sq,inv_pow,div_inv_eq_mul,mul_comm] at u
  exact as_member u

theorem align (s : FreeTb h r O w t) (g : Normal0as.Clock (intrinsic h) O (k h)⁻¹ D)
    (mx : v∈intrinsic h) (rx : Reduces O v (putConstant g.co a))
    (dm : D v∈O) (j : f.p.Jet v a b) (M : f.p.M=k h) :
    Reduces O (D v) (putConstant g.co b) := by
  obtain ⟨u,du⟩ := FastGi.residue_lift s.st.base (g.closed _ mx) g.ms g.ns g.ts dm
  have v' := first g mx rx du
  have h₀ := j.value
  rw [M,project_value f.p.Λ v'] at h₀
  rwa [←h₀]

theorem leadR (s : FreeTb h r O w t) (rows : FieldRows h r)
    (f : FastGe.Position h O w w t) (e : f.θ=1) (z : f.S= -2*(m.a:ℂ)*t/w)
    (d : f.d=1) (M : f.p.M=k h) :
    (2*t^2+1)*((2*t^2-1)*f.U*w+(3*t^2-1)*(m.a:ℂ)*t)=0 := by
  have sm := s.control rows
  have ric := s.riccati f M sm
  have mt := as_member s.st.rt
  have ok := s.fixed_un f e d z
  have R := readHarborR r f s.nw ok (rowR_small r rows s.st.base mt)
  have H := readHarborH r f s.nw ok (rowH_small r rows s.st.base mt)
  have G := readHarborG r f s.nw ok (rowG_small r rows s.st.base mt)
  conv at G =>
    lhs
    lhs
    congr
    · rw [mul_assoc,H,mul_zero]
    · rw [mul_assoc,R,mul_zero]
  rw [zero_add,zero_add] at G
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  let a : ℂ := m.a
  let C : ℂ := a*m.lam*w^2+a*r.p₂ 1*w-2*r.p₂ 2*w^2
  have W : (2*t^2+1)*(4*t^2*f.U*a*w+12*t^2*a^2*t+4*a^2*t+C*t)=0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (36:ℂ)≠0) (pow_ne_zero 2 na)) s.nw)
    unfold C a
    linear_combination G
  have u : (2*t^2+1)*f.U*a*w+(9*t^2+5)*a^2*t+C*t=0 := by
    unfold C a
    linear_combination R/8-(m.a:ℂ)*t*ric
  apply mul_left_cancel₀ na
  change a*((2*t^2+1)*((2*t^2-1)*f.U*w+(3*t^2-1)*a*t))=_
  linear_combination W-(2*t^2+1)*u

end QSR.Integration.Ord.AxisField.Lower.FractionTj
