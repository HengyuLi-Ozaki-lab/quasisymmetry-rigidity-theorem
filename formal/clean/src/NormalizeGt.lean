import CoreGt

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.HarmonicGt
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
attribute [local instance] czW1f



variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {N κ β γ η θ : ℝ}

section Normalize
variable {E : Type} [_root_.Field E] [CharZero E]

noncomputable def offset (a b κ β : E) := β*b/(κ*a)+1/2
noncomputable def level (a b κ γ d : E) := d-d^2-4*b^2*γ/(κ^2*a^2)
noncomputable def position (a b κ d P : E) := (2*b/(κ*a))*P-d
noncomputable def radius (b κ u : E) := (4*b^2/κ)*u

theorem scale_u {a b κ β γ P u d C z v : E} (na : a≠0) (nb : b≠0) (nk : κ≠0)
    (od : d=offset a b κ β) (le : C=level a b κ γ d)
    (au : P^2-κ*a^2*u-β*P=γ)
    (pz : z=position a b κ d P) (rv : v=radius b κ u) : v=z^2+z+C := by
  have dv : (κ*a)*(d-1/2)=β*b := by
    rw [od,offset,add_sub_cancel_right,mul_div_cancel₀ _ (mul_ne_zero nk na)]
  have xv : (κ*a)*(z+d)=2*b*P := by
    rw [pz,position,sub_add_cancel,←mul_assoc,mul_div_cancel₀ _ (mul_ne_zero nk na)]
  have cv : (κ*a)^2*(d-d^2-C)=4*b^2*γ := by
    rw [le,level,sub_sub_cancel,mul_pow,mul_div_cancel₀ _
      (mul_ne_zero (pow_ne_zero _ nk) (pow_ne_zero _ na))]
  have vv : κ*v=4*b^2*u := by rw [rv,radius,←mul_assoc,mul_div_cancel₀ _ nk]
  apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero nk na))
  calc
    (κ*a)^2*v = 4*b^2*(κ*a^2*u) := by linear_combination κ*a^2*vv
    _ = (2*b*P)^2-2*(β*b)*(2*b*P)-4*b^2*γ := by linear_combination -4*b^2*au
    _ = (κ*a)^2*(z^2+z+C) := by rw [←xv,←dv,←cv]; ring

theorem scale_p {a b κ P d z : E} (na : a≠0) (nb : b≠0) (nk : κ≠0)
    (pz : z=position a b κ d P) : 2*b*P=κ*a*(z+d) := by
  subst z
  unfold position
  field_simp
  ring

theorem scale_y {a b κ P u d C z Y : E} (na : a≠0) (nb : b≠0) (nk : κ≠0)
    (eq : Y^2=P*u-a*b*u^2-a^2)
    (pz : 2*b*P=κ*a*(z+d))
    (rv : radius b κ u=z^2+z+C) :
    (radius b κ Y)^2= -(a*b)*F (2*C-2*d-1) (-2*d) (C^2-2*C*d+16*a*b^3/κ^2) z := by
  have vv : κ*(z^2+z+C)=4*b^2*u := by rw [←rv,radius,←mul_assoc,mul_div_cancel₀ _ nk]
  have ev : κ^2*(16*a*b^3/κ^2)=16*a*b^3 := mul_div_cancel₀ _ (pow_ne_zero _ nk)
  apply mul_left_cancel₀ (pow_ne_zero 2 nk)
  rw [←mul_pow,radius,←mul_assoc,mul_div_cancel₀ _ nk,mul_pow,eq]
  unfold F
  calc
    _ = 2*b*(2*b*P)*(4*b^2*u) - a*b*(4*b^2*u)^2 - a*b*(16*a*b^3) := by ring
    _ = _ := by rw [←vv,pz];linear_combination a*b*ev

theorem scale_g {a b κ P u d C z N η θ : E} (na : a≠0) (nb : b≠0) (nk : κ≠0) (nn : N≠0)
    (pz : 2*b*P=κ*a*(z+d))
    (rv : radius b κ u=z^2+z+C) :
    radius b κ (-2*N*(a*b)*u+η*P+θ) =
     -2*(a*b)*N*G (1-η/N) (C-η*d/N-2*b*θ/(κ*a*N)) z := by
  have vv : κ*(z^2+z+C)=4*b^2*u := by rw [←rv,radius,←mul_assoc,mul_div_cancel₀ _ nk]
  have v1 : N*(η/N)=η := mul_div_cancel₀ _ nn
  have v2 : N*(η*d/N)=η*d := mul_div_cancel₀ _ nn
  have v3 : (κ*a*N)*(2*b*θ/(κ*a*N))=2*b*θ := mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero nk na) nn)
  apply mul_left_cancel₀ nk
  rw [radius,←mul_assoc,mul_div_cancel₀ _ nk]
  unfold G
  linear_combination 2*N*a*b*vv + 2*b*η*pz - 2*κ*a*b*z*v1 - 2*κ*a*b*v2 - 2*b*v3

end Normalize

structure Input (h : Ready u m) (N κ β γ η θ : ℝ) : Prop where
  tk : Transcendental ℂ (k h)
  nk : κ≠0
  nn : N≠0
  hf : ∀ O : ValuationSubring K, ConstantsIn O → k h∈O → P h∈O ∧ δ (P h)∈O
  pd : P h^2-realInclusion (κ*m.a^2)*U₀ h-realInclusion β*P h=realInclusion γ
  dy : δ (mass h)= -2*realInclusion N*q68 h*U₀ h+realInclusion η*P h+realInclusion θ

namespace Input

variable (i : Input h N κ β γ η θ)
noncomputable def d (m : Mark Ω B Ψ) (κ β : ℝ) := offset m.a m.b κ β
noncomputable def C (m : Mark Ω B Ψ) (κ β γ : ℝ) := level m.a m.b κ γ (d m κ β)
noncomputable def z (h : Ready u m) (κ β : ℝ) := realInclusion (2*m.b/(κ*m.a))*P h-realInclusion (d m κ β)
noncomputable def y (h : Ready u m) (κ : ℝ) := realInclusion (4*m.b^2/κ)*mass h

theorem zdef (h : Ready u m) (κ β : ℝ) :
    z h κ β =position (realInclusion m.a) (realInclusion m.b) (realInclusion κ) (realInclusion (d m κ β)) (P h) := by
  simp only [z,position,map_mul,map_ofNat,map_div₀]
theorem ydef (h : Ready u m) (κ : ℝ) :
    y h κ =radius (realInclusion m.b) (realInclusion κ) (mass h) := by
  simp only [y,radius,map_mul,map_ofNat,map_div₀,map_pow]
theorem bne (m : Mark Ω B Ψ) : m.b≠0 := right_ne_zero_of_mul m.laws.elliptic.ne'
theorem an (m : Mark Ω B Ψ) : realInclusion m.a≠0 := (map_ne_zero realInclusion).mpr m.a_ne
theorem bn (m : Mark Ω B Ψ) : realInclusion m.b≠0 := (map_ne_zero realInclusion).mpr (bne m)

include i

theorem vu : radius (realInclusion m.b) (realInclusion κ) (U₀ h) =
    (z h κ β)^2+z h κ β+realInclusion (C m κ β γ) := by
  apply scale_u (an m) (bn m) ((map_ne_zero realInclusion).mpr i.nk)
    (β:=realInclusion β) (γ:=realInclusion γ) _ _ _ (zdef h κ β) rfl
  · simp only [d,offset,map_add,map_mul,map_div₀,map_ofNat,map_one]
  · simp only [C,level,map_add,map_mul,map_div₀,map_ofNat,map_pow,map_sub]
  · simpa only [map_mul,map_pow] using i.pd
theorem vp : 2*realInclusion m.b*P h=realInclusion κ*realInclusion m.a*(z h κ β+realInclusion (d m κ β)) :=
  scale_p (an m) (bn m) ((map_ne_zero realInclusion).mpr i.nk) (zdef h κ β)

theorem finite (O : ValuationSubring K) (co : ConstantsIn O) (iz : z h κ β∈O) :
    k h∈O := by
  have ik : U₀ h∈O := by
    have iy := O.toSubring.add_mem (O.toSubring.add_mem (O.pow_mem iz 2) iz)
      (show realInclusion (C m κ β γ)∈O from co _)
    rw [←i.vu] at iy
    have iu : realInclusion (4*m.b^2/κ) * U₀ h ∈ O := by
      simpa only [map_ofNat,map_pow,map_mul,map_div₀,radius] using iy
    have q := O.toSubring.mul_mem (show realInclusion ((4*m.b^2/κ)⁻¹) ∈ O from co _) iu
    rw [map_inv₀,inv_mul_cancel_left₀ ((map_ne_zero realInclusion).mpr
      (div_ne_zero (mul_ne_zero (by norm_num : (4:ℝ)≠0) (pow_ne_zero 2 (bne m))) i.nk))] at q
    exact q
  exact square ik

theorem transcendental : Transcendental ℂ (z h κ β) := by
  obtain ⟨O,co,bad⟩ := place_over_field ℂ i.tk
  intro alg
  haveI := IntermediateField.isAlgebraic_adjoin_simple alg.isIntegral
  have eq0 := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (IntermediateField.adjoin ℂ {z h κ β})
  have mw := IntermediateField.mem_adjoin_simple_self ℂ (z h κ β)
  rw [eq0] at mw
  obtain ⟨v,hv⟩ := IntermediateField.mem_bot.mp mw
  exact bad (i.finite O co (hv ▸ co v))

theorem center :
    Center (z h κ β) (y h κ) N (m.a*m.b)
      (2*C m κ β γ-2*d m κ β-1) (-2*d m κ β)
      ((C m κ β γ)^2-2*C m κ β γ*d m κ β+16*m.a*m.b^3/κ^2)
      (1-η/N) (C m κ β γ-η*d m κ β/N-2*m.b*θ/(κ*m.a*N)) := by
  refine ⟨i.transcendental,m.laws.elliptic,i.nn,?_,?_,?_,?_⟩
  · simp only [z,map_sub,map_mul,conjR0h,realP]
  · intro O co iz
    have p := (i.hf O co (i.finite O co iz)).2
    simp only [z,map_sub,Derivation.leibniz,constRate,smul_eq_mul,mul_zero,add_zero,sub_zero]
    exact O.toSubring.mul_mem (co _) p
  · have u := scale_y (an m) (bn m) ((map_ne_zero realInclusion).mpr i.nk) (conic h) i.vp i.vu
    simp only [ydef,map_one,map_sub,map_mul,map_add,map_pow,map_div₀,map_ofNat,map_neg]
    exact u
  · rw [y,Derivation.leibniz,constRate,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,i.dy]
    have u := scale_g (an m) (bn m) ((map_ne_zero realInclusion).mpr i.nk)
      ((map_ne_zero realInclusion).mpr i.nn) (η:=realInclusion η) (θ:=realInclusion θ) i.vp i.vu
    simp only [map_one,map_sub,map_mul,map_add,map_pow,map_div₀,map_ofNat,map_neg,radius] at u ⊢
    exact u
end Input

end QSR.Integration.Ord.AxisField.Lower.HarmonicGt
