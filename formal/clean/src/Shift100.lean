import Pair97
/-! The small parameter and the first dot-product correction are
evaluated using the same pair of original isotropic factors. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4800000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem shift100 (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
    {co : ConstantsIn O} {η : K} {i : ℂ}
    {w v b d u₁ z₂ u₂ γ : ResidueField O}
    (st : Reduces O (k h)⁻¹ 0) (hw : Reduces O (W h) w)
    (sm : Reduces O (η/(k h)⁻¹^2) 0)
    (chart : Chart95 h r O co v η i b d) (pt : Points96 h O η i u₁ z₂ u₂ γ) :
    let ρ := big95 h i/δ (big95 h i)
    let E := ρ*big95 h i/(2*realInclusion m.a)
    Reduces O E 0 ∧ Reduces O (((k h)⁻¹^2*(2*left95 h/realInclusion m.a-W h))*
      (η*read55 h r (pair97 false 0 1)/disc94 h r)) (2*(d+u₁)/b) := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨ii,_,nb,_,nd,_,_,_,_,fac,nZ,nJ,rZ,rJ,_,rate,_⟩ := chart
  have na : putConstant co (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have ra : Reduces O (realInclusion m.a) (putConstant co (m.a:ℂ)) := co.specialize _
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  constructor
  · have q := ((sm.mul rZ).div rate nd).div (two.mul ra) (mul_ne_zero two_ne_zero na)
    rw [zero_mul,zero_div,zero_div] at q
    have ne := (div_ne_zero_iff.mp (rate.nonzero nd)).1
    have nη := left_ne_zero_of_mul ne
    have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
    rw [← mul_assoc _ _ (big95 h i),div_mul_cancel₀ _ (pow_ne_zero _ (inv_ne_zero nk)),
      div_div_eq_mul_div,mul_assoc η,mul_div_mul_left _ _ nη] at q
    convert q using 1
    ring
  have head : Reduces O ((k h)⁻¹^2*(2*left95 h/realInclusion m.a-W h)) (4/b) := by
    have q := ((rZ.add rJ).div ra na).sub ((st.pow 2).mul hw)
    rw [add_zero,show (0:ResidueField O)^2=0 by norm_num,zero_mul,sub_zero] at q
    convert q using 1
    · unfold big95 little95
      ring
    · field_simp [na,nb]
      ring
  have dot : Reduces O (2*(η*read55 h r (pair97 false 0 1)/disc94 h r)) (d+u₁) := by
    rw [← mul_div_assoc,mul_left_comm (2:K),(split_pair97 h r ii 0 1).1,← fac]
    convert rate.add pt.1 using 1
    simp only [Function.iterate_zero_apply,Function.iterate_one]
    field_simp [nZ,nJ]
    ring
  have tail := dot.div two two_ne_zero
  rw [mul_div_cancel_left₀ _ (two_ne_zero : (2:K) ≠ 0)] at tail
  convert head.mul tail using 1
  ring

end QSR.Integration.Ord.AxisField.Lower
