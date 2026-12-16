import Assembly96

/-! The clock ρ = Z/Z' is defined because the large factor has nonzero
logarithmic rate. Subtract the small-factor correction before changing clocks. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6600000
set_option maxRecDepth 14000

private theorem adjust100 {k a η Z J Z₁ J₁ L D D₂ : K}
    (nk : k ≠ 0) (nh : η ≠ 0) (nz : Z ≠ 0) (nj : J ≠ 0)
    (nz₁ : Z₁ ≠ 0) (prod : Z*J=D) (sum : 2*L=Z₁+J₁) :
    ((Z/Z₁)^2*D₂/D+a*(Z/Z₁)/(2*k⁻¹^2*J))/(Z/Z₁*Z/(2*a)) =
    (k⁻¹^2*η*(D₂+k^2*a*L)/D-a/2*((η*J₁/J*k⁻¹^2)/(k⁻¹^2*Z)))*
      (2*a/(k⁻¹^2*Z*(η*Z₁/Z))) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  rw [← prod,show L=(Z₁+J₁)/2 by linear_combination sum/2]
  have small : (η*J₁/J*k⁻¹^2)/(k⁻¹^2*Z) = η*J₁/(J*Z) := by
    rw [mul_comm _ (k⁻¹^2),mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero nk)),div_div]
  have rate : k⁻¹^2*Z*(η*Z₁/Z)=k⁻¹^2*(η*Z₁) := by
    rw [mul_assoc,mul_div_cancel₀ _ nz]
  rw [small,rate,div_div_eq_mul_div,← mul_div_assoc _ (2*a),div_eq_div_iff]
  · set R := Z/Z₁
    have c : R*Z₁ = Z := div_mul_cancel₀ _ nz₁
    have ca : k⁻¹^2*k^2=1 := by rw [← mul_pow,inv_mul_cancel₀ nk,one_pow]
    rw [mul_add (k⁻¹^2*η),show k⁻¹^2*η*(k^2*a*((Z₁+J₁)/2))=η*a*((Z₁+J₁)/2) by
      linear_combination η*a*((Z₁+J₁)/2)*ca]
    set A := k⁻¹^2
    have nA : A ≠ 0 := pow_ne_zero 2 (inv_ne_zero nk)
    field_simp [nA,nz,nj]
    rw [← c]
    ring
  · exact mul_ne_zero (div_ne_zero nz nz₁) nz
  · exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero nk)) (mul_ne_zero nh nz₁)

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem clock100 (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
    {co : ConstantsIn O} {η : K} {i : ℂ} {v b d u₁ z₂ u₂ γ : ResidueField O}
    (st : Reduces O (k h)⁻¹ 0) (chart : Chart95 h r O co v η i b d)
    (pt : Points96 h O η i u₁ z₂ u₂ γ)
    (fr : Reduces O ((k h)⁻¹^2*η*(δ (δ (disc94 h r))+
      (k h)^2*realInclusion m.a*δ (left95 h))/disc94 h r) (2*(d+u₁)/b)) :
    let ρ := big95 h i/δ (big95 h i)
    let E := ρ*big95 h i/(2*realInclusion m.a)
    ρ≠0 ∧ E≠0 ∧ Reduces O ((ρ^2*δ (δ (disc94 h r))/disc94 h r+
      realInclusion m.a*ρ/(2*(k h)⁻¹^2*little95 h i))/E) (1+u₁/d) := by
  intro ρ E
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨_,_,nb,nx,nd,_,_,_,_,fac,nZ,nJ,rZ,_,_,rate,_⟩ := chart
  obtain ⟨s₁,_⟩ := pt
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have a : Reduces O (realInclusion m.a) (putConstant co (m.a:ℂ)) := co.specialize _
  have na : putConstant co (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have nn : η*δ (big95 h i) ≠ 0 := by
    intro e
    exact rate.nonzero nd (by rw [e,zero_div])
  have nh := left_ne_zero_of_mul nn
  have nz₁ := right_ne_zero_of_mul nn
  have nr : ρ ≠ 0 := div_ne_zero nZ nz₁
  refine ⟨nr,div_ne_zero (mul_ne_zero nr nZ) (mul_ne_zero two_ne_zero (a.nonzero na)),?_⟩
  have sum : 2*δ (left95 h)=δ (big95 h i)+δ (little95 h i) := by
    rw [big95,little95,map_add,map_sub]
    ring
  have n2x := mul_ne_zero two_ne_zero nx
  have correction := (a.div two two_ne_zero).mul ((s₁.mul (st.pow 2)).div rZ n2x)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,mul_zero] at correction
  have scale := (two.mul a).div (rZ.mul rate) (mul_ne_zero n2x nd)
  have result := (fr.sub correction).mul scale
  rw [sub_zero] at result
  dsimp only [E,ρ]
  rw [adjust100 nk nh nZ nJ nz₁ fac sum]
  convert result using 1
  rw [div_mul_div_comm,← mul_assoc b, mul_left_comm b,
    mul_div_cancel₀ _ nb]
  field_simp [na,nd]
  ring

end QSR.Integration.Ord.AxisField.Lower
