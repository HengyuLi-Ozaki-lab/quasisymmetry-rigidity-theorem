import Assembly108
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7500000
set_option maxRecDepth 14000

/-- Separate the common denominator σ before cancelling any field factors.
In particular these identities do not require a comparison of σ with A. -/
private theorem ratios109 {A ρ Z J a : K} (η σ : K) (nA : A ≠ 0) (nρ : ρ ≠ 0)
    (nZ : Z ≠ 0) (nJ : J ≠ 0) (na : a ≠ 0) :
    let E := ρ*Z/(2*a)
    let G := a*ρ/(2*A*J)
    η/A/σ = η/ρ*(E/σ)*(2*a)/(A*Z) ∧
    η/(A^2*(Z*J))/σ = η/ρ*(G/σ)*2/a/(A*Z) ∧
    J/Z/σ = (E/G/σ)*A*a^2/(A*Z)^2 := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  intro E G
  refine ⟨?_,?_,?_⟩
  · calc
      _ = (η/ρ*E*(2*a)/(A*Z))/σ := by
        congr 1
        unfold E
        field_simp
        ring
      _ = _ := by ring
  · calc
      _ = (η/ρ*G*2/a/(A*Z))/σ := by
        congr 1
        unfold G
        field_simp
        apply (eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero nρ
          (mul_ne_zero (mul_ne_zero two_ne_zero nA) nJ)) na) (mul_ne_zero nA nZ))).2
        ring
      _ = _ := by ring
  · calc
      _ = (E/G*A*a^2/(A*Z)^2)/σ := by
        congr 1
        unfold E G
        field_simp
        ring
      _ = _ := by ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem denominator109 (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
    {co : ConstantsIn O} {v : ResidueField O} {η : K} {i : ℂ} {b d : ResidueField O}
    {σ : K} {g : ResidueField O}
    (chart : Chart95 h r O co v η i b d)
    (scale : Reduces O (η/(big95 h i/δ (big95 h i))) d)
    (sg : Reduces O ((realInclusion m.a*(big95 h i/δ (big95 h i))/
        (2*(k h)⁻¹^2*little95 h i))/σ) g) :
    (η/((k h)⁻¹^4*disc94 h r))/σ ∈ O := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨_,_,_,nx,nd,_,_,_,_,fac,nZ,nJ,rZ,_⟩ := chart
  have nA : (k h)⁻¹^2 ≠ 0 := pow_ne_zero _ (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have nρ := (div_ne_zero_iff.mp (scale.nonzero nd)).2
  have nz := mul_ne_zero (two_ne_zero : (2:ResidueField O) ≠ 0) nx
  have na : putConstant co (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have ra : Reduces O (realInclusion m.a) (putConstant co (m.a:ℂ)) := co.specialize _
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  obtain ⟨_,second,_⟩ := ratios109 η σ nA nρ nZ nJ (ra.nonzero na)
  rw [fac,← pow_mul,show 2*2=4 from rfl] at second
  rw [second]
  exact as_member ((((scale.mul sg).mul two).div ra na).div rZ nz)

end QSR.Integration.Ord.AxisField.Lower

