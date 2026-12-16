import Base105
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7500000
set_option maxRecDepth 14000

/-- Separate the common denominator σ before cancelling any field factors.
In particular these identities do not require a comparison of σ with A. -/
private theorem ratios106 {A ρ Z J a : K} (η σ : K) (nA : A ≠ 0) (nρ : ρ ≠ 0)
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

theorem ratio106 (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
    {co : ConstantsIn O} {v : ResidueField O} {η : K} {i : ℂ} {b d : ResidueField O}
    {σ : K} {z g : ResidueField O}
    (st : Reduces O (k h)⁻¹ 0) (chart : Chart95 h r O co v η i b d)
    (scale : Reduces O (η/(big95 h i/δ (big95 h i))) d)
    (s :
      let Z := big95 h i
      let J := little95 h i
      let ρ := Z/δ Z
      let E := ρ*Z/(2*realInclusion m.a)
      let T := ρ*δ J/J
      let V := ρ^2*δ^[2] Z/Z
      let G := realInclusion m.a*ρ/(2*(k h)⁻¹^2*J)
      Seed105 O ρ E T V G σ z g)
    (b0 :
      let Z := big95 h i
      let J := little95 h i
      let ρ := Z/δ Z
      let E := ρ*Z/(2*realInclusion m.a)
      let T := ρ*δ J/J
      let V := ρ^2*δ^[2] Z/Z
      let G := realInclusion m.a*ρ/(2*(k h)⁻¹^2*J)
      Base105 O ρ E T V G σ z g) :
    Reduces O ((η/(k h)⁻¹^2)/σ) 0 ∧
    (η/((k h)⁻¹^4*disc94 h r))/σ ∈ O ∧
    Reduces O ((little95 h i/big95 h i)/σ) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨_,_,_,nx,nd,_,_,_,_,fac,nZ,nJ,rZ,_⟩ := chart
  have nA : (k h)⁻¹^2 ≠ 0 := pow_ne_zero _ (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have nρ := (div_ne_zero_iff.mp (scale.nonzero nd)).2
  have nz := mul_ne_zero (two_ne_zero : (2:ResidueField O) ≠ 0) nx
  have na : putConstant co (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have ra : Reduces O (realInclusion m.a) (putConstant co (m.a:ℂ)) := co.specialize _
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  obtain ⟨first,second,third⟩ := ratios106 η σ nA nρ nZ nJ (ra.nonzero na)
  rw [fac,← pow_mul,show 2*2=4 from rfl] at second
  rw [first,second,third]
  refine ⟨?_,as_member (((((scale.mul s.sg).mul two).div ra na).div rZ nz)),?_⟩
  · have q := ((scale.mul b0.ee).mul (two.mul ra)).div rZ nz
    rwa [mul_zero,zero_mul,zero_div] at q
  · have q := ((b0.se.mul (st.pow 2)).mul (ra.pow 2)).div (rZ.pow 2) (pow_ne_zero 2 nz)
    rwa [zero_mul,zero_mul,zero_div] at q

end QSR.Integration.Ord.AxisField.Lower

