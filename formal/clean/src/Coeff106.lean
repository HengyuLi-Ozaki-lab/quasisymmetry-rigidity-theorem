import Bound106

/-! The individual bounded coefficients and the two differences needed
before combining their dot and wedge terms. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 35000000
set_option maxRecDepth 60000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem coeff106 (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
    {η : K} (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0) (sm : Reduces O (η/(k h)⁻¹^2) 0)
    (slots : ∀ i : ℕ, i<36 → (k h)⁻¹ ^ wt77 i * η ^ speed77 i * symbol55 h r i ∈ O) :
    read55 h r part101H2 ∈ O ∧ read55 h r part101H5 ∈ O ∧
    read55 h r part101G3 ∈ O ∧ read55 h r part101G5 ∈ O ∧ read55 h r part101G9 ∈ O ∧
    read55 h r part101H3 = read55 h r part101H2 + 2*realInclusion m.a*(k h)⁻¹^2 ∧
    read55 h r part101G8 = read55 h r part101G9 - realInclusion m.a*(k h)⁻¹^2 := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have mem (t : Term55) (cert : check106 0 0 (runCode t) = true) : read55 h r t ∈ O := by
    simpa only [pow_zero,one_mul] using bound106 h r co st sm slots 0 0 t cert
  refine ⟨mem part101H2 (by decide +kernel),mem part101H5 (by decide +kernel),
    mem part101G3 (by decide +kernel),mem part101G5 (by decide +kernel),
    mem part101G9 (by decide +kernel),?_,?_⟩
  · let a := realInclusion m.a
    let x := 6*((k h)^2*symbol55 h r 8)+3*(k h)^2*(a*symbol55 h r 4)
    have na : a ≠ 0 := (map_ne_zero (algebraMap ℂ K)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
    change -((1:ℕ):K)/3*((k h)^2)⁻¹*(a⁻¹*(23*a^2+x)) =
      -((1:ℕ):K)/3*((k h)^2)⁻¹*(a⁻¹*(29*a^2+x))+2*a*(k h)⁻¹^2
    rw [Nat.cast_one,inv_pow]
    linear_combination 2*a*((k h)^2)⁻¹*(inv_mul_cancel₀ na)
  · let a := realInclusion m.a
    let x := -((1:ℕ):K)*((k h)^2*symbol55 h r 4)
    change ((k h)^2)⁻¹*(7*a+x) = ((k h)^2)⁻¹*(8*a+x)-a*(k h)⁻¹^2
    rw [inv_pow]
    ring

end QSR.Integration.Ord.AxisField.Lower
