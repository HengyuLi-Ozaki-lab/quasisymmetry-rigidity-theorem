import Assembly125
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000


noncomputable def cubic126 {F : Type*} [Field F] (x y : F) : F :=
  11+32*x+y*x*(1+2*x)

noncomputable def adjust126 {F : Type*} [Field F] (x z : F) : F :=
  19*x+30*x^2-13*z

noncomputable def test126 {F : Type*} [Field F] (G x y z : F) : F :=
  cubic126 x y + G * adjust126 x z

noncomputable def expected126 {F : Type*} [Field F] (t μ : F) : F :=
  2*((7+38*t)/μ+6*t+19*t^2+12*t^3)

theorem input126 {O : ValuationSubring K} {ρ G T E : K} {t μ : ResidueField O}
    (co : ConstantsIn O) (ng : G ≠ 0) (ne : E ≠ 0) (nu : μ ≠ 0)
    (tiny : Reduces O (G^2/E) μ)
    (dg : Reduces O ((ρ*δ G-G)/E) ((1+t)*μ))
    (dy : Reduces O (ρ*δ (G^2/E)/G) μ)
    (val : Reduces O ((G*T*(G+2*T)/E+11*G+32*T-13*E)/E) (-19*μ*t-30*μ*t^2)) :
    let x := T/G
    let y := G^2/E
    let z := E/G^2
    y*z=1 ∧ Reduces O z (1/μ) ∧ Reduces O (ρ*δ z/G) (-(1/μ)) ∧
      Reduces O ((ρ*δ G/G-1)/G) (1+t) ∧
      Reduces O (cubic126 x y/G) (-(adjust126 t (1/μ))) := by
  intro x y z
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  letI : CharZero (ResidueField O) := co.characteristic
  have yz : y*z=1 := by
    unfold y z
    rw [div_mul_div_cancel₀ ne,div_self (pow_ne_zero 2 ng)]
  have rz : Reduces O z (1/μ) := by
    unfold z
    rw [one_div,← inv_div]
    exact tiny.inv nu
  refine ⟨yz,rz,?_,?_,?_⟩
  · have d := congrArg δ yz
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero] at d
    have h : ρ*δ z/G= -(ρ*δ y/G)*z*z := by
      linear_combination (ρ*z/G)*d - (ρ*δ z/G)*yz
    rw [h]
    convert (dy.neg.mul rz).mul rz using 1
    field_simp
  · have j := dg.div tiny nu
    convert j using 1
    · rw [div_div_eq_mul_div _ (G^2),div_mul_cancel₀ _ ne,
        ← div_self ng,← sub_div,div_div,← pow_two]
    · field_simp
  · have r13 : Reduces O 13 13 := by simpa only [map_ofNat] using co.specialize (13:ℂ)
    unfold cubic126 adjust126 x y
    convert (val.add r13).div tiny nu using 1
    · rw [div_div_eq_mul_div _ (G^2),add_mul,div_mul_cancel₀ _ ne]
      simp only [div_eq_mul_inv]
      linear_combination
        (2*T^2*G*G⁻¹^2*E⁻¹) * (mul_inv_cancel₀ ng) +
        (-11*G⁻¹)*(mul_inv_cancel₀ ng)
    · field_simp
      ring

end QSR.Integration.Ord.AxisField.Lower

