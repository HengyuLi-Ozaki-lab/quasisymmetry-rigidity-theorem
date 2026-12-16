import Assembly129

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 9000

private theorem solve130 {F : Type} [Field F] [CharZero F] {a A Z J ρ : F}
    (na : a ≠ 0) (nA : A ≠ 0) (nz : Z ≠ 0) (nj : J ≠ 0) (nr : ρ ≠ 0) :
    let E := ρ*Z/(2*a)
    let G := a*ρ/(2*A*J)
    let z := E/G^2
    let d₀ := 1/(A*Z)
    Z=1/(A*d₀) ∧ J=a^2*z*G*d₀ ∧ ρ=2*a*A*d₀*z*G^2 := by
  intro E G z d₀
  have nAJ := mul_ne_zero (mul_ne_zero two_ne_zero nA) nj
  have ng : G ≠ 0 := div_ne_zero (mul_ne_zero na nr) nAJ
  have nd : d₀ ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero nA nz)
  have prod : A*d₀*Z = 1 := by
    rw [mul_right_comm]
    exact mul_div_cancel₀ _ (mul_ne_zero nA nz)
  have clock : ρ=2*a*A*d₀*z*G^2 := by
    calc
      ρ = (A*d₀*Z)*ρ := by rw [prod,one_mul]
      _ = A*d₀*(2*a*E) := by
        rw [show 2*a*E=ρ*Z from mul_div_cancel₀ _ (mul_ne_zero two_ne_zero na)]
        ring
      _ = _ := by
        rw [← show z*G^2=E from div_mul_cancel₀ _ (pow_ne_zero 2 ng)]
        ring
  refine ⟨(eq_div_iff (mul_ne_zero nA nd)).mpr ?_, ?_, clock⟩
  · rw [mul_comm]
    exact prod
  · have step : G*(2*A*J)=a*ρ := div_mul_cancel₀ _ nAJ
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero nA) ng)
    linear_combination step + a*clock

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

/-- Invert the normalization in the original field. The denominator coordinate
is intrinsic with nonzero residue on the same chart. -/
theorem chart130 (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
    {co : ConstantsIn O} {v : ResidueField O} {η : K} {i : ℂ} {b d : ResidueField O}
    (chart : Chart95 h r O co v η i b d) :
    let a := realInclusion m.a
    let A := (k h)⁻¹^2
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*a)
    let G := a*ρ/(2*A*J)
    let z := E/G^2
    let d₀ := 1/(A*Z)
    Z=1/(A*d₀) ∧ J=a^2*z*G*d₀ ∧ ρ=2*a*A*d₀*z*G^2 ∧ d₀ ∈ intrinsic h ∧
      ∃ y : ResidueField O, y ≠ 0 ∧ Reduces O d₀ y := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  letI : CharZero (ResidueField O) := co.characteristic
  intro a A Z J ρ E G z d₀
  obtain ⟨_,_,_,nx,nd,_,_,mZ,_,_,nz,nj,rz,_,_,rate,_⟩ := chart
  have ndz : δ Z ≠ 0 := right_ne_zero_of_mul (div_ne_zero_iff.mp (rate.nonzero nd)).1
  have nr : ρ ≠ 0 := div_ne_zero nz ndz
  have na : a ≠ 0 := (map_ne_zero _).mpr m.a_ne
  have nA : A ≠ 0 := pow_ne_zero 2 (inv_ne_zero (inc_ne (curvature_nonzero h)))
  obtain ⟨p,q,s⟩ := solve130 na nA nz nj nr
  have mk : k h ∈ intrinsic h := (intrinsic_jets h 0).1
  have mA : A ∈ intrinsic h := pow_mem (inv_mem mk) 2
  have nx₂ := mul_ne_zero two_ne_zero nx
  exact ⟨p,q,s,div_mem (one_mem _) (mul_mem mA mZ),_,div_ne_zero one_ne_zero nx₂,
    (Reduces.one O).div rz nx₂⟩

end QSR.Integration.Ord.AxisField.Lower

