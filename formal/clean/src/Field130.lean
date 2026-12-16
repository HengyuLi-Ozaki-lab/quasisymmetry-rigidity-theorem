import Assembly129
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7600000
set_option maxRecDepth 13000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

/-- Exact equations of the original field at the chosen sign of the complex root. -/
theorem field130 (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
    {co : ConstantsIn O} {v : ResidueField O} {η : K} {i : ℂ} {b d : ResidueField O}
    (chart : Chart95 h r O co v η i b d) :
    let a := realInclusion m.a
    let b₀ := realInclusion m.b
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*a)
    let C := 2*ρ*X h/E
    let A := (k h)⁻¹^2
    let d₀ := 1/(A*Z)
    let w := W h
    C=1+J/Z+4*a*w/Z ∧ ρ*δ A= -A*E*C ∧ ρ*δ d₀=d₀*(E*C-1) ∧
      ρ*δ w=ρ*(A*(-(algebraMap ℂ K i)*(Z-J)/2)+a^2*A^2-a*b₀-w^2) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  intro a b₀ Z J ρ E C A d₀ w
  obtain ⟨ii,_,_,_,nd,_,_,_,_,_,nZ,_,_,_,_,rate,_⟩ := chart
  change Z ≠ 0 at nZ
  have nz : δ Z ≠ 0 := right_ne_zero_of_mul (div_ne_zero_iff.mp (rate.nonzero nd)).1
  have nr : ρ ≠ 0 := div_ne_zero nZ nz
  have na : a ≠ 0 := (map_ne_zero _).mpr m.a_ne
  have ne : E ≠ 0 := div_ne_zero (mul_ne_zero nr nZ) (mul_ne_zero two_ne_zero na)
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have nA : A ≠ 0 := pow_ne_zero 2 (inv_ne_zero nk)
  have clock : ρ*δ Z=Z := div_mul_cancel₀ _ nz
  have dA : ρ*δ A= -A*E*C := by
    have da : δ A= -2*X h*A := by
      unfold A X
      rw [Derivation.leibniz_pow,Derivation.leibniz_inv]
      simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,show 2-1=1 from rfl,pow_one,div_eq_mul_inv]
      ring
    rw [da,mul_assoc (-A),show E*C=2*ρ*X h from mul_div_cancel₀ _ ne]
    ring
  refine ⟨?_,dA,?_,?_⟩
  · have sum : Z+J=4*a*(X h-w) := by
      unfold Z J big95 little95 left95 a w
      ring
    unfold C E
    rw [div_div_eq_mul_div,show 2*ρ*X h*(2*a)=ρ*(4*a*X h) by ring,
      mul_div_mul_left _ _ nr]
    field_simp [nZ]
    linear_combination -sum
  · have nn := mul_ne_zero nA nZ
    have q := congrArg δ (show d₀*(A*Z)=1 from div_mul_cancel₀ _ nn)
    simp only [Derivation.leibniz,smul_eq_mul,Derivation.map_one_eq_zero] at q
    apply mul_right_cancel₀ nn
    linear_combination ρ*q - d₀*Z*dA - d₀*A*clock
  · have sq : (algebraMap ℂ K i)^2= -1 := by rw [← map_pow,ii,map_neg,map_one]
    have vert : -(algebraMap ℂ K i)*(Z-J)/2=right95 h := by
      unfold Z J big95 little95
      linear_combination -(right95 h)*sq
    have form : right95 h = (k h)^2*(a*b₀+w^2+δ w)-a^2*A := by
      unfold A
      rw [inv_pow]
      rfl
    have ik : A*(k h)^2=1 := by unfold A; rw [← mul_pow,inv_mul_cancel₀ nk,one_pow]
    rw [vert,form,mul_sub A,← mul_assoc A ((k h)^2),ik]
    ring

end QSR.Integration.Ord.AxisField.Lower
