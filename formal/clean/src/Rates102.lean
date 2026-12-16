import Assembly100
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7600000
set_option maxRecDepth 13000

private theorem second102 {ρ Y : K} (ny : Y ≠ 0) :
    ρ*δ (ρ^2*δ^[2] Y/Y) = ρ^3*δ^[3] Y/Y +
      (2*δ ρ - ρ*δ Y/Y)*(ρ^2*δ^[2] Y/Y) := by
  rw [deriv_div δ _ _ ny,Derivation.leibniz,Derivation.leibniz_pow]
  simp only [nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat,show 2-1=1 from rfl,pow_one,
    Function.iterate_succ_apply',Function.iterate_zero_apply]
  field_simp
  ring

private theorem source102 {a ρ k J : K} (da : δ a = 0) (nk : k ≠ 0) (nj : J ≠ 0) :
    ρ*δ (a*ρ/(2*k⁻¹^2*J)) =
      (δ ρ-ρ*δ J/J + 2*ρ*(δ k/k))*(a*ρ/(2*k⁻¹^2*J)) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have form : a*ρ/(2*k⁻¹^2*J) = a*ρ*k^2/(2*J) := by
    field_simp
  rw [form,deriv_div δ _ _ (mul_ne_zero two_ne_zero nj)]
  have d2 : δ 2 = 0 := derivative_numeral δ 2
  simp only [Derivation.leibniz,Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul,
    Nat.cast_ofNat,show 2-1=1 from rfl,pow_one,d2,da,mul_zero,add_zero]
  field_simp
  ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

/-- Exact clock and jet identities in the original field. Chart95 already
ensures δZ ≠ 0, since the normalized rate has nonzero residue. -/
theorem rates102 (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
    {co : ConstantsIn O} {v : ResidueField O} {η : K} {i : ℂ} {b d : ResidueField O}
    (chart : Chart95 h r O co v η i b d) :
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*realInclusion m.a)
    let T := ρ*δ J/J
    let V := ρ^2*δ^[2] Z/Z
    let U := ρ^2*δ^[2] J/J
    let F := ρ^3*δ^[3] Z/Z
    let L := ρ^3*δ^[3] J/J
    let G := realInclusion m.a*ρ/(2*(k h)⁻¹^2*J)
    let C := 2*ρ*X h/E
    ρ*δ E=(1-(V-1))*E ∧ ρ*δ T=U-T^2-(V-1)*T ∧
    ρ*δ V=F-(1+2*(V-1))*V ∧ ρ*δ U=L-(T+2*(V-1))*U ∧
    ρ*δ G=(-(V-1+T)+E*C)*G ∧ ρ^2*δ (δ (disc94 h r))/disc94 h r=V+2*T+U := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  intro Z J ρ E T V U F L G C
  obtain ⟨_,_,_,_,nd,_,_,_,_,fac,nZ,nJ,_,_,_,rate,_⟩ := chart
  change Z*J = disc94 h r at fac
  change Z ≠ 0 at nZ
  change J ≠ 0 at nJ
  have nz : δ Z ≠ 0 := right_ne_zero_of_mul (div_ne_zero_iff.mp (rate.nonzero nd)).1
  have nr : ρ ≠ 0 := div_ne_zero nZ nz
  have na : realInclusion m.a ≠ 0 := (map_ne_zero _).mpr m.a_ne
  have da : δ (realInclusion m.a) = 0 := Derivation.map_algebraMap δ (m.a:ℂ)
  have n2a := mul_ne_zero (two_ne_zero : (2:K) ≠ 0) na
  have ne : E ≠ 0 := div_ne_zero (mul_ne_zero nr nZ) n2a
  have clock : ρ*δ Z = Z := div_mul_cancel₀ _ nz
  have dr : δ ρ = -(V-1) := by
    change δ (Z/δ Z) = -((Z/δ Z)^2*δ (δ Z)/Z-1)
    rw [deriv_div δ _ _ nz]
    field_simp
    ring
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have dc : δ (2*realInclusion m.a) = 0 := by
      rw [Derivation.leibniz,da,show δ 2 = 0 from derivative_numeral δ 2,smul_zero,smul_zero,zero_add]
    unfold E
    rw [deriv_div δ _ _ n2a,dc,mul_zero,sub_zero,pow_two (2*realInclusion m.a),
      mul_div_mul_right _ _ n2a]
    rw [Derivation.leibniz,dr,smul_eq_mul,smul_eq_mul,clock]
    ring
  · change ρ*δ (ρ*δ J/J) = ρ^2*δ (δ J)/J-(ρ*δ J/J)^2-(V-1)*(ρ*δ J/J)
    rw [deriv_div δ _ _ nJ,Derivation.leibniz,smul_eq_mul,smul_eq_mul,dr]
    field_simp
    ring
  · have eq := second102 (ρ:=ρ) nZ
    rw [dr,clock,div_self nZ] at eq
    change ρ*δ V = F+(2* -(V-1)-1)*V at eq
    rw [eq]
    ring
  · have eq := second102 (ρ:=ρ) nJ
    rw [dr] at eq
    change ρ*δ U = L+(2* -(V-1)-T)*U at eq
    rw [eq]
    ring
  · have eq := source102 (ρ:=ρ) da (show k h ≠ 0 from inc_ne (curvature_nonzero h)) nJ
    rw [dr] at eq
    change ρ*δ G = (-(V-1)-T+2*ρ*X h)*G at eq
    rw [eq,show E*C=2*ρ*X h from mul_div_cancel₀ _ ne]
    ring
  · rw [← fac]
    change ρ^2*δ (δ (Z*J))/(Z*J) = ρ^2*δ (δ Z)/Z+2*(ρ*δ J/J)+ρ^2*δ (δ J)/J
    have clearZ (w : K) : w/Z*(Z*J) = w*J := by
      rw [← mul_assoc,div_mul_cancel₀ _ nZ]
    have clearJ (w : K) : w/J*(Z*J) = w*Z := by
      rw [mul_comm Z J,← mul_assoc,div_mul_cancel₀ _ nJ]
    apply (div_eq_iff (mul_ne_zero nZ nJ)).2
    rw [add_mul _ _ (Z*J),add_mul _ _ (Z*J),clearZ,mul_assoc (2:K) _ (Z*J),clearJ,clearJ]
    simp only [Derivation.leibniz,smul_eq_mul,map_add]
    linear_combination 2*ρ*δ J*clock

end QSR.Integration.Ord.AxisField.Lower

