import Terms106
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000

/-- Write the two products in terms of the same T, retaining the
orientation of the original wedge throughout the calculation. -/
private theorem axesP107 {F : Type} [Field F] [CharZero F]
    {I ρ Z J Z₁ J₁ T L P Q D : F} (ii : I^2 = -1)
    (fac : Z*J=D) (dz : ρ*Z₁=Z) (dj : ρ*J₁=T*J)
    (hL : 2*L=Z₁+J₁) (hp : 2*P=Z*J₁+Z₁*J) (hq : 2*I*Q=Z₁*J-Z*J₁) :
    2*ρ*L=Z+T*J ∧ 2*ρ*P=D*(1+T) ∧ 2*ρ*Q= -I*D*(1-T) := by
  subst D
  refine ⟨?_,?_,?_⟩
  · linear_combination ρ*hL + dz + dj
  · linear_combination ρ*hp + J*dz + Z*dj
  · linear_combination -I*ρ*hq - I*J*dz + I*Z*dj + 2*ρ*Q*ii

private theorem formP107 {F : Type} [Field F] [CharZero F]
    {a I A ρ Z J T X L P Q W D R : F}
    (na : a ≠ 0) (nA : A ≠ 0) (nr : ρ ≠ 0) (nz : Z ≠ 0) (nj : J ≠ 0)
    (fac : Z*J=D) (hx : 2*X=Z+J) (hl : 2*ρ*L=Z+T*J)
    (hp : 2*ρ*P=D*(1+T)) (hq : 2*ρ*Q= -I*D*(1-T)) :
    2*a*(ρ*(R+A⁻¹*a*L-(2*X/a-W)*P+a*A*Q)/D/Z) =
      (ρ^2*R/D+a*ρ/(2*A*J))/(ρ*Z/(2*a)) + a^2/(A*Z^2)*T -
      (1+J/Z-a*W/Z)*(1+T) - I*a^2*A/Z*(1-T) := by
  have nd : D ≠ 0 := fac ▸ mul_ne_zero nz nj
  have first : 2*a*(ρ*R/D/Z) = (ρ^2*R/D)/(ρ*Z/(2*a)) := by
    field_simp
    ring
  have drive : 2*a*(ρ*(A⁻¹*a*L)/D/Z) = (a*ρ/(2*A*J))/(ρ*Z/(2*a))+a^2/(A*Z^2)*T := by
    have c₁ : (a*ρ/(2*A*J))/(ρ*Z/(2*a))=a^2/(A*J*Z) := by
      field_simp
      ring
    have c₂ : 2*a*(ρ*(A⁻¹*a*L)/D/Z)=a^2*(2*ρ*L)/(A*Z^2*J) := by
      rw [← fac]
      field_simp
      ring
    rw [c₁,c₂,hl,mul_add (a^2),add_div]
    congr 1
    · field_simp
      ring
    · field_simp
      ring
  have dot : 2*a*(ρ*((2*X/a-W)*P)/D/Z) = (1+J/Z-a*W/Z)*(1+T) := by
    rw [hx]
    field_simp
    linear_combination a*Z*(Z+J-a*W)*hp
  have wedge : 2*a*(ρ*(a*A*Q)/D/Z) = -(I*a^2*A/Z*(1-T)) := by
    field_simp
    linear_combination a^2*A*Z*hq
  rw [add_div (ρ^2*R/D)]
  linear_combination first + drive - dot + wedge

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

theorem projectP107 {co : ConstantsIn O} {i : ℂ} {v b d : ResidueField O}
    (chart : Chart95 h r O co v η i b d) :
    let a := realInclusion m.a
    let A := (k h)⁻¹^2
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*a)
    let T := ρ*δ J/J
    let V := ρ^2*δ^[2] Z/Z
    let U := ρ^2*δ^[2] J/J
    let G := a*ρ/(2*A*J)
    let c := algebraMap ℂ K i*a^2*A/Z
    let n := a^2/(A*Z^2)
    let D := disc94 h r
    2*a*(ρ^1*read55 h r topP106 / D / Z) =
      (V+2*T+U+G)/E + n*T - (1+J/Z-a*W h/Z)*(1+T) - c*(1-T) := by
  intro a A Z J ρ E T V U G c n D
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have rD : ρ^2*δ (δ D)/D=V+2*T+U := (rates102 h r chart).2.2.2.2.2
  obtain ⟨ii,_,_,_,nd,_,_,_,_,fac,nZ,nJ,_,_,_,rate,_⟩ := chart
  have nz : δ Z ≠ 0 := right_ne_zero_of_mul (div_ne_zero_iff.mp (rate.nonzero nd)).1
  have nr : ρ ≠ 0 := div_ne_zero nZ nz
  have na : a ≠ 0 := (map_ne_zero _).mpr m.a_ne
  have nA : A ≠ 0 := pow_ne_zero 2 (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have hx : 2*left95 h=Z+J := by unfold Z J big95 little95; ring
  have hl : 2*δ (left95 h)=δ Z+δ J := by
    rw [← (show read55 h r (vec97 1).1 = δ (left95 h) from (read_vec97 h r 1).1)]
    have p := split_vec97 h r i 1
    rw [Function.iterate_one] at p
    unfold Z J
    rw [p.1,p.2]
    ring
  obtain ⟨hp,hq⟩ := split_pair97 h r ii 0 1
  simp only [Function.iterate_one,Function.iterate_zero_apply] at hp hq
  have sq : (algebraMap ℂ K i)^2 = -1 := by rw [← map_pow,ii,map_neg,map_one]
  have dz : ρ*δ Z=Z := div_mul_cancel₀ _ nz
  have dj : ρ*δ J=T*J := (div_mul_cancel₀ _ nJ).symm
  obtain ⟨l,p,q⟩ := axesP107 sq fac dz dj hl hp hq
  have read : read55 h r topP106 = δ (δ D)+A⁻¹*a*δ (left95 h)-
      (2*left95 h/a-W h)*read55 h r (pair97 false 0 1)+
      a*A*read55 h r (pair97 true 0 1) := by
    have left : read55 h r r81.1 = left95 h := (read_vec97 h r 0).1
    rw [← left,← (readS74 h r).2.2.1,show A = ((k h)^2)⁻¹ by unfold A; rw [inv_pow],
      inv_inv,← div_eq_mul_inv]
    rfl
  rw [pow_one,read,← rD]
  exact formP107 na nA nr nZ nJ fac hx l p q

end QSR.Integration.Ord.AxisField.Lower

