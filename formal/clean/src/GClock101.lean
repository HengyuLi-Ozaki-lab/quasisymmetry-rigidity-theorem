import Assembly100

/-! G after changing to the large-factor clock. The term L absorbs
the normalized first derivative of Z, which is exactly one. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8200000
set_option maxRecDepth 14000

private theorem gchange101 (a J₁ Z₂ J₂ Z₃ J₃ : K)
    {A Z J η ρ R Z₁ : K} (nA : A ≠ 0) (nz : Z ≠ 0) (nj : J ≠ 0)
    (nr : ρ ≠ 0) (nw : R ≠ 0) (rz : ρ*Z₁ = Z) (wr : R*ρ = η) :
    (ρ*J₁/J*(ρ^3*Z₃/Z)+2*(ρ^2*Z₂/Z)*(ρ^2*J₂/J)+ρ^3*J₃/J)/(ρ*Z/(2*a)) =
      (A*η^3*((Z₁*J₃+Z₃*J₁)+(Z₂*J₂+Z₂*J₂))/(Z*J))*(2*a)/(A*Z*R^3) := by
  have one : ρ*Z₁/Z = 1 := by rw [rz,div_self nz]
  rw [← wr,← one_mul (ρ^3*J₃/J),← one,div_div_eq_mul_div,
    div_eq_div_iff (mul_ne_zero nr nz) (mul_ne_zero (mul_ne_zero nA nz) (pow_ne_zero 3 nw))]
  field_simp [nA,nz,nj]
  ring

private theorem gres101 {F : Type} [Field F] [CharZero F] {a x d : F}
    (u₁ z₂ : F) (na : a ≠ 0) (nx : x ≠ 0) (nd : d ≠ 0) :
    (4+3*(u₁/d))*(z₂/d^2) =
      (x/(2*a)*((4*d+3*u₁)*z₂))*(2*a)/(x*d^3) := by
  rw [eq_div_iff (mul_ne_zero nx (pow_ne_zero 3 nd))]
  field_simp [na,nd]
  ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem gclock101 (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
    {co : ConstantsIn O} {η : K} {i : ℂ} {v b d u₁ z₂ : ResidueField O}
    (chart : Chart95 h r O co v η i b d)
    (fr : let a := putConstant co (m.a:ℂ)
          Reduces O ((k h)⁻¹^2*η^3*read55 h r face97G/disc94 h r)
            (2*(2*a/b)/(2*a)*((4*d+3*u₁)*z₂))) :
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*realInclusion m.a)
    let T := ρ*δ J/J
    let V := ρ^2*δ^[2] Z/Z
    let U := ρ^2*δ^[2] J/J
    let F := ρ^3*δ^[3] Z/Z
    let L := ρ^3*δ^[3] J/J
    Reduces O ((T*F+2*V*U+L)/E) ((4+3*(u₁/d))*(z₂/d^2)) := by
  intro Z J ρ E T V U F L
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨ii,_,_,nx,nd,_,_,_,_,fac,nZ,nJ,rZ,_,_,rate,_⟩ := chart
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have nA := pow_ne_zero 2 (inv_ne_zero nk)
  have a : Reduces O (realInclusion m.a) (putConstant co (m.a:ℂ)) := co.specialize _
  have na : putConstant co (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have nw := rate.nonzero nd
  have nz₁ := right_ne_zero_of_mul (div_ne_zero_iff.mp nw).1
  have nr : ρ ≠ 0 := div_ne_zero nZ nz₁
  have rz : ρ*δ Z=Z := div_mul_cancel₀ _ nz₁
  have wr : (η*δ Z/Z)*ρ = η := by
    rw [div_mul_eq_mul_div,mul_assoc,mul_comm (δ Z),rz,mul_div_cancel_right₀ _ nZ]
  change Reduces O ((k h)⁻¹^2*η^3*(2*(read55 h r (pair97 false 1 3)+
    read55 h r (pair97 false 2 2)))/disc94 h r) _ at fr
  rw [mul_add (2:K),(split_pair97 h r ii 1 3).1,(split_pair97 h r ii 2 2).1,← fac] at fr
  have n2x := mul_ne_zero two_ne_zero nx
  have q := (fr.mul (two.mul a)).div (rZ.mul (rate.pow 3))
    (mul_ne_zero n2x (pow_ne_zero 3 nd))
  dsimp only [F,L,V,T,U,E]
  rw [gchange101 (realInclusion m.a) (δ J) (δ^[2] Z) (δ^[2] J) (δ^[3] Z) (δ^[3] J)
    nA nZ nJ nr nw rz wr,gres101 u₁ z₂ na n2x nd]
  exact q

end QSR.Integration.Ord.AxisField.Lower
