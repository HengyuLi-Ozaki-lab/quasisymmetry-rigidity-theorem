import Assembly100

/-! H at the first drift. After changing to the large-factor clock, the
small factor's second derivative occurs with the vanishing factor k⁻². -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8200000
set_option maxRecDepth 14000

private theorem hsplit101 (η a : K)
    {A C I Z J Z₁ J₁ Z₂ J₂ Z₃ J₃ P Q Y : K}
    (nA : A ≠ 0) (ac : A*C = 1) (nz : Z ≠ 0) (nj : J ≠ 0)
    (hp : 2*I*P = Z₃*J-Z*J₃) (hq : 2*I*Q = Z₂*J₁-Z₁*J₂)
    (hy : 2*I*Y = Z₂-J₂) :
    -2*I*(A*η^2*(-2*(P+Q)-C*a*Y)/(Z*J)) + a*((η^2*J₂/J*A)/(A*Z)) =
      η^2/(Z*J)*(2*A*(Z₃*J-Z*J₃+Z₂*J₁-Z₁*J₂)+a*Z₂) := by
  rw [mul_comm _ A,mul_div_mul_left _ _ nA,div_div]
  calc
    _ = η^2/(Z*J)*(2*A*(2*I*P+2*I*Q)+A*C*a*(2*I*Y)+a*J₂) := by
      field_simp [nz,nj]
      ring
    _ = _ := by rw [hp,hq,hy,ac]; ring

private theorem hchange101 (a J₁ Z₂ J₂ Z₃ J₃ : K)
    {A Z J η ρ R Z₁ : K} (nA : A ≠ 0) (nz : Z ≠ 0) (nj : J ≠ 0)
    (nr : ρ ≠ 0) (nw : R ≠ 0) (rz : ρ*Z₁ = Z) (wr : R*ρ = η) :
    (ρ^3*Z₃/Z-ρ^3*J₃/J+ρ^2*Z₂/Z*(ρ*J₁/J)-ρ^2*J₂/J+
      a*ρ/(2*A*J)*(ρ^2*Z₂/Z))/(ρ*Z/(2*a)) =
      η^2/(Z*J)*(2*A*(Z₃*J-Z*J₃+Z₂*J₁-Z₁*J₂)+a*Z₂)*a/(A*Z*R^2) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have one : ρ*Z₁/Z = 1 := by rw [rz,div_self nz]
  have cut : (ρ^3*Z₃/Z-ρ^3*J₃/J+ρ^2*Z₂/Z*(ρ*J₁/J)-ρ*Z₁/Z*(ρ^2*J₂/J)+
      a*ρ/(2*A*J)*(ρ^2*Z₂/Z)) * (A*Z) =
      ρ^3/(2*J)*(2*A*(Z₃*J-Z*J₃+Z₂*J₁-Z₁*J₂)+a*Z₂) := by
    have s : (ρ^3*Z₃/Z-ρ^3*J₃/J)*(A*Z) = ρ^3/(2*J)*(2*A*(Z₃*J-Z*J₃)) := by
      field_simp [nz,nj]
      ring
    have t : (ρ^2*Z₂/Z*(ρ*J₁/J)-ρ*Z₁/Z*(ρ^2*J₂/J))*(A*Z) =
        ρ^3/(2*J)*(2*A*(Z₂*J₁-Z₁*J₂)) := by
      field_simp [nz,nj]
      ring
    have u : a*ρ/(2*A*J)*(ρ^2*Z₂/Z)*(A*Z) = ρ^3/(2*J)*(a*Z₂) := by
      field_simp [nA,nz,nj]
      ring
    rw [add_mul,add_sub_assoc,add_mul,s,t,u]
    ring
  rw [← wr,← one_mul (ρ^2*J₂/J),← one,div_div_eq_mul_div,
    div_eq_div_iff (mul_ne_zero nr nz) (mul_ne_zero (mul_ne_zero nA nz) (pow_ne_zero 2 nw)),
    mul_mul_mul_comm _ _ (A*Z),cut]
  field_simp [nz,nj]
  ring

private theorem hres101 {F : Type} [Field F] [CharZero F]
    {a I x d : F} (u₁ z₂ u₂ : F) (na : a ≠ 0) (ni : I ≠ 0) (nx : x ≠ 0) (nd : d ≠ 0) :
    -(4*(z₂/d^2)+5*(u₁/d)+2*(u₂/d^2)+1) =
      -2*I*(x/(2*I*a)*(4*z₂+d^2+5*d*u₁+2*u₂))*a/(x*d^2) := by
  rw [eq_div_iff (mul_ne_zero nx (pow_ne_zero 2 nd))]
  field_simp [na,ni,nd]
  ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem hclock101 (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
    {co : ConstantsIn O} {η : K} {i : ℂ} {v b d u₁ z₂ u₂ γ : ResidueField O}
    (st : Reduces O (k h)⁻¹ 0) (chart : Chart95 h r O co v η i b d)
    (pt : Points96 h O η i u₁ z₂ u₂ γ)
    (fr : let a := putConstant co (m.a:ℂ)
          Reduces O ((k h)⁻¹^2*η^2*read55 h r face97H/disc94 h r)
            (2*(2*a/b)/(2*putConstant co i*a)*(4*z₂+d^2+5*d*u₁+2*u₂))) :
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*realInclusion m.a)
    let T := ρ*δ J/J
    let V := ρ^2*δ^[2] Z/Z
    let U := ρ^2*δ^[2] J/J
    let F := ρ^3*δ^[3] Z/Z
    let L := ρ^3*δ^[3] J/J
    let g₀ := realInclusion m.a*ρ/(2*(k h)⁻¹^2*J)
    Reduces O ((F-L+V*T-U+g₀*V)/E) (-(4*(z₂/d^2)+5*(u₁/d)+2*(u₂/d^2)+1)) := by
  intro Z J ρ E T V U F L g₀
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨ii,_,_,nx,nd,_,_,_,_,fac,nZ,nJ,rZ,_,_,rate,_⟩ := chart
  have ni : putConstant co i ≠ 0 := by
    apply (map_ne_zero _).mpr
    intro zero
    rw [zero] at ii
    norm_num at ii
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have nA := pow_ne_zero 2 (inv_ne_zero nk)
  have ac : (k h)⁻¹^2*(k h)^2 = 1 := by rw [← mul_pow,inv_mul_cancel₀ nk,one_pow]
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
  have hp := (split_pair97 h r ii 0 3).2
  rw [Function.iterate_zero_apply,Function.iterate_zero_apply] at hp
  have hq := (split_pair97 h r ii 1 2).2
  have hy : 2*algebraMap ℂ K i*read55 h r (vec97 2).2 =
      δ^[2] Z-δ^[2] J := by
    unfold Z J
    rw [(split_vec97 h r i 2).1,(split_vec97 h r i 2).2]
    ring
  change Reduces O ((k h)⁻¹^2*η^2*(-2*(read55 h r (pair97 true 0 3)+
    read55 h r (pair97 true 1 2))-(k h)^2*realInclusion m.a*read55 h r (vec97 2).2)/
    disc94 h r) _ at fr
  have n2x := mul_ne_zero two_ne_zero nx
  have s₂ : Reduces O (η^2*δ^[2] (little95 h i)/little95 h i) u₂ := pt.2.2.1
  have correction := a.mul ((s₂.mul (st.pow 2)).div rZ n2x)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,mul_zero] at correction
  have q := ((((two.neg.mul (co.specialize i)).mul fr).add correction).mul a).div
    (rZ.mul (rate.pow 2)) (mul_ne_zero n2x (pow_ne_zero 2 nd))
  rw [add_zero,← fac,hsplit101 η (realInclusion m.a) nA ac nZ nJ hp hq hy] at q
  dsimp only [F,L,V,T,U,g₀,E,Z,J]
  rw [hchange101 (realInclusion m.a) (δ J) (δ^[2] Z) (δ^[2] J) (δ^[3] Z) (δ^[3] J)
    nA nZ nJ nr nw rz wr,hres101 u₁ z₂ u₂ na ni n2x nd]
  exact q

end QSR.Integration.Ord.AxisField.Lower
