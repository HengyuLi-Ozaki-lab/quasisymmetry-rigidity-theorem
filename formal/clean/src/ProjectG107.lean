import Terms106
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000

/-- Keep both isotropic products in the exact correction. Only the
second vanishes on reduction, by the smallness of A J. -/
private theorem gform107 {F : Type} [Field F] [CharZero F]
    (A η : F) {a I Z J Z₁ J₁ Z₂ J₂ X Y₁ Y₂ P Q R : F}
    (na : a ≠ 0) (nz : Z ≠ 0) (nj : J ≠ 0) (ii : I^2 = -1)
    (x : 2*X = Z+J) (y₁ : 2*I*Y₁ = Z₁-J₁) (y₂ : 2*I*Y₂ = Z₂-J₂)
    (p : 2*P = Z₁*J₂+Z₂*J₁) (q : 2*I*Q = Z₁*J-Z*J₁) (r : 2*I*R = Z₂*J-Z*J₂) :
    A*η^3*((-(7*X)*P+Y₂*Q+7*Y₁*R)/a)/(Z*J) =
      -(A*Z)/(2*a)*((4*(η*Z₁/Z)+3*(η*J₁/J))*(η^2*Z₂/Z)) +
      -(A*J)/(2*a)*((4*(η*J₁/J)+3*(η*Z₁/Z))*(η^2*J₂/J)) := by
  have reduce : -(7*X)*P+Y₂*Q+7*Y₁*R =
      -((4*Z₁*J+3*Z*J₁)*Z₂+(4*J₁*Z+3*J*Z₁)*J₂)/2 := by
    apply mul_left_injective₀ (show (4:F) ≠ 0 by norm_num)
    calc
      _ = -(7*(2*X)*(2*P)+(2*I*Y₂)*(2*I*Q)+7*(2*I*Y₁)*(2*I*R)) := by
        linear_combination (4*Y₂*Q+28*Y₁*R)*ii
      _ = _ := by
        rw [x,y₁,y₂,p,q,r]
        ring
  rw [reduce]
  field_simp
  ring_nf
  field_simp [na,nz,nj]
  ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

theorem projectG107 {co : ConstantsIn O} {i : ℂ} {v b d : ResidueField O}
    (chart : Chart95 h r O co v η i b d) (adj : read55 h r part101G8 = read55 h r part101G9 - realInclusion m.a*(k h)⁻¹^2) :
    let a := realInclusion m.a
    let A := (k h)⁻¹^2
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*a)
    let T := ρ*δ J/J
    let V := ρ^2*δ^[2] Z/Z
    let U := ρ^2*δ^[2] J/J
    let F := ρ^3*δ^[3] Z/Z
    let L := ρ^3*δ^[3] J/J
    let G := a*ρ/(2*A*J)
    let c := algebraMap ℂ K i*a^2*A/Z
    let D := disc94 h r
    let I := algebraMap ℂ K i
    2*a*(ρ^3*read55 h r topG106 / D / Z) =
      (T*F+2*V*U+L)/E - (4+3*T)*V - (J/Z)*((4*T+3)*U) +
      (a/Z)*(read55 h r part101G3*(F+L)+read55 h r part101G5*(U+V*T) -
        I*read55 h r part101G9*(F-L+V*T-U)) + c*(F-L) := by
  intro a A Z J ρ E T V U F L G c D I
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨ii,_,_,_,nd,_,_,_,_,fac,nZ,nJ,_,_,_,rate,_⟩ := chart
  change Z*J = D at fac
  change Z ≠ 0 at nZ
  change J ≠ 0 at nJ
  have na : a ≠ 0 := (map_ne_zero _).mpr m.a_ne
  have nz₁ : δ Z ≠ 0 := right_ne_zero_of_mul (div_ne_zero_iff.mp (rate.nonzero nd)).1
  have nr : ρ ≠ 0 := div_ne_zero nZ nz₁
  have sq : I^2 = -1 := by unfold I; rw [← map_pow,ii,map_neg,map_one]
  let x := fun n : ℕ => ρ^n * δ^[n] Z/Z
  let y := fun n : ℕ => ρ^n * δ^[n] J/J
  have x0 : x 0 = 1 := by simp only [x,Function.iterate_zero_apply,pow_zero,one_mul,div_self nZ]
  have y0 : y 0 = 1 := by simp only [y,Function.iterate_zero_apply,pow_zero,one_mul,div_self nJ]
  have x1 : x 1 = 1 := by
    change ρ^1 * δ Z/Z = 1
    rw [pow_one,show ρ*δ Z=Z from div_mul_cancel₀ _ nz₁,div_self nZ]
  have y1 : y 1 = T := by
    change ρ^1 * δ J/J = T
    rw [pow_one]
  have dot (n l : ℕ) : 2*(ρ^(n+l)*read55 h r (pair97 false n l)/D) =
      x n*y l+x l*y n := by
    rw [← fac,← mul_div_assoc,mul_left_comm (2:K),(split_pair97 h r ii n l).1,pow_add]
    unfold x y Z J
    ring
  have wed (n l : ℕ) : 2*(ρ^(n+l)*read55 h r (pair97 true n l)/D) =
      -I*(x l*y n-x n*y l) := by
    have shift : 2*read55 h r (pair97 true n l) = -I*
        (δ^[l] Z*δ^[n] J-δ^[n] Z*δ^[l] J) := by
      rw [← (split_pair97 h r ii n l).2]
      change 2*_ = -I*(2*I*_)
      linear_combination 2*read55 h r (pair97 true n l)*sq
    rw [← fac,← mul_div_assoc,mul_left_comm (2:K),shift,pow_add]
    unfold x y
    ring
  have face : 2*a*(ρ^3*read55 h r face97G/D/Z) = (T*F+2*V*U+L)/E := by
    have p := dot 1 3
    have q := dot 2 2
    rw [x1,y1,one_mul] at p
    change 2*(ρ^4*read55 h r (pair97 false 1 3)/D) = L+F*T at p
    change 2*(ρ^4*read55 h r (pair97 false 2 2)/D) = V*U+V*U at q
    have eq : ρ^4*read55 h r face97G/D = T*F+2*V*U+L := by
      change ρ^4*(2*(read55 h r (pair97 false 1 3)+read55 h r (pair97 false 2 2)))/D = _
      linear_combination p+q
    rw [← eq]
    unfold E
    rw [div_div_eq_mul_div,eq_div_iff (mul_ne_zero nr nZ)]
    rw [mul_assoc (2*a),mul_comm ρ Z,← mul_assoc (_/Z) Z ρ,div_mul_cancel₀ _ nZ]
    ring
  have corr : 2*a*(ρ^3*read55 h r diffG101/D/Z) =
      -(4+3*T)*V-(J/Z)*((4*T+3)*U) := by
    have vx : 2*read55 h r (vec97 0).1 = Z+J := by
      have t := split_vec97 h r i 0
      rw [Function.iterate_zero_apply,Function.iterate_zero_apply] at t
      unfold Z J
      rw [t.1,t.2]
      ring
    have vy (n : ℕ) : 2*I*read55 h r (vec97 n).2 = δ^[n] Z-δ^[n] J := by
      rw [(split_vec97 h r i n).1,(split_vec97 h r i n).2]
      unfold I
      ring
    have hp := (split_pair97 h r ii 1 2).1
    have hq := (split_pair97 h r ii 0 1).2
    have hr := (split_pair97 h r ii 0 2).2
    rw [Function.iterate_zero_apply,Function.iterate_zero_apply] at hq hr
    have eq := gform107 1 ρ na nZ nJ sq vx (vy 1) (vy 2) hp hq hr
    rw [one_mul,one_mul,one_mul,fac] at eq
    have dx : ρ*δ^[1] Z/Z = 1 := by simpa only [x,pow_one] using x1
    rw [dx,mul_one,mul_one] at eq
    change ρ^3*read55 h r diffG101/D =
      -Z/(2*a)*((4+3*T)*V)+ -J/(2*a)*((4*T+3)*U) at eq
    rw [eq]
    field_simp [na,nZ]
    ring
  have d03 := dot 0 3
  have d12 := dot 1 2
  have w03 := wed 0 3
  have w12 := wed 1 2
  rw [x0,y0,mul_one,one_mul] at d03 w03
  rw [x1,y1,one_mul] at d12 w12
  change 2*(ρ^3*read55 h r (pair97 false 0 3)/D) = L+F at d03
  change 2*(ρ^3*read55 h r (pair97 false 1 2)/D) = U+V*T at d12
  change 2*(ρ^3*read55 h r (pair97 true 0 3)/D) = -I*(F-L) at w03
  change 2*(ρ^3*read55 h r (pair97 true 1 2)/D) = -I*(V*T-U) at w12
  let p := read55 h r part101G3
  let q := read55 h r part101G5
  let u := read55 h r part101G8
  let v := read55 h r part101G9
  change u=v-a*A at adj
  change 2*a*(ρ^3*((read55 h r face97G+read55 h r diffG101)+
    ((p*read55 h r (pair97 false 0 3)+q*read55 h r (pair97 false 1 2))+
    (u*read55 h r (pair97 true 0 3)+v*read55 h r (pair97 true 1 2))))/D/Z) =
      (T*F+2*V*U+L)/E - (4+3*T)*V - (J/Z)*((4*T+3)*U) +
      (a/Z)*(p*(F+L)+q*(U+V*T) - I*v*(F-L+V*T-U)) + I*a^2*A/Z*(F-L)
  rw [adj]
  linear_combination face + corr + (a/Z)*(p*d03 + q*d12 + (v-a*A)*w03 + v*w12)

end QSR.Integration.Ord.AxisField.Lower
