import Terms106
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000

/-- Clear only the clock denominators in the face. -/
private theorem faceH107 {a A Z J ρ I D T V U F L x p q : K}
    (nz : Z ≠ 0) (nj : J ≠ 0) (nr : ρ ≠ 0) (nA : A ≠ 0) (fac : Z*J = D)
    (y : 2*I*ρ^2*x = Z*V-J*U)
    (w : 2*I*ρ^3*p = D*(F-L)) (w' : 2*I*ρ^3*q = D*(V*T-U)) :
    -2*I*a*ρ^2*(-2*(p+q)-A⁻¹*a*x) =
      D*Z*((F-L+V*T-U+a*ρ/(2*A*J)*V)/(ρ*Z/(2*a)) - a^2/(A*Z^2)*U) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have e : D*Z/(ρ*Z/(2*a)) = 2*a*D/ρ := by
    rw [div_div_eq_mul_div]
    field_simp [nz,nr]
    ring
  have g : D*Z*(a*ρ/(2*A*J))/(ρ*Z/(2*a)) = a^2*A⁻¹*Z := by
    rw [div_div_eq_mul_div,← fac]
    field_simp [nz,nj,nr,nA]
    ring
  have n : D*Z*(a^2/(A*Z^2)) = a^2*A⁻¹*J := by
    rw [← fac]
    field_simp [nz,nA]
    ring
  calc
    _ = 2*a/ρ*(2*I*ρ^3*p+2*I*ρ^3*q)+a^2*A⁻¹*(2*I*ρ^2*x) := by
      field_simp [nr]
      ring
    _ = D*Z/(ρ*Z/(2*a))*(F-L+V*T-U)+D*Z*(a*ρ/(2*A*J))/(ρ*Z/(2*a))*V-
        D*Z*(a^2/(A*Z^2))*U := by rw [e,g,n,w,w',y]; ring
    _ = _ := by ring

private theorem shiftH107 {a Z J ρ I D T V U x y z p q r s : K}
    (na : a ≠ 0)
    (vx : 2*I*x = Z-J) (vy : 2*I*ρ*y = Z-J*T) (vz : 2*I*ρ^2*z = Z*V-J*U)
    (dp : 2*p = D*(1+1)) (dq : 2*ρ*q = D*(T+1))
    (dr : 2*ρ^2*r = D*(U+V)) (ds : 2*ρ^2*s = D*(T+T)) :
    -2*I*a*ρ^2*(((-(2*z)*p + -(2*y)*q) + -(4*x)*(r+s))/a) =
      D*(Z*(4*V+5*T+2*U+1)-J*(4*U+5*T+2*V+T^2)) := by
  calc
    _ = (2*I*ρ^2*z)*(2*p)+(2*I*ρ*y)*(2*ρ*q)+
        2*(2*I*x)*(2*ρ^2*r+2*ρ^2*s) := by
      field_simp [na]
      ring
    _ = _ := by rw [vx,vy,vz,dp,dq,dr,ds]; ring

private theorem restH107 {a A ρ I D T V U p q w x y z : K}
    (adj : y=x+2*a*A)
    (dp : 2*ρ^2*p = D*(U+V)) (dq : 2*ρ^2*q = D*(T+T))
    (dw : 2*I*ρ^2*w = D*(V-U)) :
    -2*I*a*ρ^2*(x*p+(y*q+z*w)) =
      -D*(I*a*(x*(V+U+2*T))+4*(I*a^2*A)*T+a*(z*(V-U))) := by
  calc
    _ = -I*a*(x*(2*ρ^2*p)+y*(2*ρ^2*q))-a*z*(2*I*ρ^2*w) := by ring
    _ = _ := by rw [adj,dp,dq,dw]; ring

private theorem combineH107 {a A Z J ρ I D T V U H f s r x y : K}
    (nz : Z ≠ 0) (nd : D ≠ 0)
    (hf : -2*I*a*ρ^2*f = D*Z*H)
    (hs : -2*I*a*ρ^2*s = D*(Z*(4*V+5*T+2*U+1)-J*(4*U+5*T+2*V+T^2)))
    (hr : -2*I*a*ρ^2*r = -D*(I*a*(x*(V+U+2*T))+4*(I*a^2*A)*T+a*(y*(V-U)))) :
    -2*I*a*(ρ^2*((f+s)+r)/D/Z) =
      H+(4*V+5*T+2*U+1)-(J/Z)*(4*U+5*T+2*V+T^2)-
      (I*a/Z)*(x*(V+U+2*T))-4*(I*a^2*A/Z)*T-(a/Z)*(y*(V-U)) := by
  rw [div_div,← mul_div_assoc,← mul_assoc,mul_add,mul_add,hf,hs,hr]
  rw [div_eq_iff (mul_ne_zero nd nz)]
  field_simp [nz]
  ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

theorem projectH107 {co : ConstantsIn O} {i : ℂ} {v b d : ResidueField O}
    (chart : Chart95 h r O co v η i b d) (adj : read55 h r part101H3 = read55 h r part101H2 + 2*realInclusion m.a*(k h)⁻¹^2) :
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
    let n := a^2/(A*Z^2)
    let D := disc94 h r
    let I := algebraMap ℂ K i;
    -2*I*a*(ρ^2*read55 h r topH106 / D / Z) =
      (F-L+V*T-U+G*V)/E - n*U +
      (4*V+5*T+2*U+1) - (J/Z)*(4*U+5*T+2*V+T^2) -
      (I*a/Z)*(read55 h r part101H2*(V+U+2*T)) - 4*c*T -
      (a/Z)*(read55 h r part101H5*(V-U)) := by
  intro a A Z J ρ E T V U F L G c n D I
  obtain ⟨ii,_,_,_,nd,_,_,_,_,fac,nZ,nJ,_,_,_,rate,_⟩ := chart
  have nz₁ := right_ne_zero_of_mul (div_ne_zero_iff.mp (rate.nonzero nd)).1
  have nr : ρ ≠ 0 := div_ne_zero nZ nz₁
  have nA : A ≠ 0 := pow_ne_zero _ (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have na : a ≠ 0 := (map_ne_zero (algebraMap ℂ K)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nD : D ≠ 0 := by unfold D; rw [← fac]; exact mul_ne_zero nZ nJ
  have vec (l : ℕ) {z u : K} (rz : ρ^l*δ^[l] Z = Z*z) (rj : ρ^l*δ^[l] J = J*u) :
      2*I*ρ^l*read55 h r (vec97 l).2 = Z*z-J*u := by
    rw [← rz,← rj,← mul_sub]
    unfold Z J I
    rw [(split_vec97 h r i l).1,(split_vec97 h r i l).2]
    ring
  have pair (l j : ℕ) {z u p q : K}
      (rz : ρ^l*δ^[l] Z = Z*z) (rj : ρ^l*δ^[l] J = J*u)
      (rp : ρ^j*δ^[j] Z = Z*p) (rq : ρ^j*δ^[j] J = J*q) :
      2*ρ^(l+j)*read55 h r (pair97 false l j) = D*(z*q+p*u) ∧
      2*I*ρ^(l+j)*read55 h r (pair97 true l j) = D*(p*u-z*q) := by
    have x : ρ^(l+j)*(δ^[l] Z*δ^[j] J) = D*(z*q) := by
      rw [pow_add,mul_mul_mul_comm,rz,rq,mul_mul_mul_comm Z]
      exact congrArg (· * (z*q)) fac
    have y : ρ^(l+j)*(δ^[j] Z*δ^[l] J) = D*(p*u) := by
      rw [Nat.add_comm l j,pow_add,mul_mul_mul_comm,rp,rj,mul_mul_mul_comm Z]
      exact congrArg (· * (p*u)) fac
    obtain ⟨dot,wed⟩ := split_pair97 h r ii l j
    constructor
    · rw [mul_comm 2,mul_assoc,dot,mul_add,x,y,mul_add]
    · unfold I
      rw [mul_comm (2*algebraMap ℂ K i),mul_assoc,wed,mul_sub,y,x,mul_sub]
  have z₀ : ρ^0*δ^[0] Z = Z*1 := by rw [pow_zero,Function.iterate_zero_apply,one_mul,mul_one]
  have j₀ : ρ^0*δ^[0] J = J*1 := by rw [pow_zero,Function.iterate_zero_apply,one_mul,mul_one]
  have z₁ : ρ^1*δ^[1] Z = Z*1 := by rw [pow_one,mul_one]; exact div_mul_cancel₀ _ nz₁
  have j₁ : ρ^1*δ^[1] J = J*T := by rw [pow_one]; exact (mul_div_cancel₀ _ nJ).symm
  have z₂ : ρ^2*δ^[2] Z = Z*V := (mul_div_cancel₀ _ nZ).symm
  have j₂ : ρ^2*δ^[2] J = J*U := (mul_div_cancel₀ _ nJ).symm
  have z₃ : ρ^3*δ^[3] Z = Z*F := (mul_div_cancel₀ _ nZ).symm
  have j₃ : ρ^3*δ^[3] J = J*L := (mul_div_cancel₀ _ nJ).symm
  have v₀ := vec 0 z₀ j₀
  have v₁ := vec 1 z₁ j₁
  have v₂ := vec 2 z₂ j₂
  have d₀ := (pair 0 0 z₀ j₀ z₀ j₀).1
  have d₁ := (pair 0 1 z₀ j₀ z₁ j₁).1
  have d₂ := (pair 0 2 z₀ j₀ z₂ j₂).1
  have d₁₁ := (pair 1 1 z₁ j₁ z₁ j₁).1
  have w₂ := (pair 0 2 z₀ j₀ z₂ j₂).2
  have w₃ := (pair 0 3 z₀ j₀ z₃ j₃).2
  have w₁₂ := (pair 1 2 z₁ j₁ z₂ j₂).2
  simp only [Nat.reduceAdd,pow_zero,pow_one,mul_one,one_mul] at v₀ v₁ d₀ d₁ d₂ d₁₁ w₂ w₃ w₁₂
  have hf := faceH107 (a:=a) nZ nJ nr nA fac v₂ w₃ w₁₂
  have ha : A⁻¹ = (k h)^2 := by unfold A; rw [← inv_pow,inv_inv]
  rw [ha] at hf
  have hs := shiftH107 na v₀ v₁ v₂ d₀ d₁ d₂ d₁₁
  have hr := restH107 (z:=read55 h r part101H5) adj d₂ d₁₁ w₂
  exact combineH107 nZ nD hf hs hr

end QSR.Integration.Ord.AxisField.Lower
