import SimpleBH
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 185000
attribute [local instance] czW1f
namespace ExactBH
open CornerBF ZeroBE
variable {O : ValuationSubring K} {ρ θ : K} {σ τ : ℕ → K}


variable {q B U M R d A : K}

structure Param (q B U M R d A : K) : Prop where
  nq : q≠0
  nr : R≠0
  hd : B-1=q^2*d
  hu : R-2=q*U
  hm : R^2-4+16*q=q^2*M
  hs : R^2*A=B

theorem divideOut {y v : K} (p : Param q B U M R d A) (n : ℕ)
    (h : y*R^n=q^2*v) : y/(q*R)^2=v/R^(n+2) := by
  apply (div_eq_div_iff (pow_ne_zero _ (mul_ne_zero p.nq p.nr)) (pow_ne_zero _ p.nr)).mpr
  rw [pow_add,←mul_assoc,h,mul_pow]
  ring

theorem Param.getP (p : Param q B U M R d A) :
    (0-(1-4*A)/2-4*(q*R)*A)/(q*R)^2=
      ((4*d-M-8*(U+q*R*d))/2)/R^4 := by
  apply divideOut p 2
  linear_combination (2-4*q*R)*p.hs-p.hm/2+(2-4*q*R)*p.hd-4*q*p.hu

theorem Param.getZ (p : Param q B U M R d A) (w : K) :
    (A*(2+2*q^2*B-2*q*B)-2*A+4*(q*R)*A^2+10*(q*R)*A*(1-4*A)*w)/(q*R)^2=
      (B^2*(-2*U+2*R)+10*B*(-16+q*(M-4*d))*w)/R^5 := by
  apply divideOut p 3
  have hs2 : (R^2)^2*A^2=B^2 := by rw [←mul_pow,p.hs]
  linear_combination (2*q*(q-1)*B*R+10*q*R^2*w)*p.hs+(4*q-40*q*w)*hs2
    -2*q*B^2*p.hu+10*q*B*w*(p.hm-4*p.hd)

theorem Param.getY (p : Param q B U M R d A) (L : K) :
    (A*(-12+32*q*B+q^2*L)+1+8*A-32*(q*R)*A^2)/(q*R)^2=
      ((M-4*d+B*L)*R+16*U+32*q*d*(B+1)*(R-1))/R^5 := by
  apply divideOut p 3
  have hs2 : (R^2)^2*A^2=B^2 := by rw [←mul_pow,p.hs]
  linear_combination R*(-4+32*q*B+q^2*L)*p.hs-32*q*hs2+
    R*(p.hm-4*p.hd)+16*q*p.hu+32*q*(R-1)*(B+1)*p.hd

theorem Param.vv (p : Param q B U M R d A) :
    vv (q^2*B) (2*q*B)/(q*R)^2=
    A*(-12+32*q*B+q^2*(-54*B+48*q*B^2-48*q^2*B^2+16*q^3*B^3-12*q^4*B^3)) := by
  rw [div_eq_iff (pow_ne_zero _ (mul_ne_zero p.nq p.nr))]
  unfold ExactBH.vv
  linear_combination
    -(q^2*(-12+32*q*B+q^2*(-54*B+48*q*B^2-48*q^2*B^2+16*q^3*B^3-12*q^4*B^3)))*p.hs

theorem Param.zz (p : Param q B U M R d A) :
    zz (q^2*B) (2*q*B)/(q*R)^2=A*(2+2*q^2*B-2*q*B) := by
  rw [div_eq_iff (pow_ne_zero _ (mul_ne_zero p.nq p.nr))]
  unfold ExactBH.zz
  linear_combination -(q^2*(2+2*q^2*B-2*q*B))*p.hs

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
