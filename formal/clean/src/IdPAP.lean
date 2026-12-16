import NetPAP
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.RawAP
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 700000000
set_option maxRecDepth 172000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH MixedAK

variable {F : Type} [_root_.Field F] [CharZero F]

theorem identifyP (a b lam w t r5 r6 r7 r8 s z n L J H ξ : F)
    (na : a≠0) (nt : t≠0) (ns : s≠0) (nn : n≠0)
    (e1 : n*z*4=s*t) (e2 : s^2 = -4*a^2) (e3 : J*s=a*(r5-4*lam))
    (e4 : L*t^2=s) (e5 : H*s=a*lam) :
    let X := ax n t w L J-6*n*ξ
    let Y := ay n t w L J-12*n*ξ
    let Q := qxAP n t X Y
    let M := mxAP n t w L ξ
    let U := uxAP n t w L ξ
    2*RawAP.slopeP a b lam w t r5 r6 r7 r8 s z n X (Y-8*X) (Q-14*Y+72*X)
        (-n*ξ*z) ((-n*ξ*z)*(n+2)-z*X) ((-n*ξ*z)*(4*n)+z*(M-Y-n*X))
        (z*(U-Q+M*(n+2)-n*(2-n)*X+n*(M-Y)+X*4*n+(n-2)*(M-Y-n*X))) +
    thirdP2l a b lam w t r5 r6 r7 r8 (-2) 8 (-48) s z (z*(n+2)) (4*n*z) 0
      (s/t-w^2-a*b) (-4*s/t) (24*s/t) =
      -2*(t*s)*z*(resP n t w ξ L J H (a*b) (constC a b lam r6 r7 r8 w)
        (constD a b s lam r6 r7 r8 w)-n*ξ*(mu n t w L)) := by
  intro X Y Q M U
  rw [expandP]
  have ez : z = s*t*n⁻¹/4 := by
    field_simp
    linear_combination e1
  have ej : J = a*(r5-4*lam)*s⁻¹ := by
    rw [←e3,mul_assoc,mul_inv_cancel₀ ns,mul_one]
  have el : L = s*(t⁻¹)^2 := by
    rw [←e4,mul_assoc,←mul_pow,mul_inv_cancel₀ nt,one_pow,mul_one]
  have eh : H = a*lam*s⁻¹ := by
    rw [←e5,mul_assoc,mul_inv_cancel₀ ns,mul_one]
  have ea : a⁻¹ = -4*a*(s⁻¹)^2 := by
    field_simp
    linear_combination e2
  let S := s⁻¹
  let T := t⁻¹
  let N := n⁻¹
  have ha : a^2+s^2/4=0 := by linear_combination e2/4
  have hs : s*S=1 := mul_inv_cancel₀ ns
  have ht : t*T=1 := mul_inv_cancel₀ nt
  have hn : n*N=1 := mul_inv_cancel₀ nn
  dsimp only [U,Q,M,Y,X]
  delta netP resP constC constD uxAP qxAP mxAP secQ0 ax ay qu dm mu
  simp only [ez,ej,el,eh,div_eq_mul_inv,mul_inv_rev,inv_pow,ea]
  linear_combination (224*N^2*s*t + 6*N*n*s*t + 180*N*s*t - 1680*N*s*w + 896*S*a*lam*s - 224*S*a*r5*s - 2688*T^2*s^2 - 8*T*s*t^2 + 2*a*b^2*lam*t^2 + 4*a*b*r6*t^2 - 8*a*b*t^2 - 8*b^2*r8*t^2 + 4*b*lam*s*t + 2*b*lam*t^2*w^2 - 12*b*r7*t^2*w - 4*lam^2*t*w - 672*n*s*ξ - 16*r6*s*t - 8*r6*t^2*w^2 - 16*s*t + 896*s*w - 8*t^2*w^2)*ha +
      (-12*N^2*a*lam*n*s*t^3 + 3*N^2*a*n*r5*s*t^3 - 8*N*S*T*a*b*n*r8*s^2*t^2 - 12*N*S*T*a*n*r7*s^2*t^2*w - 4*N*S*a*b*n*r8*s*t^2*w^2 + 224*N*T^2*a*lam*n*s^2*t^2 - 56*N*T^2*a*n*r5*s^2*t^2 - 8*N*T*a*b*n*r8*s*t^2 - 12*N*T*a*n*r7*s*t^2*w - 4*N*a*b*n*r8*t^2*w^2 + 12*N*a*lam*s*t^3 - 3*N*a*r5*s*t^3 - 224*a*lam*s^2 + 56*a*r5*s^2)*hs +
      (20*N^2*T*n*s^3*t^2 + 56*N^2*T*s^3*t^2 + 20*N^2*n*s^3*t + 56*N^2*s^3*t - 672*N*T^3*n*s^4*t - 672*N*T^2*n*s^4 + 224*N*T*a*lam*n*s^2*t - 56*N*T*a*n*r5*s^2*t - 168*N*T*n^2*s^3*t*ξ - N*T*n*s^3*t^2/2 + 224*N*T*n*s^3*t*w + 21*N*T*s^3*t^2 - 420*N*T*s^3*t*w - 8*N*a*b*n*r8*s*t + 224*N*a*lam*n*s^2 - 56*N*a*n*r5*s^2 - 12*N*a*n*r7*s*t*w + N*b*lam*n*s^3*t - N*lam^2*n*s^2*t*w - 168*N*n^2*s^3*ξ - 4*N*n*r6*s^3*t - 9*N*n*s^3*t/2 + 224*N*n*s^3*w + 25*N*s^3*t - 420*N*s^3*w + 2*s^3*t)*ht +
      (-3*N^3*s^2*t^4 - 9*N^2*s^2*t^4/4 + 53*N^2*s^2*t^3*w/2 - 12*N*a*lam*s*t^3 + 3*N*a*r5*s*t^3 - N*n^2*s^2*t^3*ξ + 2*N*n*s^2*t^3*ξ + 20*N*s^3*t + 5*N*s^2*t^4/8 - 17*N*s^2*t^3*w/4 + 12*N*s^2*t^3*ξ - 30*N*s^2*t^2*w^2 - 672*T^2*s^4 + a*b^2*lam*s^2*t^2/2 + a*b*r6*s^2*t^2 - 8*a*b*r8*s*t - 4*a*b*r8*t^2*w^2 - 2*a*b*s^2*t^2 + 224*a*lam*s^2 - 56*a*r5*s^2 - 12*a*r7*s*t*w - 2*b^2*r8*s^2*t^2 + b*lam*s^3*t + b*lam*s^2*t^2*w^2/2 - 3*b*r7*s^2*t^2*w - lam^2*s^2*t*w - 168*n*s^3*ξ - 4*r6*s^3*t - 2*r6*s^2*t^2*w^2 - 6*s^3*t + 224*s^3*w - 2*s^2*t^2*w^2)*hn

end QSR.Integration.Ord.AxisField.Lower.RawAP
