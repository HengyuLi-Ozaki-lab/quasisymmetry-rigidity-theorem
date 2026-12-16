import PolysAT
import DeriveAU
import ForcePAU
import ForceHAU
import ForceGAU
import TailPAU
import TailHAU
import TailGAU
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.RawAU
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 700000000
set_option maxRecDepth 172000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH MixedAK RawAP


variable {F : Type} [_root_.Field F]

noncomputable def resP (a b lam w t r5 r6 r7 r8 s r9 r10 r11 r12 r13 r14 r15 r16 n ξ L J H A C D α β dm₂ q₂ : F) :=
  let z := s*t/(4*n)
  let X := ax n t w L J-6*n*ξ
  let Y := ay n t w L J-12*n*ξ
  let Q := qxAP n t X Y
  let M := mxAP n t w L ξ
  let U := uxAP n t w L ξ
  let rp := RawAP.resP n t w ξ L J H A C D
  let M₂ := secondM n ξ X rp
  let Q₂ := secondQ n ξ X Y α β q₂
  let U₂ := secondU n ξ X Y M M₂ dm₂
  let f₂ := curvedP a b lam w t r5 r6 r7 r8 s z n
    X (Y-8*X) (Q-14*Y+72*X) (-n*ξ*z)
    ((-n*ξ*z)*(n+2)-z*X)
    ((-n*ξ*z)*(4*n)+z*(M-Y-n*X))
    (z*(U-Q+M*(n+2)-n*(2-n)*X+n*(M-Y)+X*4*n+(n-2)*(M-Y-n*X)))
    α (β-8*α+2*X^2) (Q₂-14*β+72*α+7*X*Y-36*X^2) (n^2*ξ^2*z)
    ((n^2*ξ^2*z)*(n+2)+n*ξ*z*X-z*α)
    ((n^2*ξ^2*z)*(4*n)-n*ξ*z*(M-Y-n*X)+z*(M₂-β-n*α))
    (-n*ξ*z*(U-Q+M*(n+2)-n*(2-n)*X+n*(M-Y)+X*4*n+(n-2)*(M-Y-n*X))+z*(U₂-Q₂+M₂*(n+2)-M*X-n*(2-n)*α+n*(M₂-β)+α*4*n+X*(M-Y-n*X)+(n-2)*(M₂-β-n*α)))
  let g₁ := linearP a b lam w t r5 r6 r7 r8 s z n (s/t-w^2-a*b) (-4*s/t) (24*s/t)
    X (Y-8*X) (Q-14*Y+72*X) (-n*ξ*z)
    ((-n*ξ*z)*(n+2)-z*X)
    ((-n*ξ*z)*(4*n)+z*(M-Y-n*X))
    (z*(U-Q+M*(n+2)-n*(2-n)*X+n*(M-Y)+X*4*n+(n-2)*(M-Y-n*X)))
    ((z-s*w)/t) (X*s/t+s/4+2*w*(w^2+a*b)) ((Y-14*X)*s/t)
  let h₀ := FourthAT.fourthP a b lam w t r5 r6 r7 r8 (-2) 8 (-48) s z (z*(n+2)) (4*n*z) 0
    (s/t-w^2-a*b) (-4*s/t) (24*s/t) r9 r10 r11 r12 r13 r14 r15 r16
  (-(2*f₂+g₁+h₀/t)/(2*(t*s)*z)+n*ξ*RawAP.resP n t w ξ L J H A C D-n^2*ξ^2*(mu n t w L))

noncomputable def resH (a b lam w t r5 r6 r7 r8 s r9 r10 r11 r12 r13 r14 r15 r16 n ξ L J H A C D α β dm₂ q₂ : F) :=
  let z := s*t/(4*n)
  let X := ax n t w L J-6*n*ξ
  let Y := ay n t w L J-12*n*ξ
  let Q := qxAP n t X Y
  let M := mxAP n t w L ξ
  let U := uxAP n t w L ξ
  let rp := RawAP.resP n t w ξ L J H A C D
  let M₂ := secondM n ξ X rp
  let Q₂ := secondQ n ξ X Y α β q₂
  let U₂ := secondU n ξ X Y M M₂ dm₂
  let f₂ := curvedH a b lam w t r5 r6 r7 r8 s z n
    X (Y-8*X) (Q-14*Y+72*X) (-n*ξ*z)
    ((-n*ξ*z)*(n+2)-z*X)
    ((-n*ξ*z)*(4*n)+z*(M-Y-n*X))
    (z*(U-Q+M*(n+2)-n*(2-n)*X+n*(M-Y)+X*4*n+(n-2)*(M-Y-n*X)))
    α (β-8*α+2*X^2) (Q₂-14*β+72*α+7*X*Y-36*X^2) (n^2*ξ^2*z)
    ((n^2*ξ^2*z)*(n+2)+n*ξ*z*X-z*α)
    ((n^2*ξ^2*z)*(4*n)-n*ξ*z*(M-Y-n*X)+z*(M₂-β-n*α))
    (-n*ξ*z*(U-Q+M*(n+2)-n*(2-n)*X+n*(M-Y)+X*4*n+(n-2)*(M-Y-n*X))+z*(U₂-Q₂+M₂*(n+2)-M*X-n*(2-n)*α+n*(M₂-β)+α*4*n+X*(M-Y-n*X)+(n-2)*(M₂-β-n*α)))
  let g₁ := linearH a b lam w t r5 r6 r7 r8 s z n (s/t-w^2-a*b) (-4*s/t) (24*s/t)
    X (Y-8*X) (Q-14*Y+72*X) (-n*ξ*z)
    ((-n*ξ*z)*(n+2)-z*X)
    ((-n*ξ*z)*(4*n)+z*(M-Y-n*X))
    (z*(U-Q+M*(n+2)-n*(2-n)*X+n*(M-Y)+X*4*n+(n-2)*(M-Y-n*X)))
    ((z-s*w)/t) (X*s/t+s/4+2*w*(w^2+a*b)) ((Y-14*X)*s/t)
  let h₀ := FourthAT.fourthH a b lam w t r5 r6 r7 r8 (-2) 8 (-48) s z (z*(n+2)) (4*n*z) 0
    (s/t-w^2-a*b) (-4*s/t) (24*s/t) r9 r10 r11 r12 r13 r14 r15 r16
  (-(2*f₂+g₁+h₀/t)/(2*(6*a^2*t)*z)+n*ξ*RawAP.resH n t w ξ L J H A C D-n^2*ξ^2*(MixedAK.h0 n t w L))

noncomputable def resG (a b lam w t r5 r6 r7 r8 s r9 r10 r11 r12 r13 r14 r15 r16 n ξ L J H A C D α β dm₂ q₂ : F) :=
  let z := s*t/(4*n)
  let X := ax n t w L J-6*n*ξ
  let Y := ay n t w L J-12*n*ξ
  let Q := qxAP n t X Y
  let M := mxAP n t w L ξ
  let U := uxAP n t w L ξ
  let rp := RawAP.resP n t w ξ L J H A C D
  let M₂ := secondM n ξ X rp
  let Q₂ := secondQ n ξ X Y α β q₂
  let U₂ := secondU n ξ X Y M M₂ dm₂
  let f₂ := curvedG a b lam w t r5 r6 r7 r8 s z n
    X (Y-8*X) (Q-14*Y+72*X) (-n*ξ*z)
    ((-n*ξ*z)*(n+2)-z*X)
    ((-n*ξ*z)*(4*n)+z*(M-Y-n*X))
    (z*(U-Q+M*(n+2)-n*(2-n)*X+n*(M-Y)+X*4*n+(n-2)*(M-Y-n*X)))
    α (β-8*α+2*X^2) (Q₂-14*β+72*α+7*X*Y-36*X^2) (n^2*ξ^2*z)
    ((n^2*ξ^2*z)*(n+2)+n*ξ*z*X-z*α)
    ((n^2*ξ^2*z)*(4*n)-n*ξ*z*(M-Y-n*X)+z*(M₂-β-n*α))
    (-n*ξ*z*(U-Q+M*(n+2)-n*(2-n)*X+n*(M-Y)+X*4*n+(n-2)*(M-Y-n*X))+z*(U₂-Q₂+M₂*(n+2)-M*X-n*(2-n)*α+n*(M₂-β)+α*4*n+X*(M-Y-n*X)+(n-2)*(M₂-β-n*α)))
  let g₁ := linearG a b lam w t r5 r6 r7 r8 s z n (s/t-w^2-a*b) (-4*s/t) (24*s/t)
    X (Y-8*X) (Q-14*Y+72*X) (-n*ξ*z)
    ((-n*ξ*z)*(n+2)-z*X)
    ((-n*ξ*z)*(4*n)+z*(M-Y-n*X))
    (z*(U-Q+M*(n+2)-n*(2-n)*X+n*(M-Y)+X*4*n+(n-2)*(M-Y-n*X)))
    ((z-s*w)/t) (X*s/t+s/4+2*w*(w^2+a*b)) ((Y-14*X)*s/t)
  let h₀ := FourthAT.fourthG a b lam w t r5 r6 r7 r8 (-2) 8 (-48) s z (z*(n+2)) (4*n*z) 0
    (s/t-w^2-a*b) (-4*s/t) (24*s/t) r9 r10 r11 r12 r13 r14 r15 r16
  (-(2*f₂+g₁+h₀/t)/(2*(2*t*a^2*s)*z)+n*ξ*RawAP.resG n t w ξ L J H A C D-n^2*ξ^2*(MixedAK.b0 n t w L J))

end QSR.Integration.Ord.AxisField.Lower.RawAU
