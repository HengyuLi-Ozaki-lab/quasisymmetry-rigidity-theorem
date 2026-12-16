import MovingAV
import CapCGAV
import CapLGAV
import CapFGAV
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.EulerAV
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {i j k l : ℤ} {n p : ℕ} {x y a b c d f r s : ResidueField O}

open JointAR StationAV RawAP RawAU FourthAT ChainAW

theorem highCG {a b lam w t r5 r6 r7 r8 s r9 r10 r11 r12 r13 r14 r15 r16 ξ L J H A C D : ResidueField O} (co : ConstantsIn O)
    (et : Eigen h O η 1 t) (ew : Eigen h O η 0 w) (pξ : Top h O η 1 ξ (t/8) (-w/2))
    (eL : Eigen h O η (-2) L) (eJ : Eigen h O η 0 J) (eH : Eigen h O η 0 H)
    (eA : Eigen h O η 0 A) (eC : Eigen h O η 0 C) (eD : Eigen h O η 0 D)
    (ea : Eigen h O η 0 a)
    (eb : Eigen h O η 0 b)
    (elam : Eigen h O η 0 lam)
    (er5 : Eigen h O η 0 r5)
    (er6 : Eigen h O η 0 r6)
    (er7 : Eigen h O η 0 r7)
    (er8 : Eigen h O η 0 r8)
    (es : Eigen h O η 0 s)
    (er9 : Eigen h O η 0 r9)
    (er10 : Eigen h O η 0 r10)
    (er11 : Eigen h O η 0 r11)
    (er12 : Eigen h O η 0 r12)
    (er13 : Eigen h O η 0 r13)
    (er14 : Eigen h O η 0 r14)
    (er15 : Eigen h O η 0 r15)
    (er16 : Eigen h O η 0 r16)
 :
    let z := s*t/(4*2)
    let X := leadX 2 t w ξ L J
    let Y := leadY 2 t w ξ L J
    let Q := qxAP 2 t X Y
    let M := mxAP 2 t w L ξ
    let U := uxAP 2 t w L ξ
    let rp := RawAP.resP 2 t w ξ L J H A C D
    let α := alpha 2 t w ξ L J H A C D
    let β := beta 2 t w ξ L J H A C D+4*α
    let M2 := secondM 2 ξ X rp
    let Q2 := secondQ 2 ξ X Y α β (obsQ 2 t w ξ L J H A C D)
    let U2 := secondU 2 ξ X Y M M2 (flowM 2 t w L (leadX 2 t w ξ L J) (corrZ 2 t w ξ L) (corrW t w L A) (RawAP.resP 2 t w ξ L J H A C D) (dotP 2 t w ξ L J H A C D))
    Top h O η 5 (curvedG a b lam w t r5 r6 r7 r8 s z 2 X (Y-8*X) (Q-14*Y+72*X) (-2*ξ*z) ((-2*ξ*z)*(2+2)-z*X) ((-2*ξ*z)*(4*2)+z*(M-Y-2*X)) (z*(U-Q+M*(2+2)-2*(2-2)*X+2*(M-Y)+X*4*2+(2-2)*(M-Y-2*X))) α (β-8*α+2*X^2) (Q2-14*β+72*α+7*X*Y-36*X^2) (2^2*ξ^2*z) ((2^2*ξ^2*z)*(2+2)+2*ξ*z*X-z*α) ((2^2*ξ^2*z)*(4*2)-2*ξ*z*(M-Y-2*X)+z*(M2-β-2*α)) (-2*ξ*z*(U-Q+M*(2+2)-2*(2-2)*X+2*(M-Y)+X*4*2+(2-2)*(M-Y-2*X))+z*(U2-Q2+M2*(2+2)-M*X-2*(2-2)*α+2*(M2-β)+α*4*2+X*(M-Y-2*X)+(2-2)*(M2-β-2*α))))
      ((((-15*a^2*r6*s^2*t^5/16)+(-1217*a^2*s^2*t^5/64))+((9*a*b*r8*s^2*t^5/16)+((3*a*lam*s^2*t^5*w^2/8)+(33*a*r7*s^2*t^5*w/32))))) ((((((-60*J*a^4*r6*t^4)+(144*J*a^4*t^4))+((36*J*a^3*b*r8*t^4)+((24*J*a^3*lam*t^4*w^2)+(66*J*a^3*r7*t^4*w))))+(((45*J*a^2*r6*s^2*t^4/2)+((-347*J*a^2*s^2*t^4/8)+(-27*J*a*b*r8*s^2*t^4/2)))+((-9*J*a*lam*s^2*t^4*w^2)+((-99*J*a*r7*s^2*t^4*w/4)+(345*a^4*r6*t^4*w/4)))))+((((-162*a^4*t^4*w)+(-207*a^3*b*r8*t^4*w/4))+((-21*a^3*lam*s*t^4)+((-69*a^3*lam*t^4*w^3/2)+(9*a^3*r5*s*t^4/2))))+(((-759*a^3*r7*t^4*w^2/8)+((-30*a^2*r6*s^2*t^4*w)+(8125*a^2*s^2*t^4*w/32)))+((18*a*b*r8*s^2*t^4*w)+((12*a*lam*s^2*t^4*w^3)+(33*a*r7*s^2*t^4*w^2))))))) := by
  letI : CharZero (ResidueField O) := co.characteristic
  intro z X Y Q M U rp α β M2 Q2 U2
  convert (ofcurvedG
      ea
      eb
      elam
      ew
      et
      er5
      er6
      er7
      er8
      es
      ((es.mul et).div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2)))
      (Eigen.lit h O η 2)
      (capX co et ew pξ eL eJ eH eA eC eD)
      ((capY co et ew pξ eL eJ eH eA eC eD).sub (((Eigen.lit h O η 8).top).mul (capX co et ew pξ eL eJ eH eA eC eD)))
      (((((capqu co et ew pξ eL eJ eH eA eC eD).sub ((((((((Eigen.lit h O η 8).neg).top).mul (capX co et ew pξ eL eJ eH eA eC eD)).mul ((Eigen.lit h O η 2).top)).add (((Eigen.lit h O η 32).top).mul (capX co et ew pξ eL eJ eH eA eC eD))).add ((((Eigen.lit h O η 4).top).mul (capY co et ew pξ eL eJ eH eA eC eD)).mul ((Eigen.lit h O η 2).top))).sub (((Eigen.lit h O η 24).top).mul (capY co et ew pξ eL eJ eH eA eC eD)))).div (Eigen.lit h O η 4)).sub (((Eigen.lit h O η 14).top).mul (capY co et ew pξ eL eJ eH eA eC eD))).add (((Eigen.lit h O η 72).top).mul (capX co et ew pξ eL eJ eH eA eC eD)))
      (((((Eigen.lit h O η 2).neg).top).mul pξ).mul (((es.mul et).div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2))).top))
      (((((((Eigen.lit h O η 2).neg).top).mul pξ).mul (((es.mul et).div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2))).top)).mul (((Eigen.lit h O η 2).add (Eigen.lit h O η 2)).top)).sub ((((es.mul et).div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2))).top).mul (capX co et ew pξ eL eJ eH eA eC eD)))
      (((((((Eigen.lit h O η 2).neg).top).mul pξ).mul (((es.mul et).div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2))).top)).mul (((Eigen.lit h O η 4).mul (Eigen.lit h O η 2)).top)).add ((((es.mul et).div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2))).top).mul (((((capmu co et ew pξ eL eJ eH eA eC eD).sub (((Eigen.lit h O η 2).top).mul ((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ))).div (Eigen.lit h O η 4)).sub (capY co et ew pξ eL eJ eH eA eC eD)).sub (((Eigen.lit h O η 2).top).mul (capX co et ew pξ eL eJ eH eA eC eD)))))
      ((((es.mul et).div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2))).top).mul (((((((((capdm co et ew pξ eL eJ eH eA eC eD).sub ((((((Eigen.lit h O η 8).mul (Eigen.lit h O η 2)).sub (Eigen.lit h O η 16)).top).mul (((capmu co et ew pξ eL eJ eH eA eC eD).sub (((Eigen.lit h O η 2).top).mul ((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ))).div (Eigen.lit h O η 4))).add ((((Eigen.lit h O η 2).mul ((Eigen.lit h O η 2).sub (Eigen.lit h O η 2))).top).mul ((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ)))).div (Eigen.lit h O η 4)).sub (((capqu co et ew pξ eL eJ eH eA eC eD).sub ((((((((Eigen.lit h O η 8).neg).top).mul (capX co et ew pξ eL eJ eH eA eC eD)).mul ((Eigen.lit h O η 2).top)).add (((Eigen.lit h O η 32).top).mul (capX co et ew pξ eL eJ eH eA eC eD))).add ((((Eigen.lit h O η 4).top).mul (capY co et ew pξ eL eJ eH eA eC eD)).mul ((Eigen.lit h O η 2).top))).sub (((Eigen.lit h O η 24).top).mul (capY co et ew pξ eL eJ eH eA eC eD)))).div (Eigen.lit h O η 4))).add ((((capmu co et ew pξ eL eJ eH eA eC eD).sub (((Eigen.lit h O η 2).top).mul ((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ))).div (Eigen.lit h O η 4)).mul (((Eigen.lit h O η 2).add (Eigen.lit h O η 2)).top))).sub ((((Eigen.lit h O η 2).mul ((Eigen.lit h O η 2).sub (Eigen.lit h O η 2))).top).mul (capX co et ew pξ eL eJ eH eA eC eD))).add (((Eigen.lit h O η 2).top).mul ((((capmu co et ew pξ eL eJ eH eA eC eD).sub (((Eigen.lit h O η 2).top).mul ((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ))).div (Eigen.lit h O η 4)).sub (capY co et ew pξ eL eJ eH eA eC eD)))).add (((capX co et ew pξ eL eJ eH eA eC eD).mul ((Eigen.lit h O η 4).top)).mul ((Eigen.lit h O η 2).top))).add ((((Eigen.lit h O η 2).sub (Eigen.lit h O η 2)).top).mul (((((capmu co et ew pξ eL eJ eH eA eC eD).sub (((Eigen.lit h O η 2).top).mul ((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ))).div (Eigen.lit h O η 4)).sub (capY co et ew pξ eL eJ eH eA eC eD)).sub (((Eigen.lit h O η 2).top).mul (capX co et ew pξ eL eJ eH eA eC eD))))))
      (capalpha co et ew pξ eL eJ eH eA eC eD)
      ((((capbeta co et ew pξ eL eJ eH eA eC eD).add (((Eigen.lit h O η 4).top).mul (capalpha co et ew pξ eL eJ eH eA eC eD))).sub (((Eigen.lit h O η 8).top).mul (capalpha co et ew pξ eL eJ eH eA eC eD))).add (((Eigen.lit h O η 2).top).mul ((capX co et ew pξ eL eJ eH eA eC eD).pow 2)))
      (((((((capq2 co et ew pξ eL eJ eH eA eC eD).sub (((((((((((((Eigen.lit h O η 8).neg).top).mul (capalpha co et ew pξ eL eJ eH eA eC eD)).mul ((Eigen.lit h O η 2).top)).add (((Eigen.lit h O η 32).top).mul (capalpha co et ew pξ eL eJ eH eA eC eD))).add ((((Eigen.lit h O η 4).top).mul ((capbeta co et ew pξ eL eJ eH eA eC eD).add (((Eigen.lit h O η 4).top).mul (capalpha co et ew pξ eL eJ eH eA eC eD)))).mul ((Eigen.lit h O η 2).top))).sub (((Eigen.lit h O η 24).top).mul ((capbeta co et ew pξ eL eJ eH eA eC eD).add (((Eigen.lit h O η 4).top).mul (capalpha co et ew pξ eL eJ eH eA eC eD))))).add (((((Eigen.lit h O η 16).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ).mul (capX co et ew pξ eL eJ eH eA eC eD))).sub (((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ).mul (capY co et ew pξ eL eJ eH eA eC eD))).add ((((Eigen.lit h O η 4).mul (Eigen.lit h O η 2)).top).mul ((capX co et ew pξ eL eJ eH eA eC eD).pow 2))).sub (((Eigen.lit h O η 32).top).mul ((capX co et ew pξ eL eJ eH eA eC eD).pow 2))).add ((((Eigen.lit h O η 16).top).mul (capX co et ew pξ eL eJ eH eA eC eD)).mul (capY co et ew pξ eL eJ eH eA eC eD)))).div (Eigen.lit h O η 4)).sub (((Eigen.lit h O η 14).top).mul ((capbeta co et ew pξ eL eJ eH eA eC eD).add (((Eigen.lit h O η 4).top).mul (capalpha co et ew pξ eL eJ eH eA eC eD))))).add (((Eigen.lit h O η 72).top).mul (capalpha co et ew pξ eL eJ eH eA eC eD))).add ((((Eigen.lit h O η 7).top).mul (capX co et ew pξ eL eJ eH eA eC eD)).mul (capY co et ew pξ eL eJ eH eA eC eD))).sub (((Eigen.lit h O η 36).top).mul ((capX co et ew pξ eL eJ eH eA eC eD).pow 2)))
      (((((Eigen.lit h O η 2).pow 2).top).mul (pξ.pow 2)).mul (((es.mul et).div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2))).top))
      ((((((((Eigen.lit h O η 2).pow 2).top).mul (pξ.pow 2)).mul (((es.mul et).div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2))).top)).mul (((Eigen.lit h O η 2).add (Eigen.lit h O η 2)).top)).add (((((Eigen.lit h O η 2).top).mul pξ).mul (((es.mul et).div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2))).top)).mul (capX co et ew pξ eL eJ eH eA eC eD))).sub ((((es.mul et).div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2))).top).mul (capalpha co et ew pξ eL eJ eH eA eC eD)))
      ((((((((Eigen.lit h O η 2).pow 2).top).mul (pξ.pow 2)).mul (((es.mul et).div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2))).top)).mul (((Eigen.lit h O η 4).mul (Eigen.lit h O η 2)).top)).sub (((((Eigen.lit h O η 2).top).mul pξ).mul (((es.mul et).div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2))).top)).mul (((((capmu co et ew pξ eL eJ eH eA eC eD).sub (((Eigen.lit h O η 2).top).mul ((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ))).div (Eigen.lit h O η 4)).sub (capY co et ew pξ eL eJ eH eA eC eD)).sub (((Eigen.lit h O η 2).top).mul (capX co et ew pξ eL eJ eH eA eC eD))))).add ((((es.mul et).div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2))).top).mul (((((caprP co et ew pξ eL eJ eH eA eC eD).add (((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ).mul (capX co et ew pξ eL eJ eH eA eC eD))).div (Eigen.lit h O η 4)).sub ((capbeta co et ew pξ eL eJ eH eA eC eD).add (((Eigen.lit h O η 4).top).mul (capalpha co et ew pξ eL eJ eH eA eC eD)))).sub (((Eigen.lit h O η 2).top).mul (capalpha co et ew pξ eL eJ eH eA eC eD)))))
      (((((((Eigen.lit h O η 2).neg).top).mul pξ).mul (((es.mul et).div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2))).top)).mul (((((((((capdm co et ew pξ eL eJ eH eA eC eD).sub ((((((Eigen.lit h O η 8).mul (Eigen.lit h O η 2)).sub (Eigen.lit h O η 16)).top).mul (((capmu co et ew pξ eL eJ eH eA eC eD).sub (((Eigen.lit h O η 2).top).mul ((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ))).div (Eigen.lit h O η 4))).add ((((Eigen.lit h O η 2).mul ((Eigen.lit h O η 2).sub (Eigen.lit h O η 2))).top).mul ((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ)))).div (Eigen.lit h O η 4)).sub (((capqu co et ew pξ eL eJ eH eA eC eD).sub ((((((((Eigen.lit h O η 8).neg).top).mul (capX co et ew pξ eL eJ eH eA eC eD)).mul ((Eigen.lit h O η 2).top)).add (((Eigen.lit h O η 32).top).mul (capX co et ew pξ eL eJ eH eA eC eD))).add ((((Eigen.lit h O η 4).top).mul (capY co et ew pξ eL eJ eH eA eC eD)).mul ((Eigen.lit h O η 2).top))).sub (((Eigen.lit h O η 24).top).mul (capY co et ew pξ eL eJ eH eA eC eD)))).div (Eigen.lit h O η 4))).add ((((capmu co et ew pξ eL eJ eH eA eC eD).sub (((Eigen.lit h O η 2).top).mul ((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ))).div (Eigen.lit h O η 4)).mul (((Eigen.lit h O η 2).add (Eigen.lit h O η 2)).top))).sub ((((Eigen.lit h O η 2).mul ((Eigen.lit h O η 2).sub (Eigen.lit h O η 2))).top).mul (capX co et ew pξ eL eJ eH eA eC eD))).add (((Eigen.lit h O η 2).top).mul ((((capmu co et ew pξ eL eJ eH eA eC eD).sub (((Eigen.lit h O η 2).top).mul ((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ))).div (Eigen.lit h O η 4)).sub (capY co et ew pξ eL eJ eH eA eC eD)))).add (((capX co et ew pξ eL eJ eH eA eC eD).mul ((Eigen.lit h O η 4).top)).mul ((Eigen.lit h O η 2).top))).add ((((Eigen.lit h O η 2).sub (Eigen.lit h O η 2)).top).mul (((((capmu co et ew pξ eL eJ eH eA eC eD).sub (((Eigen.lit h O η 2).top).mul ((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ))).div (Eigen.lit h O η 4)).sub (capY co et ew pξ eL eJ eH eA eC eD)).sub (((Eigen.lit h O η 2).top).mul (capX co et ew pξ eL eJ eH eA eC eD)))))).add ((((es.mul et).div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2))).top).mul (((((((((((capdm2 co et ew pξ eL eJ eH eA eC eD).sub (((((((Eigen.lit h O η 8).mul (Eigen.lit h O η 2)).sub (Eigen.lit h O η 16)).top).mul (((caprP co et ew pξ eL eJ eH eA eC eD).add (((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ).mul (capX co et ew pξ eL eJ eH eA eC eD))).div (Eigen.lit h O η 4))).sub (((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ).mul (((((Eigen.lit h O η 2).sub (Eigen.lit h O η 2)).top).mul (capX co et ew pξ eL eJ eH eA eC eD)).add (capY co et ew pξ eL eJ eH eA eC eD)))).add ((((Eigen.lit h O η 4).top).mul (((capmu co et ew pξ eL eJ eH eA eC eD).sub (((Eigen.lit h O η 2).top).mul ((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ))).div (Eigen.lit h O η 4))).mul (capX co et ew pξ eL eJ eH eA eC eD)))).div (Eigen.lit h O η 4)).sub (((capq2 co et ew pξ eL eJ eH eA eC eD).sub (((((((((((((Eigen.lit h O η 8).neg).top).mul (capalpha co et ew pξ eL eJ eH eA eC eD)).mul ((Eigen.lit h O η 2).top)).add (((Eigen.lit h O η 32).top).mul (capalpha co et ew pξ eL eJ eH eA eC eD))).add ((((Eigen.lit h O η 4).top).mul ((capbeta co et ew pξ eL eJ eH eA eC eD).add (((Eigen.lit h O η 4).top).mul (capalpha co et ew pξ eL eJ eH eA eC eD)))).mul ((Eigen.lit h O η 2).top))).sub (((Eigen.lit h O η 24).top).mul ((capbeta co et ew pξ eL eJ eH eA eC eD).add (((Eigen.lit h O η 4).top).mul (capalpha co et ew pξ eL eJ eH eA eC eD))))).add (((((Eigen.lit h O η 16).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ).mul (capX co et ew pξ eL eJ eH eA eC eD))).sub (((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ).mul (capY co et ew pξ eL eJ eH eA eC eD))).add ((((Eigen.lit h O η 4).mul (Eigen.lit h O η 2)).top).mul ((capX co et ew pξ eL eJ eH eA eC eD).pow 2))).sub (((Eigen.lit h O η 32).top).mul ((capX co et ew pξ eL eJ eH eA eC eD).pow 2))).add ((((Eigen.lit h O η 16).top).mul (capX co et ew pξ eL eJ eH eA eC eD)).mul (capY co et ew pξ eL eJ eH eA eC eD)))).div (Eigen.lit h O η 4))).add ((((caprP co et ew pξ eL eJ eH eA eC eD).add (((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ).mul (capX co et ew pξ eL eJ eH eA eC eD))).div (Eigen.lit h O η 4)).mul (((Eigen.lit h O η 2).add (Eigen.lit h O η 2)).top))).sub ((((capmu co et ew pξ eL eJ eH eA eC eD).sub (((Eigen.lit h O η 2).top).mul ((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ))).div (Eigen.lit h O η 4)).mul (capX co et ew pξ eL eJ eH eA eC eD))).sub ((((Eigen.lit h O η 2).mul ((Eigen.lit h O η 2).sub (Eigen.lit h O η 2))).top).mul (capalpha co et ew pξ eL eJ eH eA eC eD))).add (((Eigen.lit h O η 2).top).mul ((((caprP co et ew pξ eL eJ eH eA eC eD).add (((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ).mul (capX co et ew pξ eL eJ eH eA eC eD))).div (Eigen.lit h O η 4)).sub ((capbeta co et ew pξ eL eJ eH eA eC eD).add (((Eigen.lit h O η 4).top).mul (capalpha co et ew pξ eL eJ eH eA eC eD)))))).add (((capalpha co et ew pξ eL eJ eH eA eC eD).mul ((Eigen.lit h O η 4).top)).mul ((Eigen.lit h O η 2).top))).add ((capX co et ew pξ eL eJ eH eA eC eD).mul (((((capmu co et ew pξ eL eJ eH eA eC eD).sub (((Eigen.lit h O η 2).top).mul ((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ))).div (Eigen.lit h O η 4)).sub (capY co et ew pξ eL eJ eH eA eC eD)).sub (((Eigen.lit h O η 2).top).mul (capX co et ew pξ eL eJ eH eA eC eD))))).add ((((Eigen.lit h O η 2).sub (Eigen.lit h O η 2)).top).mul (((((caprP co et ew pξ eL eJ eH eA eC eD).add (((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ).mul (capX co et ew pξ eL eJ eH eA eC eD))).div (Eigen.lit h O η 4)).sub ((capbeta co et ew pξ eL eJ eH eA eC eD).add (((Eigen.lit h O η 4).top).mul (capalpha co et ew pξ eL eJ eH eA eC eD)))).sub (((Eigen.lit h O η 2).top).mul (capalpha co et ew pξ eL eJ eH eA eC eD)))))))) using 1 <;> try rfl
  all_goals ring

theorem highLG {a b lam w t r5 r6 r7 r8 s r9 r10 r11 r12 r13 r14 r15 r16 ξ L J H A C D : ResidueField O} (co : ConstantsIn O)
    (et : Eigen h O η 1 t) (ew : Eigen h O η 0 w) (pξ : Top h O η 1 ξ (t/8) (-w/2))
    (eL : Eigen h O η (-2) L) (eJ : Eigen h O η 0 J) (eH : Eigen h O η 0 H)
    (eA : Eigen h O η 0 A) (eC : Eigen h O η 0 C) (eD : Eigen h O η 0 D)
    (ea : Eigen h O η 0 a)
    (eb : Eigen h O η 0 b)
    (elam : Eigen h O η 0 lam)
    (er5 : Eigen h O η 0 r5)
    (er6 : Eigen h O η 0 r6)
    (er7 : Eigen h O η 0 r7)
    (er8 : Eigen h O η 0 r8)
    (es : Eigen h O η 0 s)
    (er9 : Eigen h O η 0 r9)
    (er10 : Eigen h O η 0 r10)
    (er11 : Eigen h O η 0 r11)
    (er12 : Eigen h O η 0 r12)
    (er13 : Eigen h O η 0 r13)
    (er14 : Eigen h O η 0 r14)
    (er15 : Eigen h O η 0 r15)
    (er16 : Eigen h O η 0 r16)
 :
    let z := s*t/(4*2)
    let X := leadX 2 t w ξ L J
    let Y := leadY 2 t w ξ L J
    let Q := qxAP 2 t X Y
    let M := mxAP 2 t w L ξ
    let U := uxAP 2 t w L ξ
    let rp := RawAP.resP 2 t w ξ L J H A C D
    let α := alpha 2 t w ξ L J H A C D
    let β := beta 2 t w ξ L J H A C D+4*α
    let M2 := secondM 2 ξ X rp
    let Q2 := secondQ 2 ξ X Y α β (obsQ 2 t w ξ L J H A C D)
    let U2 := secondU 2 ξ X Y M M2 (flowM 2 t w L (leadX 2 t w ξ L J) (corrZ 2 t w ξ L) (corrW t w L A) (RawAP.resP 2 t w ξ L J H A C D) (dotP 2 t w ξ L J H A C D))
    Top h O η 5 (linearG a b lam w t r5 r6 r7 r8 s z 2 (s/t-w^2-a*b) (-4*s/t) (24*s/t) X (Y-8*X) (Q-14*Y+72*X) (-2*ξ*z) ((-2*ξ*z)*(2+2)-z*X) ((-2*ξ*z)*(4*2)+z*(M-Y-2*X)) (z*(U-Q+M*(2+2)-2*(2-2)*X+2*(M-Y)+X*4*2+(2-2)*(M-Y-2*X))) ((z-s*w)/t) (X*s/t+s/4+2*w*(w^2+a*b)) ((Y-14*X)*s/t))
      ((((15*a^2*r6*s^2*t^5/8)+((-183*a^2*s^2*t^5/16)+(-9*a*b*r8*s^2*t^5/8)))+((-3*a*lam*s^2*t^5*w^2/4)+((-33*a*r7*s^2*t^5*w/16)+(-153*s^4*t^5/32))))) ((((((-75*J*a^2*r6*s^2*t^4)+(399*J*a^2*s^2*t^4/2))+((45*J*a*b*r8*s^2*t^4)+(30*J*a*lam*s^2*t^4*w^2)))+(((165*J*a*r7*s^2*t^4*w/2)+(9*J*s^4*t^4/2))+((-24*a^3*lam*s*t^4)+(9*a^3*r5*s*t^4))))+((((-9*a^2*b*lam*s^2*t^4*w/2)+(27*a^2*b*r7*s^2*t^4/2))+((321*a^2*r6*s^2*t^4*w/2)+(-2093*a^2*s^2*t^4*w/4)))+(((-189*a*b*r8*s^2*t^4*w/2)+(117*a*lam*s^3*t^4/8))+((-57*a*lam*s^2*t^4*w^3)+((-627*a*r7*s^2*t^4*w^2/4)+(117*s^4*t^4*w/8))))))) := by
  letI : CharZero (ResidueField O) := co.characteristic
  intro z X Y Q M U rp α β M2 Q2 U2
  convert (oflinearG
      ea
      eb
      elam
      ew
      et
      er5
      er6
      er7
      er8
      es
      ((es.mul et).div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2)))
      (Eigen.lit h O η 2)
      (((((es.div et).top).up).sub ((ew.pow 2).top)).sub ((ea.mul eb).top))
      ((((Eigen.lit h O η 4).neg).mul es).div et)
      (((Eigen.lit h O η 24).mul es).div et)
      (capX co et ew pξ eL eJ eH eA eC eD)
      ((capY co et ew pξ eL eJ eH eA eC eD).sub (((Eigen.lit h O η 8).top).mul (capX co et ew pξ eL eJ eH eA eC eD)))
      (((((capqu co et ew pξ eL eJ eH eA eC eD).sub ((((((((Eigen.lit h O η 8).neg).top).mul (capX co et ew pξ eL eJ eH eA eC eD)).mul ((Eigen.lit h O η 2).top)).add (((Eigen.lit h O η 32).top).mul (capX co et ew pξ eL eJ eH eA eC eD))).add ((((Eigen.lit h O η 4).top).mul (capY co et ew pξ eL eJ eH eA eC eD)).mul ((Eigen.lit h O η 2).top))).sub (((Eigen.lit h O η 24).top).mul (capY co et ew pξ eL eJ eH eA eC eD)))).div (Eigen.lit h O η 4)).sub (((Eigen.lit h O η 14).top).mul (capY co et ew pξ eL eJ eH eA eC eD))).add (((Eigen.lit h O η 72).top).mul (capX co et ew pξ eL eJ eH eA eC eD)))
      (((((Eigen.lit h O η 2).neg).top).mul pξ).mul (((es.mul et).div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2))).top))
      (((((((Eigen.lit h O η 2).neg).top).mul pξ).mul (((es.mul et).div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2))).top)).mul (((Eigen.lit h O η 2).add (Eigen.lit h O η 2)).top)).sub ((((es.mul et).div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2))).top).mul (capX co et ew pξ eL eJ eH eA eC eD)))
      (((((((Eigen.lit h O η 2).neg).top).mul pξ).mul (((es.mul et).div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2))).top)).mul (((Eigen.lit h O η 4).mul (Eigen.lit h O η 2)).top)).add ((((es.mul et).div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2))).top).mul (((((capmu co et ew pξ eL eJ eH eA eC eD).sub (((Eigen.lit h O η 2).top).mul ((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ))).div (Eigen.lit h O η 4)).sub (capY co et ew pξ eL eJ eH eA eC eD)).sub (((Eigen.lit h O η 2).top).mul (capX co et ew pξ eL eJ eH eA eC eD)))))
      ((((es.mul et).div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2))).top).mul (((((((((capdm co et ew pξ eL eJ eH eA eC eD).sub ((((((Eigen.lit h O η 8).mul (Eigen.lit h O η 2)).sub (Eigen.lit h O η 16)).top).mul (((capmu co et ew pξ eL eJ eH eA eC eD).sub (((Eigen.lit h O η 2).top).mul ((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ))).div (Eigen.lit h O η 4))).add ((((Eigen.lit h O η 2).mul ((Eigen.lit h O η 2).sub (Eigen.lit h O η 2))).top).mul ((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ)))).div (Eigen.lit h O η 4)).sub (((capqu co et ew pξ eL eJ eH eA eC eD).sub ((((((((Eigen.lit h O η 8).neg).top).mul (capX co et ew pξ eL eJ eH eA eC eD)).mul ((Eigen.lit h O η 2).top)).add (((Eigen.lit h O η 32).top).mul (capX co et ew pξ eL eJ eH eA eC eD))).add ((((Eigen.lit h O η 4).top).mul (capY co et ew pξ eL eJ eH eA eC eD)).mul ((Eigen.lit h O η 2).top))).sub (((Eigen.lit h O η 24).top).mul (capY co et ew pξ eL eJ eH eA eC eD)))).div (Eigen.lit h O η 4))).add ((((capmu co et ew pξ eL eJ eH eA eC eD).sub (((Eigen.lit h O η 2).top).mul ((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ))).div (Eigen.lit h O η 4)).mul (((Eigen.lit h O η 2).add (Eigen.lit h O η 2)).top))).sub ((((Eigen.lit h O η 2).mul ((Eigen.lit h O η 2).sub (Eigen.lit h O η 2))).top).mul (capX co et ew pξ eL eJ eH eA eC eD))).add (((Eigen.lit h O η 2).top).mul ((((capmu co et ew pξ eL eJ eH eA eC eD).sub (((Eigen.lit h O η 2).top).mul ((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ))).div (Eigen.lit h O η 4)).sub (capY co et ew pξ eL eJ eH eA eC eD)))).add (((capX co et ew pξ eL eJ eH eA eC eD).mul ((Eigen.lit h O η 4).top)).mul ((Eigen.lit h O η 2).top))).add ((((Eigen.lit h O η 2).sub (Eigen.lit h O η 2)).top).mul (((((capmu co et ew pξ eL eJ eH eA eC eD).sub (((Eigen.lit h O η 2).top).mul ((((Eigen.lit h O η 4).mul ((Eigen.lit h O η 2).pow 2)).top).mul pξ))).div (Eigen.lit h O η 4)).sub (capY co et ew pξ eL eJ eH eA eC eD)).sub (((Eigen.lit h O η 2).top).mul (capX co et ew pξ eL eJ eH eA eC eD))))))
      (((((es.mul et).div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2))).top).sub (((es.mul ew).top).up)).div et)
      (((((capX co et ew pξ eL eJ eH eA eC eD).mul (es.top)).div et).add ((es.div (Eigen.lit h O η 4)).top)).add ((((Eigen.lit h O η 2).mul ew).mul ((ew.pow 2).add (ea.mul eb))).top))
      ((((capY co et ew pξ eL eJ eH eA eC eD).sub (((Eigen.lit h O η 14).top).mul (capX co et ew pξ eL eJ eH eA eC eD))).mul (es.top)).div et)) using 1 <;> try rfl
  all_goals ring

theorem highFG {a b lam w t r5 r6 r7 r8 s r9 r10 r11 r12 r13 r14 r15 r16 ξ L J H A C D : ResidueField O} (co : ConstantsIn O)
    (et : Eigen h O η 1 t) (ew : Eigen h O η 0 w) (pξ : Top h O η 1 ξ (t/8) (-w/2))
    (eL : Eigen h O η (-2) L) (eJ : Eigen h O η 0 J) (eH : Eigen h O η 0 H)
    (eA : Eigen h O η 0 A) (eC : Eigen h O η 0 C) (eD : Eigen h O η 0 D)
    (ea : Eigen h O η 0 a)
    (eb : Eigen h O η 0 b)
    (elam : Eigen h O η 0 lam)
    (er5 : Eigen h O η 0 r5)
    (er6 : Eigen h O η 0 r6)
    (er7 : Eigen h O η 0 r7)
    (er8 : Eigen h O η 0 r8)
    (es : Eigen h O η 0 s)
    (er9 : Eigen h O η 0 r9)
    (er10 : Eigen h O η 0 r10)
    (er11 : Eigen h O η 0 r11)
    (er12 : Eigen h O η 0 r12)
    (er13 : Eigen h O η 0 r13)
    (er14 : Eigen h O η 0 r14)
    (er15 : Eigen h O η 0 r15)
    (er16 : Eigen h O η 0 r16)
 :
    let z := s*t/(4*2)
    let X := leadX 2 t w ξ L J
    let Y := leadY 2 t w ξ L J
    let Q := qxAP 2 t X Y
    let M := mxAP 2 t w L ξ
    let U := uxAP 2 t w L ξ
    let rp := RawAP.resP 2 t w ξ L J H A C D
    let α := alpha 2 t w ξ L J H A C D
    let β := beta 2 t w ξ L J H A C D+4*α
    let M2 := secondM 2 ξ X rp
    let Q2 := secondQ 2 ξ X Y α β (obsQ 2 t w ξ L J H A C D)
    let U2 := secondU 2 ξ X Y M M2 (flowM 2 t w L (leadX 2 t w ξ L J) (corrZ 2 t w ξ L) (corrW t w L A) (RawAP.resP 2 t w ξ L J H A C D) (dotP 2 t w ξ L J H A C D))
    Top h O η 6 (FourthAT.fourthG a b lam w t r5 r6 r7 r8 (-2) 8 (-48) s z (z*(2+2)) (4*2*z) 0 (s/t-w^2-a*b) (-4*s/t) (24*s/t) r9 r10 r11 r12 r13 r14 r15 r16)
      ((165*s^4*t^6/128)) (((((9*a^2*b*lam*s^2*t^5*w/2)+(-27*a^2*b*r7*s^2*t^5/2))+((-459*a^2*r6*s^2*t^5*w/8)+(279*a^2*s^2*t^5*w/4)))+(((261*a*b*r8*s^2*t^5*w/8)+(-105*a*lam*s^3*t^5/8))+((63*a*lam*s^2*t^5*w^3/4)+((693*a*r7*s^2*t^5*w^2/16)+(-1605*s^4*t^5*w/64)))))) := by
  letI : CharZero (ResidueField O) := co.characteristic
  intro z X Y Q M U rp α β M2 Q2 U2
  convert (offourthG
      ea
      eb
      elam
      ew
      et
      er5
      er6
      er7
      er8
      ((Eigen.lit h O η 2).neg)
      (Eigen.lit h O η 8)
      ((Eigen.lit h O η 48).neg)
      es
      ((es.mul et).div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2)))
      (((es.mul et).div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2))).mul ((Eigen.lit h O η 2).add (Eigen.lit h O η 2)))
      (((Eigen.lit h O η 4).mul (Eigen.lit h O η 2)).mul ((es.mul et).div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2))))
      (Eigen.zero h O η 1)
      (((((es.div et).top).up).sub ((ew.pow 2).top)).sub ((ea.mul eb).top))
      ((((Eigen.lit h O η 4).neg).mul es).div et)
      (((Eigen.lit h O η 24).mul es).div et)
      er9
      er10
      er11
      er12
      er13
      er14
      er15
      er16) using 1 <;> try rfl
  all_goals ring

end QSR.Integration.Ord.AxisField.Lower.EulerAV
