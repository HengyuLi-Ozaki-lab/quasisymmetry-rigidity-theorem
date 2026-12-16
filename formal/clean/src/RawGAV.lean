import FractionAV
import HiGAV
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


theorem rawG {a b lam w t r5 r6 r7 r8 s r9 r10 r11 r12 r13 r14 r15 r16 ξ L J H A C D : ResidueField O} (co : ConstantsIn O)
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
    (nt : t≠0) (na : a≠0) (ns : s≠0) (sqS : s^2+4*a^2=0)
    (ej : J*s=a*(r5-4*lam)) :
    Top h O η 3 (RawAU.resG a b lam w t r5 r6 r7 r8 s r9 r10 r11 r12 r13 r14 r15 r16 2 ξ L J H A C D (alpha 2 t w ξ L J H A C D) (beta 2 t w ξ L J H A C D+4*alpha 2 t w ξ L J H A C D) (flowM 2 t w L (leadX 2 t w ξ L J) (corrZ 2 t w ξ L) (corrW t w L A) (RawAP.resP 2 t w ξ L J H A C D) (dotP 2 t w ξ L J H A C D)) (obsQ 2 t w ξ L J H A C D))
      ((-315*t^3/8)) (((-1429*J*t^2/2)+(7961*t^2*w/8))) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have hd : 2*(2*t*a^2*s)*(s*t/(4*2))≠0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) nt) (pow_ne_zero _ na)) ns))
    (div_ne_zero (mul_ne_zero ns nt) (by norm_num))
  have val := (((((((((Eigen.lit h O η 2).top).mul (highCG co et ew pξ eL eJ eH eA eC eD ea eb elam er5 er6 er7 er8 es er9 er10 er11 er12 er13 er14 er15 er16)).add (highLG co et ew pξ eL eJ eH eA eC eD ea eb elam er5 er6 er7 er8 es er9 er10 er11 er12 er13 er14 er15 er16)).add ((highFG co et ew pξ eL eJ eH eA eC eD ea eb elam er5 er6 er7 er8 es er9 er10 er11 er12 er13 er14 er15 er16).div et)).neg).div (((Eigen.lit h O η 2).mul ((((Eigen.lit h O η 2).mul et).mul (ea.pow 2)).mul es)).mul ((es.mul et).div ((Eigen.lit h O η 4).mul (Eigen.lit h O η 2))))).add ((((Eigen.lit h O η 2).top).mul pξ).mul (caprG co et ew pξ eL eJ eH eA eC eD))).sub (((((Eigen.lit h O η 2).pow 2).top).mul (pξ.pow 2)).mul (capb0 co et ew pξ eL eJ eH eA eC eD)))
  refine val.change ?_ ?_
  · symm
    refine fraction nt (by exact hd) ?_
    linear_combination ((-447*s^2*t^6/128))*sqS
  · symm
    refine fraction nt (by exact hd) ?_
    linear_combination ((-18*a^2*s*t^5))*ej + (((((-30*J*a^2*r6*t^5)+((72*J*a^2*t^5)+(18*J*a*b*r8*t^5)))+((12*J*a*lam*t^5*w^2)+((33*J*a*r7*t^5*w)+(9*J*s^2*t^5/2))))+(((345*a^2*r6*t^5*w/8)+((-81*a^2*t^5*w)+(-207*a*b*r8*t^5*w/8)))+(((3*a*lam*s*t^5/2)+(-69*a*lam*t^5*w^3/4))+((-759*a*r7*t^5*w^2/16)+(-669*s^2*t^5*w/64))))))*sqS

end QSR.Integration.Ord.AxisField.Lower.EulerAV
