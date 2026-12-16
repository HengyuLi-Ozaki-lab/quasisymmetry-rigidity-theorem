import AxisW2
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 85000000
set_option maxRecDepth 45000

noncomputable def radialW2b {F : Type} [Field F] (a z p c q e : F) :=
  a^2*(q+3*p^2-2*p)+z^2*(e+p*c-2*c+2*c^2)

noncomputable def rateW2b {F : Type} [Field F] (a z p c q e Q E : F) :=
  a^2*(Q+(6*p-2)*q)+2*z^2*(c-p)*(e+p*c-2*c+2*c^2)+
    z^2*(E+q*c+p*e-2*e+4*c*e)

noncomputable def angleW2b {F : Type} [Field F] (p c q e Q E : F) :=
  E-Q+c^3+4*c^2*p+2*c^2+3*c*e+c*p^2+4*c*p+4*e*p+2*e-6*p^3-6*p^2-7*p*q-2*q

noncomputable def reducedW2b {F : Type} [Field F] (a z p c q e Q E : F) :=
    3*E*a^2*c*z^2+26*E*a^2*z^2+3*Q*a^4*p+14*Q*a^4
    -12*Q*a^2*z^2+30*a^4*p^4+81*a^4*p^3+33*a^4*p^2*q
    -91*a^4*p^2+104*a^4*p*q+84*a^4*p+3*a^4*q^2
    -37*a^4*q-24*a^4+6*a^2*c^4*z^2+15*a^2*c^3*p*z^2
    +71*a^2*c^3*z^2+15*a^2*c^2*e*z^2+9*a^2*c^2*p^2*z^2+102*a^2*c^2*p*z^2
    +3*a^2*c^2*q*z^2-104*a^2*c^2*z^2+15*a^2*c*e*p*z^2+123*a^2*c*e*z^2
    -20*a^2*c*p^2*z^2+25*a^2*c*p*z^2-7*a^2*c*q*z^2+30*a^2*c*z^2
    +3*a^2*e^2*z^2+72*a^2*e*p*z^2-61*a^2*e*z^2-72*a^2*p^3*z^2
    +36*a^2*p^2*z^2-84*a^2*p*q*z^2+12*a^2*p*z^2+24*a^2*q*z^2
    +48*c^2*z^4-36*c*z^4-6*p*z^4+24*z^4

noncomputable def linearW2b {F : Type} [Field F] (a z p c : F) :=
    6*a^8*p^2-4*a^8*p+2*a^6*c^2*z^2+4*a^6*c*p*z^2
    -3*a^6*c*z^2+6*a^6*p^2*z^2-12*a^6*p*z^2+16*a^6*z^2
    +6*a^4*c^2*z^4-4*a^4*c*p*z^4-10*a^4*c*z^4+4*a^4*p^2*z^4
    -8*a^4*p*z^4+32*a^4*z^4-7*a^2*c*z^6+16*a^2*z^6

noncomputable def constantW2b {F : Type} [Field F] (a z p c : F) :=
    9*a^8*p^4-12*a^8*p^3+4*a^8*p^2+6*a^6*c^2*p^2*z^2
    -4*a^6*c^2*p*z^2+12*a^6*c*p^3*z^2-17*a^6*c*p^2*z^2+6*a^6*c*p*z^2
    +4*a^6*p^4*z^2-25*a^6*p^3*z^2+64*a^6*p^2*z^2-10*a^6*p*z^2
    -8*a^6*z^2+a^4*c^4*z^4+4*a^4*c^3*p*z^4-3*a^4*c^3*z^4
    +16*a^4*c^2*p^2*z^4-21*a^4*c^2*p*z^4+16*a^4*c^2*z^4-8*a^4*c*p^3*z^4
    -15*a^4*c*p^2*z^4+40*a^4*c*p*z^4-28*a^4*c*z^4+4*a^4*p^4*z^4
    -17*a^4*p^3*z^4+88*a^4*p^2*z^4-6*a^4*p*z^4-8*a^4*z^4
    +4*a^2*c^4*z^6-11*a^2*c^3*z^6+3*a^2*c^2*p*z^6+40*a^2*c^2*z^6
    -14*a^2*c*p^2*z^6+18*a^2*c*p*z^6-40*a^2*c*z^6+36*a^2*p^2*z^6
    +2*a^2*p*z^6+8*a^2*z^6+16*c^2*z^8-12*c*z^8
    -2*p*z^8+8*z^8

noncomputable def factorW2b {F : Type} [Field F] (a z p c q e : F) :=
    -9*a^6*p^2+6*a^6*p-3*a^6*q-9*a^4*c*p*z^2
    +3*a^4*c*z^2+3*a^4*e*z^2+6*a^4*p^2*z^2+56*a^4*p*z^2
    -3*a^4*q*z^2-57*a^4*z^2-9*a^2*c^2*z^4+15*a^2*c*p*z^4
    +15*a^2*c*z^4+3*a^2*e*z^4+38*a^2*p*z^4-57*a^2*z^4

noncomputable def quadraticW2b {F : Type} [Field F] (a z p c q : F) :=
  a^4*(a^2+z^2)^2*q^2 + linearW2b a z p c*q + constantW2b a z p c

end QSR.Integration.Ord.AxisField.Lower
