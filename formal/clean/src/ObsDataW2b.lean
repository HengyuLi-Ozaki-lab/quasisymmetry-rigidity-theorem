import DataW2b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 85000000
set_option maxRecDepth 45000

noncomputable def leadW2b {F : Type} [Field F] (a z p c : F) :=
    -16*a^6*c*p-23*a^6*c+48*a^6*p^2-64*a^6*p
    -66*a^6-8*a^4*c^2*z^2+64*a^4*c*p*z^2-86*a^4*c*z^2
    +8*a^4*p^2*z^2-88*a^4*p*z^2-130*a^4*z^2+32*a^2*c^2*z^4
    -63*a^2*c*z^4-24*a^2*p*z^4-62*a^2*z^4+2*z^6

noncomputable def freeW2b {F : Type} [Field F] (a z p c : F) :=
    -48*a^6*c*p^3-37*a^6*c*p^2+46*a^6*c*p+95*a^6*p^4
    -277*a^6*p^3-268*a^6*p^2+74*a^6*p+40*a^6
    -16*a^4*c^3*p*z^2-23*a^4*c^3*z^2-26*a^4*c^2*p^2*z^2-33*a^4*c^2*p*z^2
    +8*a^4*c^2*z^2+120*a^4*c*p^3*z^2-451*a^4*c*p^2*z^2-16*a^4*c*p*z^2
    +116*a^4*c*z^2+16*a^4*p^4*z^2-217*a^4*p^3*z^2-448*a^4*p^2*z^2
    +30*a^4*p*z^2+40*a^4*z^2-9*a^2*c^4*z^4-8*a^2*c^3*p*z^4
    -79*a^2*c^3*z^4+64*a^2*c^2*p^2*z^4-221*a^2*c^2*p*z^4+16*a^2*c^2*z^4
    -158*a^2*c*p^2*z^4-142*a^2*c*p*z^4+120*a^2*c*z^4-48*a^2*p^3*z^4
    -120*a^2*p^2*z^4-50*a^2*p*z^4-40*a^2*z^4-96*c^3*z^6
    -48*c^2*z^6+32*c*p*z^6+4*c*z^6+4*p^2*z^6
    -6*p*z^6-40*z^6

noncomputable def derivW2b {F : Type} [Field F] (a z p c q e Q : F) :=
    6*Q*a^8*p^2-4*Q*a^8*p+2*Q*a^8*q+2*Q*a^6*c^2*z^2
    +4*Q*a^6*c*p*z^2-3*Q*a^6*c*z^2+6*Q*a^6*p^2*z^2-12*Q*a^6*p*z^2
    +4*Q*a^6*q*z^2+16*Q*a^6*z^2+6*Q*a^4*c^2*z^4-4*Q*a^4*c*p*z^4
    -10*Q*a^4*c*z^4+4*Q*a^4*p^2*z^4-8*Q*a^4*p*z^4+2*Q*a^4*q*z^4
    +32*Q*a^4*z^4-7*Q*a^2*c*z^6+16*Q*a^2*z^6+36*a^8*p^3*q
    -36*a^8*p^2*q+12*a^8*p*q^2+8*a^8*p*q-4*a^8*q^2
    +12*a^6*c^3*p^2*z^2-8*a^6*c^3*p*z^2+4*a^6*c^3*q*z^2+12*a^6*c^2*p^3*z^2
    -26*a^6*c^2*p^2*z^2+16*a^6*c^2*p*q*z^2+12*a^6*c^2*p*z^2-10*a^6*c^2*q*z^2
    +12*a^6*c*e*p^2*z^2-8*a^6*c*e*p*z^2+4*a^6*c*e*q*z^2-16*a^6*c*p^4*z^2
    -16*a^6*c*p^3*z^2+40*a^6*c*p^2*q*z^2+116*a^6*c*p^2*z^2-52*a^6*c*p*q*z^2
    -20*a^6*c*p*z^2+8*a^6*c*q^2*z^2+38*a^6*c*q*z^2-16*a^6*c*z^2
    +12*a^6*e*p^3*z^2-17*a^6*e*p^2*z^2+4*a^6*e*p*q*z^2+6*a^6*e*p*z^2
    -3*a^6*e*q*z^2-8*a^6*p^5*z^2+50*a^6*p^4*z^2+4*a^6*p^3*q*z^2
    -128*a^6*p^3*z^2-51*a^6*p^2*q*z^2+20*a^6*p^2*z^2+8*a^6*p*q^2*z^2
    +96*a^6*p*q*z^2+16*a^6*p*z^2-12*a^6*q^2*z^2-10*a^6*q*z^2
    +4*a^4*c^5*z^4+12*a^4*c^4*p*z^4-12*a^4*c^4*z^4+4*a^4*c^3*e*z^4
    +48*a^4*c^3*p^2*z^4-72*a^4*c^3*p*z^4+28*a^4*c^3*q*z^4+64*a^4*c^3*z^4
    +12*a^4*c^2*e*p*z^4-9*a^4*c^2*e*z^4-96*a^4*c^2*p^3*z^4+24*a^4*c^2*p^2*z^4
    -8*a^4*c^2*p*q*z^4+96*a^4*c^2*p*z^4-61*a^4*c^2*q*z^4-112*a^4*c^2*z^4
    +32*a^4*c*e*p^2*z^4-42*a^4*c*e*p*z^4+12*a^4*c*e*q*z^4+32*a^4*c*e*z^4
    +48*a^4*c*p^4*z^4-8*a^4*c*p^3*z^4+8*a^4*c*p^2*q*z^4+192*a^4*c*p^2*z^4
    -22*a^4*c*p*q*z^4+88*a^4*c*p*z^4+168*a^4*c*q*z^4-32*a^4*c*z^4
    -8*a^4*e*p^3*z^4-15*a^4*e*p^2*z^4-4*a^4*e*p*q*z^4+40*a^4*e*p*z^4
    -10*a^4*e*q*z^4-28*a^4*e*z^4-16*a^4*p^5*z^4+68*a^4*p^4*z^4
    -352*a^4*p^3*z^4-19*a^4*p^2*q*z^4+24*a^4*p^2*z^4+4*a^4*p*q^2*z^4
    +48*a^4*p*q*z^4+32*a^4*p*z^4-8*a^4*q^2*z^4-6*a^4*q*z^4
    +24*a^2*c^5*z^6-24*a^2*c^4*p*z^6-66*a^2*c^4*z^6+16*a^2*c^3*e*z^6
    +84*a^2*c^3*p*z^6+240*a^2*c^3*z^6-33*a^2*c^2*e*z^6-102*a^2*c^2*p^2*z^6
    -132*a^2*c^2*p*z^6-39*a^2*c^2*q*z^6-240*a^2*c^2*z^6+6*a^2*c*e*p*z^6
    +80*a^2*c*e*z^6+84*a^2*c*p^3*z^6+108*a^2*c*p^2*z^6+14*a^2*c*p*q*z^6
    +252*a^2*c*p*z^6+114*a^2*c*q*z^6+48*a^2*c*z^6-14*a^2*e*p^2*z^6
    +18*a^2*e*p*z^6-7*a^2*e*q*z^6-40*a^2*e*z^6-216*a^2*p^3*z^6
    -12*a^2*p^2*z^6-24*a^2*p*q*z^6-48*a^2*p*z^6+2*a^2*q*z^6
    +128*c^3*z^8-128*c^2*p*z^8-96*c^2*z^8+32*c*e*z^8
    +80*c*p*z^8+64*c*z^8-12*e*z^8+16*p^2*z^8
    -64*p*z^8-2*q*z^8

noncomputable def partCW2b {F : Type} [Field F] (a z p c q : F) :=
    12*a^6*c*p^2*z^2-8*a^6*c*p*z^2+4*a^6*c*q*z^2+12*a^6*p^3*z^2
    -17*a^6*p^2*z^2+4*a^6*p*q*z^2+6*a^6*p*z^2-3*a^6*q*z^2
    +4*a^4*c^3*z^4+12*a^4*c^2*p*z^4-9*a^4*c^2*z^4+32*a^4*c*p^2*z^4
    -42*a^4*c*p*z^4+12*a^4*c*q*z^4+32*a^4*c*z^4-8*a^4*p^3*z^4
    -15*a^4*p^2*z^4-4*a^4*p*q*z^4+40*a^4*p*z^4-10*a^4*q*z^4
    -28*a^4*z^4+16*a^2*c^3*z^6-33*a^2*c^2*z^6+6*a^2*c*p*z^6
    +80*a^2*c*z^6-14*a^2*p^2*z^6+18*a^2*p*z^6-7*a^2*q*z^6
    -40*a^2*z^6+32*c*z^8-12*z^8

noncomputable def partQW2b {F : Type} [Field F] (a z p c q : F) :=
    6*a^8*p^2-4*a^8*p+2*a^8*q+2*a^6*c^2*z^2
    +4*a^6*c*p*z^2-3*a^6*c*z^2+6*a^6*p^2*z^2-12*a^6*p*z^2
    +4*a^6*q*z^2+16*a^6*z^2+6*a^4*c^2*z^4-4*a^4*c*p*z^4
    -10*a^4*c*z^4+4*a^4*p^2*z^4-8*a^4*p*z^4+2*a^4*q*z^4
    +32*a^4*z^4-7*a^2*c*z^6+16*a^2*z^6

end QSR.Integration.Ord.AxisField.Lower
